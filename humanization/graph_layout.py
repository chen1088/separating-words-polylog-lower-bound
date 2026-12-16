"""Place manuscript entries in dependency layers and route their proof DAG."""

from collections import Counter
import json
import re
import subprocess


# Card dimensions and board margins are in SVG points.
CARD_WIDTH, CARD_HEIGHT = 90, 50
BOARD_MARGIN = 40
# Leave room for the long arrows that pass between the cards on a row.
ROW_CAPACITY = 14


def dependency_rows(items, edges, descendants):
    ids = [item["id"] for item in items]
    parents = {key: set() for key in ids}
    users = {key: set() for key in ids}
    for start, end in edges:
        parents[end].add(start)
        users[start].add(end)

    main = "th:separation"
    final = {main} | descendants[main]
    # Keep the standalone reading material together. Otherwise the abstract,
    # guide and other unconnected cards spread out across the first proof row.
    standalone = [k for k in ids if k not in final and not parents[k] and not users[k]]
    intro = [standalone[i:i + ROW_CAPACITY] for i in range(0, len(standalone), ROW_CAPACITY)]

    def layers(members):
        # Each pass removes nodes with no remaining prerequisite. The row
        # index is the longest within-band prerequisite chain ending there.
        remaining = set(members)
        rows = []
        while remaining:
            row = [key for key in ids if key in remaining and not (parents[key] & remaining)]
            if not row:
                raise ValueError(f"Circular dependencies among {sorted(remaining)}")
            rows.append(row)
            remaining.difference_update(row)
        return rows

    # Work backwards from the theorem and its corollaries. A definition
    # sits just above its earliest user when possible. If a row fills up,
    # move the next card up before placing its own prerequisites.
    middle = set(ids) - final - set(standalone)
    ordered = [key for row in layers(middle) for key in row]
    distance = {key: 0 for key in final}
    count = Counter()
    for key in reversed(ordered):
        level = 1 + max((distance[k] for k in users[key]), default=0)
        while count[level] >= ROW_CAPACITY:
            level += 1
        distance[key] = level
        count[level] += 1

    # Side branches (e.g. Example 2.9) also have space reserved above
    # the final row. Move them closer to their parents in source order,
    # without crossing a parent or pushing any user below the theorem.
    depth = max(distance.values())
    for key in ordered:
        if not descendants[key].isdisjoint(final):
            continue
        level = min((distance[p] - 1 for p in parents[key]), default=depth)
        while level > distance[key] and count[level] >= ROW_CAPACITY:
            level -= 1
        count[distance[key]] -= 1
        distance[key] = level
        count[level] += 1
    rows = [[key for key in ids if distance.get(key) == level]
            for level in range(depth, 0, -1) if count[level]]
    return intro + rows + [[key for row in layers(final) for key in row]]


def draw(lines, command):
    source = "\n".join(["digraph proof {", *lines, "}"])
    result = subprocess.run(command, input=source, encoding='utf-8', capture_output=True, check=True)
    return result


def read_routes(drawing, ids, point):
    """Keep Graphviz's cubic splines and the endpoint touched by each arrowhead."""
    paths, bounds = {}, {}
    objects = drawing["objects"]

    def coordinates(points):
        return " ".join(f"{x:g},{y:g}" for x, y in points)

    for edge in drawing.get("edges", []):
        if edge.get("style") == "invis":
            continue
        pair = tuple(ids[int(objects[edge[k]]["name"])] for k in ("tail", "head"))
        curve = [point(*p) for p in next(op["points"] for op in edge["_draw_"] if op["op"] == "b")]
        tip = point(*map(float, edge["pos"].split()[0][2:].split(",")))
        paths[pair] = [*pair, f"M{coordinates(curve[:1])} C{coordinates(curve[1:])} L{coordinates([tip])}"]
        xs, ys = zip(*curve, tip)
        bounds[pair] = (min(xs), min(ys), max(xs), max(ys))
    return paths, bounds


def route_layers(ids, rows, overview):
    index = {key: n for n, key in enumerate(ids)}
    shape = f'node [shape=box, fixedsize=true, label="", width={CARD_WIDTH / 72}, height={CARD_HEIGHT / 72}];'
    styles = [shape, "edge [arrowsize=.55];"]
    graph_style = "graph [nodesep=.12, ranksep=.65, mclimit=5, splines=true];"
    # These edges establish the graph being read; extra citations are only
    # drawn on demand and do not participate in crossing minimization.
    edges = []
    # The main theorem and its consequences read left to right on the final row.
    terminal = set(zip(rows[-1], rows[-1][1:]))
    for a, b in sorted(terminal - overview):
        edges.append(f"{index[a]} -> {index[b]} [weight=1000, style=invis];")
    for a, b in sorted(overview):
        weight = " [weight=1000]" if (a, b) in terminal else ""
        edges.append(f"{index[a]} -> {index[b]}{weight};")
    # Try manuscript order and a second starting order that groups definitions
    # within each row. Keep the drawing with fewer crossings at the same ranks.
    def ranked_drawing(spine):
        lines = [graph_style, *styles]
        for n, row in enumerate(rows):
            if not spine:
                row = sorted(row, key=lambda key: key.startswith("def:"))
            nodes = " ".join(f"{index[key]};" for key in row)
            anchor = f"r{n} [shape=point, width=0, height=0, style=invis];" if spine else ""
            lines.append(f"{{ rank=same; {anchor} {nodes} }}")
            if n:
                previous = rows[n - 1]
                if spine:
                    lines.append(f"r{n-1} -> r{n} [style=invis];")
                elif not any((a, b) in overview for a in previous for b in row):
                    lines.append(f"{index[previous[0]]} -> {index[row[0]]} [style=invis, weight=0];")
        process = draw(lines + edges, ["dot", "-v", "-Tjson"])
        score = re.search(r"^mincross proof: (\d+) crossings?\b", process.stderr, re.M)
        # Some Graphviz builds omit their optimization statistics. A tie
        # uses the first drawing, preserving determinism across rebuilds.
        return (int(score[1]) if score else float("inf"), process.stdout)

    _, best = min((ranked_drawing(spine) for spine in (True, False)), key=lambda trial: trial[0])
    drawing = json.loads(best)
    y_top = float(drawing["bb"].split(",")[3])

    def svg_point(x, y):
        return round(x + BOARD_MARGIN, 2), round(y_top - y + BOARD_MARGIN, 2)

    positions = {
        ids[int(node["name"])]: [*svg_point(*map(float, node["pos"].split(","))), CARD_WIDTH, CARD_HEIGHT]
        for node in drawing["objects"] if node["name"].isdigit()
    }
    routes, edge_bounds = read_routes(drawing, ids, svg_point)

    return positions, routes, edge_bounds


def neighborhood(ids, edges):
    """Lay out the selected results on their own, including the direct arrows."""
    index = {key: n for n, key in enumerate(ids)}
    lines = [f'node [shape=box, fixedsize=true, label="", width={CARD_WIDTH/72}, height={CARD_HEIGHT/72}];',
             "edge [arrowsize=.55];", *[f"{i};" for i in range(len(ids))]]
    lines += [f"{index[a]} -> {index[b]};" for a, b in sorted(edges)]
    # A row of many prerequisites can be wider than a phone. Choose the
    # orientation with the better fit in a typical portrait map panel.
    def oriented(direction):
        header = f"graph [rankdir={direction}, nodesep=.16, ranksep=.46, splines=true];"
        drawing = json.loads(draw([header, *lines], ["dot", "-Tjson"]).stdout)
        width, height = map(float, drawing["bb"].split(",")[2:])
        return max(width, height * .86), width, height, drawing
    best = oriented("TB")
    if best[0] > 370:
        best = min(best, oriented("LR"), key=lambda trial: trial[0])
    _, width, height, drawing = best

    def point(x, y):
        return round(x, 2), round(height - y, 2)

    nodes = {ids[int(obj["name"])]: [*point(*map(float, obj["pos"].split(","))), CARD_WIDTH, CARD_HEIGHT]
             for obj in drawing["objects"]}
    paths, _ = read_routes(drawing, ids, point)
    if set(paths) != edges:
        raise ValueError(f"Missing neighborhood arrows: {edges - set(paths)}")
    return {"width": width, "height": height, "bounds": [0, 0, width, height],
            "nodes": nodes, "paths": [paths[pair] for pair in sorted(paths)]}


def build_graph(items, citations):
    ids = [item["id"] for item in items]
    known = set(ids)
    direct_edges = {(entry["from"], entry["to"]) for entry in citations}
    if dangling := {key for pair in direct_edges for key in pair} - known:
        raise ValueError(f"Unknown DAG nodes: {dangling}")
    adjacency = {key: set() for key in ids}
    for start, end in direct_edges:
        adjacency[start].add(end)
    pending, descendants = set(), {}

    def visit(key):
        if key in pending:
            raise ValueError(f"Circular dependency at {key}")
        if key in descendants:
            return descendants[key]
        pending.add(key)
        reach = adjacency[key].copy()
        for other in adjacency[key]:
            reach.update(visit(other))
        pending.remove(key)
        descendants[key] = reach
        return reach

    for key in ids:
        visit(key)
    # A -> C is redundant if A -> B -> ... -> C exists.
    overview = {
        (start, end) for start, end in direct_edges
        if not any(end in descendants[via] for via in adjacency[start] if via != end)
    }
    rows = dependency_rows(items, direct_edges, descendants)
    positions, routes, edge_bounds = route_layers(ids, rows, overview)
    if missing := known - positions.keys():
        raise ValueError(f"No graph position for: {sorted(missing)}")
    if missing := overview - routes.keys():
        raise ValueError(f"No arrow route for: {sorted(missing)}")
    boxes = [(x - w / 2, y - h / 2, x + w / 2, y + h / 2)
             for x, y, w, h in positions.values()]
    left, top, right, bottom = zip(*boxes, *edge_bounds.values())
    board_bounds = [min(left) - BOARD_MARGIN, min(top) - BOARD_MARGIN,
                    max(right) + BOARD_MARGIN, max(bottom) + BOARD_MARGIN]
    width = round(board_bounds[2] - board_bounds[0], 2)
    height = round(board_bounds[3] - board_bounds[1], 2)

    full = {"width": width, "height": height, "bounds": board_bounds, "nodes": positions,
            "paths": [routes[pair] for pair in sorted(overview)]}
    focus = {}
    for key in ids:
        incident = {pair for pair in direct_edges if key in pair}
        neighbors = {key} | {endpoint for pair in incident for endpoint in pair}
        context = {(a, b) for a, b in overview if a in neighbors and b in neighbors}
        focus[key] = neighborhood([k for k in ids if k in neighbors], incident | context)
    return {"full": full, "focus": focus}
