"""Rebuild the independent review PDF and offline proof reader."""

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import re
import shutil
import subprocess
import time
import traceback

import graph_layout
from manuscript import GLOSSARY, HERE, LEAN, PARTS, RESULTS, SOURCE, extract, link_lean
from render import JUMP, REF, layout, render

BUILD = HERE / "build"
OUTPUT = HERE / "data.js"


def compile_pdf():
    result = subprocess.run(
        ["latexmk", "-pdf", "-halt-on-error", "-file-line-error", "-interaction=nonstopmode",
         "-outdir=build", SOURCE.name],
        cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(result.stdout[-3000:])
    warnings = [line for line in (BUILD / "review.log").read_text(encoding="utf-8", errors="replace").splitlines()
                if re.search(r"Warning:|^!|^(Overfull|Underfull)|^Missing character:", line)]
    if warnings:
        raise ValueError("\n".join(warnings))


def referenced(tex, owners):
    """Expected reader targets, including terms nested in displayed math."""
    source = layout(tex)
    counts = Counter(owners[m[2]] for m in JUMP.finditer(source))
    counts.update(owners[m[2]] for m in REF.finditer(source) if m[1] != "ref*")
    counts.update(re.findall(r"\\href\{readerbranch:([^}]+)\}", source))
    return counts


def check_render(items, owners, expected):
    for key, item in items.items():
        for part in PARTS:
            value = item[part]
            refs = Counter(re.findall(r'data-ref="([^"]+)"', value))
            if refs != expected[key, part]:
                raise ValueError(f"Changed references in {key} {part}: "
                                 f"{expected[key, part] - refs}, {refs - expected[key, part]}")
            if re.search(r'READER(?:STEP|TARGET|EQ)|href="reader|\\underset|<merror|class="math ', value):
                raise ValueError(f"Unconverted markup in {key} {part}")
        steps = re.findall(r'data-step="(\d+)"', item["proof"])
        if list(map(int, steps)) != list(range(1, item.get("steps", 0) + 1)):
            raise ValueError(f"Missing numbered step in {key}")
    for label, owner in owners.items():
        if label == owner or label.startswith("ps:"):
            continue
        targets = sum(items[owner][p].count(f'data-equation-target="{label}"') for p in PARTS)
        if targets != 1:
            raise ValueError(f"Expected one target for {label} in {owner}, got {targets}")


def context_edges(items):
    """Keep the navigation links separate from the audited result graph."""
    glossary = {k for k, x in items.items() if x["kind"] in GLOSSARY}
    headings = {k for k, x in items.items() if x["kind"] in {"Section", "Subsection"}}
    related = {("text:abstract", "sec:intro")}
    for key, item in items.items():
        if key in headings:
            # A section includes its subsections, definitions and results.
            related.update((key, other) for other in item.get("children", []))
            related.update((key, other) for other in re.findall(
                r'class="branch"[^>]*><a href="#([^"]+)"', item["statement"]))
        elif item["kind"] in RESULTS:
            seen = set(re.findall(r'data-ref="([^"]+)"', item["statement"] + item["proof"]))
            related.update((other, key) for other in seen & (glossary | headings))
            related.update((other, key) for other in item.get("introduced", []))
    return [{"from": a, "to": b, "kind": "context"} for a, b in sorted(related)]


def packed(data):
    return json.dumps(data, separators=(",", ":"), ensure_ascii=False)


def proof_graph(items, edges):
    # Prose changes rarely affect the graph. Reuse geometry only with the
    # same layout code, node order and directed edges.
    script = (HERE / "graph_layout.py").read_bytes()
    digest = sha256(script + packed([[x["id"] for x in items], edges]).encode()).hexdigest()
    cache = BUILD / "results.json"
    if cache.exists():
        saved = json.loads(cache.read_text(encoding="utf-8"))
        if saved["digest"] == digest:
            return saved["graph"]
    print(f"Laying out results ({len(items)} nodes)…", flush=True)
    drawing = graph_layout.build_graph(items, edges)
    temp = cache.with_suffix(".tmp")
    temp.write_text(packed({"digest": digest, "graph": drawing}), encoding="utf-8")
    temp.replace(cache)
    return drawing


def generate():
    source = SOURCE.read_text(encoding="utf-8")
    compile_pdf()
    items, labels, owners = extract(source)
    proof = link_lean(items)
    print(f"Rendering {len(items)} entries and checking their references…", flush=True)
    expected = {(key, part): referenced(x[part], owners) for key, x in items.items() for part in PARTS}
    render(source, items, labels, owners)
    check_render(items, owners, expected)
    edges = proof + context_edges(items)
    # Check the entire dependency relation. Only proof nodes need fixed
    # coordinates, since a term appears under the result being inspected.
    order = TopologicalSorter()
    for edge in edges:
        a, b = edge["from"], edge["to"]
        if a not in items or b not in items:
            raise ValueError(f"Missing entry on edge {a} -> {b}")
        order.add(b, a)
    order.prepare()
    results = [x for x in items.values() if x["kind"] in RESULTS]
    data = {"source": SOURCE.name, "sha256": sha256(source.encode()).hexdigest(),
            "items": list(items.values()), "edges": edges,
            "aliases": {k: v for k, v in owners.items() if k != v},
            "proofGraph": proof_graph(results, proof)}
    if SOURCE.read_text(encoding="utf-8") != source:
        raise RuntimeError("The TeX changed during the build. Regenerate the reader.")
    temp = OUTPUT.with_suffix(".js.tmp")
    temp.write_text("window.PROOF_DATA=" + packed(data) + ";\n", encoding="utf-8", newline="\n")
    # Keep the previous review available while a changed manuscript is
    # compiling or fails validation. Neither output touches the main paper.
    pdf = BUILD / "publish.pdf"
    shutil.copyfile(BUILD / "review.pdf", pdf)
    pdf.replace(HERE / "review.pdf")
    temp.replace(OUTPUT)
    print(f"{OUTPUT.name} contains {len(items)} entries, {len(results)} results and {len(proof)} citations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--watch", action="store_true", help="watch review.tex and the Lean index for changes")
    if not parser.parse_args().watch:
        generate()
        return
    previous = None
    try:
        while True:
            stamp = tuple(p.stat().st_mtime_ns if p.is_file() else None for p in (SOURCE, LEAN / "README.md"))
            if None not in stamp and stamp != previous:
                previous = stamp
                try:
                    generate()
                    print("Refresh the reader to see your changes.", flush=True)
                except Exception:
                    traceback.print_exc()
            time.sleep(1)
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
