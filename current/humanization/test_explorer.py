"""Validate the checked-in reader using only the Python standard library."""

from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
from html import unescape
import itertools
import json
import re
import unittest

from manuscript import GLOSSARY, HERE, LEAN, PARTS, RESULTS, SOURCE, TERM, link_lean
from render import bibliography


def check_graph(graph, ids, edges):
    full = graph["full"]
    assert set(graph["focus"]) == set(full["nodes"]) == ids
    incoming, outgoing = defaultdict(set), defaultdict(set)
    for u, v in edges:
        outgoing[u].add(v)
        incoming[v].add(u)

    def drawing(board):
        nodes = board["nodes"]
        x0, y0, x1, y1 = board["bounds"]
        for label, (x, y, w, h) in nodes.items():
            assert x0 - .1 <= x-w/2 < x+w/2 <= x1 + .1, label
            assert y0 - .1 <= y-h/2 < y+h/2 <= y1 + .1, label
        arrows = set()
        for u, v, commands in board["paths"]:
            assert u in nodes and v in nodes and (u, v) in edges, (u, v)
            assert commands.startswith("M") and " C" in commands and " L" in commands
            assert (u, v) not in arrows
            arrows.add((u, v))
        return arrows

    shown = drawing(full)
    rows = defaultdict(list)
    for node, (x, y, w, h) in full["nodes"].items():
        rows[y].append((x, w, node))
    for row in rows.values():
        for (x, w, u), (xx, ww, v) in itertools.pairwise(sorted(row)):
            assert x + w/2 < xx - ww/2, (u, v)

    # The full drawing may omit a direct arrow only if a path replaces it.
    # Every direct arrow must still be in both endpoint neighborhoods.
    visible = defaultdict(set)
    for u, v in shown:
        visible[u].add(v)
    for key in ids:
        reachable, queue = set(), [key]
        while queue:
            more = visible[queue.pop()] - reachable
            reachable.update(more)
            queue.extend(more)
        assert key not in reachable and outgoing[key] <= reachable, key
        near = graph["focus"][key]
        assert set(near["nodes"]) == {key} | incoming[key] | outgoing[key], key
        drawn = drawing(near)
        assert all((key, v) in drawn for v in outgoing[key])
        assert all((u, key) in drawn for u in incoming[key])


class ReaderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = SOURCE.read_text(encoding="utf-8")
        script = (HERE / "data.js").read_text(encoding="utf-8")
        cls.data = json.loads(script.removeprefix("window.PROOF_DATA=").removesuffix(";\n"))
        cls.items = {x["id"]: x for x in cls.data["items"]}
        cls.lines = source.splitlines()
        assert sha256(source.encode()).hexdigest() == cls.data["sha256"], "Run generate.py"
        assert cls.data["source"] == SOURCE.name
        assert (HERE / "review.pdf").read_bytes().startswith(b"%PDF-")

    def test_manuscript(self):
        items = self.items
        self.assertEqual(len(items), len(self.data["items"]))
        counts = Counter(x["kind"] for x in items.values())
        self.assertEqual((counts["Definition"], counts["Notation"], counts["External"]), (94, 262, 17))
        self.assertEqual(sum(bool(x["proof"]) for x in items.values()), 168)
        self.assertEqual(sum(x.get("steps", 0) for x in items.values()), 665)
        for key, item in items.items():
            i = item["line"] - 1
            self.assertGreater(item["page"], 0)
            self.assertTrue(item["statement"] or item["children"], key)
            if item["kind"] in RESULTS | {"Definition"}:
                self.assertIn(r"\label{" + key + "}", "\n".join(self.lines[i:i+3]))
            if item["kind"] == "Notation":
                self.assertIn(key, [m[1] for m in TERM.finditer(self.lines[i])])
            if item["proof"]:
                j = item["proofLine"] - 1
                self.assertIn(r"\proofid{ps:" + key + "}", "\n".join(self.lines[j:j+3]))
                self.assertEqual(item["steps"], item["proof"].count('data-step="'))
            for part in PARTS:
                html = item[part]
                self.assertNotRegex(html, r"<merror|READEREQ|READERTARGET|href=.reader|\\underset")
                self.assertEqual(html.count("<math "), html.count("</math>"))
                for target in re.findall(r'data-ref="([^"]+)"', html):
                    self.assertIn(target, items)
            for target in item.get("children", []):
                self.assertIn(target, items)
        for alias, target in self.data["aliases"].items():
            item = items[target]
            if alias.startswith("ps:"):
                self.assertTrue(item["proof"])
            else:
                marker = f'data-equation-target="{alias}"'
                self.assertEqual(sum(item[p].count(marker) for p in PARTS), 1, alias)

    @unittest.skipUnless((HERE / "build/review.aux").is_file(), "Requires a local LaTeX build")
    def test_compiled_pages(self):
        # The browser follows the saved index. Check it against LaTeX independently.
        aux = (HERE / "build/review.aux").read_text(encoding="utf-8")
        pages = {key: int(page) for key, page in re.findall(
            r"^\\newlabel\{([^}]+)\}\{\{[^{}]*\}\{(\d+)\}", aux, re.M)}
        for key, item in self.items.items():
            if not key.startswith("text:"):
                self.assertEqual(item["page"], pages[key], key)
            if item["proof"]:
                self.assertEqual(item["proofPage"], pages["ps:" + key], key)

    def test_lean_and_citations(self):
        # Pull all declaration locations from the current guide a second time.
        standalone = {key: dict(item, statement="", proof="") for key, item in self.items.items()}
        source = "\n".join(self.lines)
        for m in re.finditer(r"\\begin\{(theorem|corollary|lemma|proposition|externalresult)\}"
                             r"(.*?)\\end\{\1\}", source, re.S):
            label = re.search(r"\\label\{([^}]+)\}", m[2])
            standalone[label[1]]["statement"] = m[2][label.end():]
        for key, proof in re.findall(r"\\proofid\{ps:([^}]+)\}(.*?)\\end\{proof\}", source, re.S):
            standalone[key]["proof"] = re.sub(r"(?m)(?<!\\)%.*", "", proof)
        expected = link_lean(standalone)
        self.assertEqual(expected, [e for e in self.data["edges"] if e["kind"] != "context"])
        self.assertEqual(Counter(e["kind"] for e in expected), {"proof": 480, "setup": 28})
        for key, item in self.items.items():
            if item["kind"] in RESULTS:
                self.assertEqual(item["lean"], standalone[key]["lean"], key)
                self.assertEqual(item.get("scope"), standalone[key].get("scope"), key)
                for link in item["lean"]:
                    self.assertTrue((LEAN / link["source"]).resolve().is_relative_to(LEAN.resolve()))

    def test_bibliography_links(self):
        refs = bibliography("\n".join(self.lines))
        expected = {ref["number"]: ref["url"] for ref in refs.values()}
        self.assertTrue(refs)
        self.assertTrue(all(url.startswith("https://") for url in expected.values()))
        self.assertTrue(refs["BLS"]["url"].endswith(".pdf#page=22"))
        self.assertTrue(refs["XRSep"]["url"].endswith("/2612.21244v1"))
        seen = set()
        for item in self.items.values():
            for part in PARTS:
                content = item[part]
                links = re.findall(r'<a class="citation" href="([^"]+)"[^>]*>\[(\d+)', content)
                self.assertEqual(len(links), content.count('class="citation"'), item["id"])
                for url, number in links:
                    self.assertEqual(unescape(url), expected[int(number)], item["id"])
                    seen.add(int(number))
        self.assertEqual(seen, set(expected))

    def test_diameter_input(self):
        diameter = self.items["ext:bhk"]
        self.assertEqual((diameter["number"], diameter["kind"]), ("A.17", "External"))
        self.assertIn("2612.04299v2", diameter["statement"])
        self.assertIn("Explicit hypothesis", diameter["scope"])
        self.assertEqual(diameter["lean"][0]["name"], "SWP.PolynomialAlternatingDiameter")
        proof = [e for e in self.data["edges"] if e["kind"] != "context"]
        self.assertEqual([(e["kind"], e["to"]) for e in proof if e["from"] == "ext:bhk"],
                         [("proof", "th:bounds")])
        self.assertEqual({e["from"] for e in proof if e["to"] == "th:bounds"},
                         {"ext:bhk", "cor:unrestricted-diameter", "lem:transfer"})
        self.assertEqual({x["number"] for x in self.items.values() if x["kind"] == "Section"},
                         set("12345678A"))

    def test_graphs(self):
        edges = self.data["edges"]
        pairs = {(e["from"], e["to"]) for e in edges}
        self.assertEqual(len(pairs), len(edges))
        self.assertEqual(set(self.items), {k for pair in pairs for k in pair})
        # Navigation edges still need to be complete and acyclic, even
        # though we never lay out the entire glossary on screen.
        order = TopologicalSorter()
        for a, b in pairs:
            order.add(b, a)
        self.assertEqual(set(order.static_order()), set(self.items))
        self.assertNotIn("graph", self.data)
        results = {k for k, item in self.items.items() if item["kind"] in RESULTS}
        terms = {k for k, item in self.items.items() if item["kind"] in GLOSSARY}
        related = defaultdict(set)
        for a, b in pairs:
            if a in terms:
                self.assertIn(b, results)
                related[b].add(a)
        for key in results:
            item = self.items[key]
            refs = set(re.findall(r'data-ref="([^"]+)"', item["statement"] + item["proof"]))
            self.assertEqual(related[key], (refs & terms) | set(item.get("introduced", [])), key)
        direct = {(e["from"], e["to"]) for e in edges if e["kind"] != "context"}
        self.assertEqual(results - {u for u, v in direct}, {"th:separation"})
        check_graph(self.data["proofGraph"], results, direct)


if __name__ == "__main__":
    unittest.main()
