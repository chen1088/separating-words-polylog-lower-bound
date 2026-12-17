"""Check the saved explorer against the adjacent TeX file using the standard library."""

import hashlib
import json
import re
import unittest
from graphlib import TopologicalSorter

from generate import (HERE, OUTPUT, SOURCE, SIGNED, PARTS, LABEL, KINDS, ALIGN,
                      EQUATION, align_rows, dependencies, extract)


class ExplorerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = SOURCE.read_text(encoding="utf-8")
        cls.raw, cls.sections = extract(cls.source)
        payload = OUTPUT.read_text(encoding="utf-8")
        cls.data = json.loads(payload.removeprefix("window.PROOF_DATA=").removesuffix(";\n"))
        cls.items = {item["id"]: item for item in cls.data["items"]}
        cls.direct = {(edge["from"], edge["to"]) for edge in cls.data["edges"]}

    def test_source(self):
        self.assertEqual(SOURCE.resolve().parent, HERE)
        self.assertEqual(self.data["source"], SOURCE.name)
        self.assertEqual(self.data["sha256"], hashlib.sha256(self.source.encode()).hexdigest(),
                         "The review copy has changed. Run generate.py to refresh data.js.")
        self.assertEqual(list(self.raw), list(self.items))
        self.assertEqual(len(self.items), len(self.data["items"]))
        for k, raw in self.raw.items():
            for field in ("number", "line", "proofLines", "title", "kind"):
                self.assertEqual(self.items[k].get(field), raw.get(field), (k, field))
            for field in PARTS:
                self.assertEqual(bool(self.items[k][field]), bool(raw[field]), (k, field))

    def test_proofs(self):
        lines = self.source.splitlines()
        proofs = [line for i in self.items.values() for line in i.get("proofLines", [])]
        self.assertCountEqual(proofs, [i for i, line in enumerate(lines, 1)
                                      if line.lstrip().startswith(r"\begin{proof}")])
        for item in self.items.values():
            if item["kind"].lower() in KINDS.split("|"):
                self.assertIn(r"\begin{" + item["kind"].lower() + "}", lines[item["line"]-1])
            for line in item.get("proofLines", []):
                key = "prop:uniform" if item["id"] == SIGNED else item["id"]
                if r"\ref{" in lines[line-1]:
                    self.assertIn(r"\ref{" + key + "}", lines[line-1])
        self.assertEqual(len(self.items["prop:avoid"]["proofLines"]), 2)
        # The anonymous Section 4 proof after the socle lemma is deferred.
        self.assertGreater(self.items["prop:stages"]["proofLine"], self.items["lem:pieces"]["proofLine"])
        self.assertGreater(self.items["th:bounds"]["proofLine"], self.items["prop:control"]["proofLine"])

    def test_links_and_equations(self):
        entries = "\n".join(i[part] for i in self.items.values() for part in PARTS)
        self.assertNotRegex(entries, r"EXPLORER(?:EQUATION|FIGURE|PAIR)|explorer(?:ref|cite):|notation:")
        self.assertFalse(set(re.findall(r'data-ref="([^"]+)"', entries)) - set(self.items))
        equations = {m[1] for m in EQUATION.finditer(ALIGN.sub(align_rows, self.source))}
        destinations = re.findall(r'data-equation-target="([^"]+)"', entries)
        self.assertCountEqual(destinations, equations | {"fig:merge"})
        self.assertTrue(set(re.findall(r'data-equation="([^"]+)"', entries)) <= set(destinations))
        self.assertTrue((HERE / "merge.svg").is_file())
        self.assertIn('src="merge.svg"', entries)
        self.assertIn('href="' + SOURCE.name + '"', (HERE / "index.html").read_text(encoding="utf-8"))

    def test_pair_and_rank_proofs(self):
        for gone in ("lem:count", "lem:gain", "lem:unchanged", "lem:stable-word",
                     "text:returning-to-the-original-table", "def:tests", "def:stability"):
            self.assertNotIn(gone, self.items)
        for target, sources in {
            "lem:pair-return": ("def:pair-table", "def:closed", "def:kernel"),
            "th:regularizer": ("lem:closed-entry", "lem:pair-return", "lem:contract"),
            "cor:transfer": ("th:regularizer",),
            "lem:small-image": ("def:image-code", "def:table"),
            "th:short-ranks": ("lem:small-image", "th:sequence", "def:image-code"),
        }.items():
            for source in sources:
                self.assertIn((source, target), self.direct)
        for key, number in {"lem:pair-return": "2.8", "text:a-cycle-with-local-resets": "2.9",
                            "lem:small-image": "2.10", "th:short-ranks": "15.2"}.items():
            self.assertEqual(self.items[key]["number"], number)
        self.assertIn('src="pair-return.svg"', self.items["lem:pair-return"]["proof"])
        self.assertIn('data-ref="lem:pair-return"', self.items["th:regularizer"]["proof"])
        from generate import PAIR_FIGURE
        picture = PAIR_FIGURE.search(self.source)[1]
        stamp = "<!-- " + hashlib.sha256(picture.encode()).hexdigest() + " -->"
        self.assertTrue((HERE / "pair-return.svg").read_text(encoding="utf-8").startswith(stamp))
        page = (HERE / "index.html").read_text(encoding="utf-8")
        for link in ("/tree/main/revision/lean", "/blob/main/humanization/ver2/HUMAN_INPUT.md"):
            self.assertIn(link, page)

    def test_lean_guide(self):
        from generate import link_lean
        copies = [dict(item) for item in self.raw.values()]
        link_lean(copies)
        for item in copies:
            key = item["id"]
            self.assertEqual(item.get("lean"), self.items[key].get("lean"), key)
            if item["kind"] in {"Lemma", "Theorem", "Proposition", "Corollary"}:
                self.assertTrue(item["lean"], key)
        for key, name in {"lem:pair-return": "pair_never_merges",
                          "th:regularizer": "pair_bound", "cor:transfer": "pair_shortest_transfer",
                          "lem:small-image": "two_letter_images", "th:short-ranks": "short_word_ranks",
                          "prop:rank-limit": "prefix_rank_log"}.items():
            self.assertIn(name, {x["name"] for x in self.items[key]["lean"]})
        self.assertTrue((HERE / "HUMAN_INPUT.md").is_file())

    def test_revision(self):
        # The diagram is regenerated only if its actual TikZ source changes.
        from generate import PAIR_FIGURE
        images = PAIR_FIGURE.findall(self.source)
        self.assertEqual(len(images), 2)
        stamp = "<!-- " + hashlib.sha256(images[1].encode()).hexdigest() + " -->"
        self.assertTrue((HERE / "three-colors.svg").read_text(encoding="utf-8").startswith(stamp))
        self.assertIn('src="three-colors.svg"', self.items["lem:three-colors"]["proof"])
        self.assertIn("rank_fraction", {x["name"] for x in self.items["th:short-ranks"]["lean"]})
        for old in ["def:signal-tree", "lem:switch-tree", "def:blocked", "lem:trial-products"]:
            self.assertNotIn(old, self.items)
        for label, number in {"ap:th:diam": "A.1", "ap:prop:trans": "B.2",
                              "ap:prop:quot": "C.2", "ap:lem:dense": "D.1",
                              "ap:prop:descent": "E.1", "ap:lem:grow": "F.1"}.items():
            self.assertEqual(self.items[label]["number"], number)
            self.assertTrue(self.items[label]["title"])
        for a, b in [
            ("ap:lem:rank","ap:prop:quot"), ("ap:prop:quot","ap:cor:lift"),
            ("ap:cor:lift","ap:prop:descent"), ("ap:prop:trans","ap:prop:descent"),
            ("ap:prop:descent","ap:lem:grow"), ("ap:lem:grow","ap:th:diam"),
            ("ap:th:diam","lem:dict"), ("lem:three-colors","lem:row-inverses"),
            ("lem:aux-offset","lem:three-colors"), ("lem:orders","prop:leaf"),
            ("lem:pair-test",SIGNED), ("lem:pair-gate",SIGNED),
        ]:
            self.assertIn((a,b), self.direct)
        for i in self.items.values():
            for key in PARTS:
                self.assertNotIn("EXPLORER", i[key])

    def test_definitions(self):
        labels = re.findall(r"\\begin\{definition\}\[[^\]]+\]\\label\{(def:[^}]+)\}", self.source)
        definitions = [i for i in self.items.values() if i["kind"] == "Definition"]
        self.assertEqual(len(labels), self.source.count(r"\begin{definition}"))
        self.assertEqual([i["id"] for i in definitions], labels)
        counters = {}
        for item in definitions:
            key = item["id"]
            section = item["number"].split(".")[0]
            counters[section] = counters.get(section, 0) + 1
            self.assertRegex(section, r"^D[0-9]+$")
            self.assertEqual(item["number"], f"{section}.{counters[section]}")
            self.assertTrue(item["statement"].strip(), key)
            self.assertTrue(any(a == key for a, b in self.direct), f"Unused definition {key}")
        for key, item in self.items.items():
            if item["kind"] in {"Theorem", "Lemma", "Proposition", "Corollary", "Example"}:
                self.assertTrue(any(a in labels and b == key for a, b in self.direct),
                                f"No definitions attached to {key}")
        for key, dep in (("th:separation", "def:separation"), ("def:separation", "def:automata"),
                         ("def:phase", "def:period"), ("def:row-root", "def:row")):
            self.assertIn(f'data-ref="{dep}"', self.items[key]["statement"])
            self.assertIn((dep, key), self.direct)

    def test_graph(self):
        owners = {label: key for key, item in self.raw.items() for part in PARTS
                  for label in re.findall(LABEL, item[part])}
        self.assertEqual(self.data["edges"], dependencies(self.raw, owners))
        graph = self.data["graph"]
        full = graph["full"]
        nodes = full["nodes"]
        self.assertEqual(set(nodes), set(self.items))
        self.assertEqual(set(graph["focus"]), set(self.items))
        parents = {k: set() for k in nodes}
        for a, b, path in full["paths"]:
            self.assertIn((a, b), self.direct)
            parents[b].add(a)
            self.assertTrue(path.startswith("M"))
        ancestors = {}
        for key in TopologicalSorter(parents).static_order():
            ancestors[key] = parents[key].union(*(ancestors[k] for k in parents[key]))
        for a, b in self.direct:
            self.assertIn(a, ancestors[b], (a, b))
            for endpoint in (a, b):
                view = graph["focus"][endpoint]
                self.assertIn((a, b), {(f, t) for f, t, _ in view["paths"]})
        # The compact neighborhood has its own coordinates. It preserves every
        # direct connection at the selected node and all context between neighbors.
        from itertools import combinations
        reduced = {(a, b) for a, b, _ in full["paths"]}
        for key, view in graph["focus"].items():
            incident = {pair for pair in self.direct if key in pair}
            members = {key} | {k for edge in incident for k in edge}
            context = {(a, b) for a, b in reduced if a in members and b in members}
            self.assertEqual(set(view["nodes"]), members)
            self.assertEqual({(a, b) for a, b, _ in view["paths"]}, incident | context)
            for k, (x, y, w, h) in view["nodes"].items():
                self.assertEqual([w, h], nodes[k][2:])
                self.assertTrue(x - w / 2 >= 0 and x + w / 2 <= view["width"], key)
                self.assertTrue(y - h / 2 >= 0 and y + h / 2 <= view["height"], key)
            for (x, y, w, h), (u, v, a, b) in combinations(view["nodes"].values(), 2):
                self.assertTrue(abs(x-u) >= (w+a)/2 or abs(y-v) >= (h+b)/2, key)
        for k in ("cor:transfer", "prop:control", "prop:stages", "lem:threshold", "th:bounds"):
            self.assertIn(k, ancestors["th:separation"])
        self.assertIn(SIGNED, ancestors["raw:first"])
        self.assertIn("raw:recipe", ancestors["prop:uniform"])


if __name__ == "__main__":
    unittest.main()
