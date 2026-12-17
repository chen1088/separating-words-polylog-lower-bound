"""Link terms and native MathML to numbered definitions from the review TeX."""

from html import escape
from html.parser import HTMLParser
import re
import unicodedata
import xml.etree.ElementTree as ET


# Order matters for overlapping phrases. The explanation and number always
# come from the definition in the manuscript, never from a separate glossary.
ALIASES = {
    "automata": r"complete deterministic finite automat(?:on|a)|DFAs?|permutation automat(?:on|a)|empty word",
    "separation": r"separation number|separating automat(?:on|a)|separating DFAs?",
    "monoids": r"(?:full )?transformation monoids?|symmetric groups?|alternating groups?|monoids?|transpositions?",
    "lengths": r"shortest (?:equal-length |positive )?(?:binary )?identit(?:y|ies)",
    "identity": r"positive (?:binary )?identit(?:y|ies)|balanced(?: (?:positive )?(?:binary )?(?:pairs?|identit(?:y|ies)))?|same letter counts",
    "witness": r"sequence of witnesses",
    "table": r"binary tables?",
    "kernel": r"kernel class(?:es)?|fibers?",
    "return": r"(?:common )?return words?",
    "choices": r"unfinished requirements?",
    "alphabet": r"strongly connected components?|reachability sets?",
    "walk": r"stopped[ -]walks?|return probabilit(?:y|ies)",
    "local": r"local moves?",
    "width": r"separated sets?|(?<!row )widths?",
    "replacement": r"marked words?|alphabet replacement",
    "closed": r"closed components?",
    "pair-table": r"pair tables?",
    "image-code": r"substitution with a common word",
    "parameters": r"log length|window length",
    "group": r"element orders?|cyclic groups?|abelian groups?",
    "conjugation": r"centralizers?|commutators?|conjugation|3-cycles?",
    "quotient": r"normal subgroups?|normal closure|simple quotients?|quotient groups?|simple groups?",
    "maps": r"inner automorphisms?|outer automorphisms?|automorphism groups?|automorphisms?|epimorphisms?|homomorphisms?|isomorphisms?|embeddings?",
    "differences": r"difference groups?",
    "mask": r"masks?|initial marks?|preceding marks?",
    "comparison": r"comparisons?",
    "families": r"(?:natural|bounded) famil(?:y|ies)|scales?",
    "inner-return": r"return elements?",
    "preparation": r"preparation|prepared alphabet|prepared streams?",
    "action": r"primitive actions?|transitive actions?|orbits?",
    "stage": r"stage boundar(?:y|ies)|stages?",
    "subnormal": r"subnormal(?: chains?| subgroups?)?|composition series",
    "socle": r"solvable radical|socle",
    "solvable": r"derived series|derived subgroups?|solvable groups?",
    "words": r"(?:positive|signed|mixed) words?|signed diameters?",
    "products": r"direct products?",
    "product-sets": r"product sets?",
    "sampling": r"total variation(?: distance)?|random words?",
    "template": r"(?:positive )?inverse candidates?|positive invers(?:es?|ion)|inverse templates?",
    "degree": r"degree[- ]zero|positive expansion",
    "support": r"supports? of (?:a permutation|3-cycles?)",
    "labels": r"separated labels?",
    "mixed": r"(?:strong )?mixed identit(?:y|ies)",
    "even-reader": r"even conjugator",
    "circuit": r"Boolean circuits?|equality tests?",
    "error": r"nontrivial errors?|errors vanish",
    "faithful": r"faithful tables?",
    "point-table": r"point tables?",
    "point-name": r"point names?|intersection test",
    "bounded-reader": r"conjugator recovery",
    "dictionary": r"complete lists?|dictionar(?:y|ies)",
    "signal-tree": r"signal trees?",
    "trial-product": r"trial products?",
    "schedule": r"schedules?",
    "raw-letters": r"raw letters?",
    "window": r"(?:generating )?windows?",
    "signature": r"signatures?",
    "phase": r"(?:starting )?phases?",
    "period-data": r"normalized entries|common labels",
    "semidirect": r"semidirect products?",
    "natural-request": r"natural requests?",
    "bounded-request": r"bounded requests?|public (?:dictionary )?letters?|public dictionary",
    "gap-shift": r"gap requests?|shift correction",
    "node-request": r"parent requests?|child requests?|root requests?",
    "request": r"requests?",
    "factorization-rule": r"factorization rules?|factor slots?",
    "period-tree": r"period trees?|tree of periods|eligible periods?",
    "period": r"streams?|periods?",
    "frequent": r"frequent primes?|frequent prime divisors?",
    "blocked": r"blocked primes?",
    "row": r"row widths?|row shifts?|row layout",
    "gaps": r"(?:allowed )?gap values?",
    "response": r"row requests?|row responses?|singleton tuples?|testing a singleton",
    "local-response": r"local response condition",
    "probe": r"probes?(?: responses?)?",
    "duration": r"reserved durations?",
}

MATH_NS = "http://www.w3.org/1998/Math/MathML"
ET.register_namespace("", MATH_NS)
MATH = re.compile(r"(<math\b[^>]*>.*?</math>)", re.S)
TERMS = list(ALIASES.items())
TERM = re.compile(r"\b(?:" + "|".join(
    f"(?P<t{i}>{pattern})" for i, (_, pattern) in enumerate(TERMS)
) + r")\b", re.I)

TOKENS = {
    "Sep": "separation", "Sepp": "separation", "λ": "parameters", "Λ": "parameters", "ε": "automata",
    "ord": "group", "Ad": "conjugation", "Aut": "maps", "Inn": "maps",
    "Out": "maps", "supp": "support", "Φ": "even-reader", "Ψ": "bounded-reader", "σ": "shift",
    "χ": "signature",
}
VARIANTS = {
    ("fraktur", "A"): "monoids", ("fraktur", "S"): "monoids",
    ("script", "T"): "monoids", ("script", "D"): "support", ("script", "R"): "response",
}
ROW_ITEMS = {"def:row", "def:gaps", "def:gap-shift", "def:row-root", "def:response",
             "def:row-block", "def:probe", "def:natural-probes", "def:bounded-probes",
             "def:local-response", "def:duration", "text:physical-positions", "text:blocks-of-rows", "lem:universal-gaps",
             "lem:row-root", "prop:zero", "prop:avoid", "lem:row-slot",
             "lem:row-inverses", "lem:row-test", "lem:joint-merge", "lem:tree-duration"}
STREAM_ITEMS = ROW_ITEMS | {
    "def:schedule", "def:window", "def:shift", "def:period-data", "def:leaf-block", "def:node-request",
    "lem:phaseorder", "lem:innerreturn", "prop:preceding-mark", "lem:window-signature",
    "lem:detect-return", "lem:recover-period", "lem:schedule-concat", "lem:case-tests",
    "prop:natural-window", "prop:bounded-window", "prop:leaf", "sec:merge",
}
DIFFERENCE_ITEMS = {"def:mask", "def:period", "def:comparison", "def:preparation",
                    "lem:diffwindow", "lem:normal", "lem:phaseorder", "lem:preparation",
                    "lem:innerreturn", "lem:abelian", "prop:control", "prop:stages",
                    "lem:crude", "lem:solvable", "lem:detect-return", "prop:preceding-mark"}


def tag(node):
    return node.tag.rsplit("}", 1)[-1]


def glyphs(node):
    return "".join(node.itertext()).strip().replace("\u2061", "")


def lookup(node, item):
    """Only link distinctive notation. H, ρ, τ and other local names change meaning."""
    if tag(node) in {"msub", "msubsup"}:
        base, index = map(glyphs, node[:2])
        if base == "C" and index == "D" and item in {"lem:small-image", "th:short-ranks"}:
            return "image-code"
        if base == "h" and index in {"S", "T"}:
            return "lengths"
        if base == "ℓ" and index == "b":
            return "bounded"
        if base == "W" and index in {"a", "b"}:
            return "mask"
        if base == "K" and index == "0":
            return "shift"
        if base == "D" and ("," in index or index == "j") and item in DIFFERENCE_ITEMS:
            return "differences"
        if base == "d" and "," in index:
            return "period"
        if base in {"G", "F"} and index in {"0", "j"} and item in ROW_ITEMS:
            return "response" if base == "F" and index == "0" else "probe"
        if base == "B" and index == "0" and item in ROW_ITEMS:
            return "row-block"
        if base == "I" and index in {"s", "w"} and item in ROW_ITEMS:
            return "response"
        if base in {"U", "V", "s"} and index == "n" and item == "th:sequence":
            return "witness"
    if tag(node) not in {"mi", "mo"}:
        return None
    value = glyphs(node)
    variant = node.get("mathvariant")
    if variant in {"script", "fraktur"}:
        return VARIANTS.get((variant, unicodedata.normalize("NFKC", value)))
    if value == "σ" and item not in STREAM_ITEMS and item not in {"def:semidirect", "prop:control"}:
        return None
    if value in {"ρ", "τ"} and item in ROW_ITEMS:
        return "row"
    if value == "h" and item in STREAM_ITEMS:
        return "period"
    if value == "v" and item in STREAM_ITEMS and item != "lem:phaseorder":
        return "inner-return"
    if value == "H" and item in {"lem:stopped", "lem:list", "lem:contract"}:
        return "walk"
    if value == "H" and item in DIFFERENCE_ITEMS:
        return "differences"
    if value == "W" and item in {"th:regularizer", "cor:transfer", "text:returning-to-the-original-table"}:
        return "return"
    return TOKENS.get(value)


def link_math(markup, item):
    root = ET.fromstring(markup)

    def visit(node):
        if tag(node) in {"annotation", "annotation-xml"} or node.get("data-ref"):
            return
        key = lookup(node, item)
        if key:
            if item != "def:" + key:
                node.attrib.update({
                    "data-ref": "def:" + key, "data-symbol": "", "role": "button",
                    "tabindex": "0", "aria-label": "Look up " + key.replace("-", " "),
                })
            return
        for child in node:
            visit(child)

    visit(root)
    return ET.tostring(root, encoding="unicode", short_empty_elements=False)


class ProseLinker(HTMLParser):
    """Leave links, code, literal markup and existing controls untouched."""

    def __init__(self, item):
        super().__init__(convert_charrefs=False)
        self.item = item
        self.output = []
        self.protected = []

    def handle_starttag(self, name, attrs):
        self.output.append(self.get_starttag_text())
        if name in {"a", "button", "code", "pre", "svg"} or "data-ref" in dict(attrs):
            self.protected.append(name)

    def handle_startendtag(self, name, attrs):
        self.output.append(self.get_starttag_text())

    def handle_endtag(self, name):
        self.output.append(f"</{name}>")
        if self.protected and self.protected[-1] == name:
            self.protected.pop()

    def handle_entityref(self, name):
        self.output.append(f"&{name};")

    def handle_charref(self, name):
        self.output.append(f"&#{name};")

    def handle_comment(self, comment):
        self.output.append("<!--" + comment + "-->")

    def handle_data(self, text):
        def replace(match):
            key = TERMS[int(match.lastgroup[1:])][0]
            ref = "def:" + key
            if ref == self.item:
                return match[0]
            if key == "stage" and self.item in {"def:replacement", "lem:schedule-concat"}:
                return match[0]
            if key == "families" and self.item in {
                "th:separation", "text:length-scales", "text:earlier-work-and-the-role-of-positivity",
            } and match[0].lower().startswith("scale"):
                return match[0]
            if key == "comparison" and self.item in {
                "prop:selector", "lem:recognize-triple", "text:formal-statements",
            }:
                return match[0]
            if key in {"probe", "response", "row", "gap-shift", "gaps"} and self.item not in ROW_ITEMS:
                return match[0]
            if key == "width" and self.item in ROW_ITEMS:
                return match[0]
            return (f'<button type="button" data-symbol="" data-ref="{ref}">'
                    f'{escape(match[0])}</button>')

        self.output.append(text if self.protected else TERM.sub(replace, text))


def annotate(fragment, item_id):
    """Preserve the rendered text and TeX annotations while adding lookup controls."""
    linker = ProseLinker(item_id)
    for part in MATH.split(fragment):
        if part.startswith("<math"):
            linker.output.append(part if linker.protected else link_math(part, item_id))
        else:
            linker.feed(part)
    linker.close()
    return "".join(linker.output)


def check_targets(items):
    keys = set(ALIASES) | set(TOKENS.values()) | set(VARIANTS.values())
    missing = [k for k in sorted(keys) if items.get("def:" + k, {}).get("kind") != "Definition"]
    if missing:
        raise ValueError(f"Unknown definition targets: {missing}")
