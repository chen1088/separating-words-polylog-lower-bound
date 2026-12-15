"""Link prose and Pandoc MathML to short notes and the paper's labeled results."""

from html import escape
from html.parser import HTMLParser
import re
import unicodedata
import xml.etree.ElementTree as ET


# Title, related TeX label, prose aliases and the explanation shown in the dialog.
# More specific phrases precede their shorter forms, e.g. "bounded request".
NOTES = {
    "sep": ("Sep and Sep₌", "th:separation", r"complete deterministic finite automat(?:on|a)|DFAs?",
        "Sep(u,v) is the fewest states in a complete DFA accepting exactly one of "
        "u and v. Sep(n) maximizes this over distinct words of length at most n. "
        "Sep<sub>=</sub>(n) restricts both words to length exactly n. On a binary table "
        "the two words must end at different states from some start."),
    "sepp": ("Sepp and Sepp₌", "lem:threshold", r"permutation automat(?:on|a)",
        "Each letter of a permutation automaton permutes all the states. Sepp(u,v) "
        "is the minimum size of a separating DFA with this restriction. Sepp(n) "
        "allows lengths up to n and Sepp<sub>=</sub>(n) requires both lengths to equal n."),
    "transformations": ("𝒯ₖ · transformations", "lem:threshold", r"transformation monoids?",
        "𝒯<sub>k</sub> contains all functions from {1,…,k} to itself. Words act on the "
        "right, so p(uv) = (pu)v. A binary table chooses the two functions for x and y."),
    "symmetric": ("𝔖ₖ · symmetric group", "th:bounds", r"symmetric groups?",
        "The symmetric group on k points consists of all permutations of those points. "
        "It is the group of invertible elements of the transformation monoid."),
    "alternating": ("𝔄ₖ · alternating group", "lem:dict", r"alternating groups?",
        "The alternating group on k points consists of the even permutations in the "
        "symmetric group. The 3-cycles generate it."),
    "lengths": ("h_T and h_S · shortest common lengths", "th:bounds", r"equal-length (?:binary )?identit(?:y|ies)",
        "h<sub>T</sub>(k) is the least length shared by both sides of a positive binary "
        "identity for all transformations on k points. h<sub>S</sub>(k) uses the symmetric "
        "group. Appending a common suffix preserves equality and distinctness."),
    "identity": ("Positive binary identity", "lem:threshold", r"positive (?:binary )?identit(?:y|ies)",
        "Distinct words u,v in x,y use no inverse letters and give u(X,Y) = v(X,Y) "
        "for every choice of X,Y in the given monoid. On binary tables this means both "
        "words have the same endpoint from every starting state."),
    "balance": ("Balanced pairs", "lem:threshold", r"balanced (?:positive binary )?(?:pairs?|identit(?:y|ies))|same letter counts",
        "Each letter occurs equally often in the two words. From an equal-length identity "
        "u = v one obtains a balanced pair uvz, vuz for any common suffix z."),
    "witness": ("Uₙ and Vₙ · the witnesses", "th:sequence", r"sequence of witnesses",
        "For n ≥ 2, take the lexicographically first pair u,v maximizing separation at "
        "length ⌊n/2⌋. Section 15 takes U<sub>n</sub> = uvz and V<sub>n</sub> = vuz, "
        "with z empty for even n and z = x for odd n. This gives a balanced pair."),
    "table": ("Binary table", "th:regularizer", r"binary tables?",
        "A nonempty finite set E with maps x,y from E to E specifies the transitions "
        "of a complete DFA. For a word W, EW is the set of all endpoints. Its size is "
        "the rank of W on the table. The empty word ε fixes every state."),
    "kernel": ("Kernel class", "lem:unchanged", r"kernel class(?:es)?|fibers?",
        "A kernel class of W on S is the nonempty set of all a in S with aW equal to "
        "one fixed endpoint. Extending W can merge these classes but cannot split them."),
    "return": ("Common return word", "th:regularizer", r"(?:common )?return words?",
        "The same nonempty word W works on every binary table of up to k states. "
        "On the image EW each of W, xW and yW acts as a permutation."),
    "walk": ("Stopped walk and local moves", "lem:stopped", r"stopped[ -]walks?|local moves?",
        "At each step the walk stops with probability p or chooses a uniform letter from "
        "the current alphabet. It must stop after N steps. G(a,b) counts the probability "
        "of stopping at b from a before that limit. H keeps b with G(b,b) ≥ 1/(8k²). "
        "Two points in H allow a local move if their three-step reachability sets meet."),
    "width": ("Width of a table", "lem:contract", r"(?<!row )widths?",
        "Within a strongly connected component choose points so no two distinct ones "
        "have edges in both directions. The largest possible set size over all components "
        "is the width. Width one gives both edges for every pair in a component."),
    "closed": ("Closed component", "lem:closed-entry", r"closed components?",
        "Every letter of the final alphabet maps the component into itself. A single word "
        "sends all states on all binary tables into closed components."),
    "tests": ("Counting test words", "lem:count", r"test words?",
        "N<sub>I,L</sub>(f) counts points a in I with af in L. The family ℱ of tests "
        "compares subsets I,J of a closed component. If both counts equal one for every "
        "test with the same target L, then |I| = |J|."),
    "stable": ("Stability on a component", "lem:stable-word", r"stability|stable image",
        "For a closed component C and current word Z, each block fZ with f in the family "
        "of test words maps CZ into itself. Stability means every such block maps CZ onto "
        "itself and thus permutes it."),
    "size": ("λ, Λ and the window length", "lem:diffwindow", r"log length",
        "After rounding k up to a power of two, put r<sub>*</sub> = log₂ k, "
        "λ = r<sub>*</sub> + 1 and Λ = 1 + log₂ λ. Section 3 sets R = k² and r = log₂ R. "
        "Log length means the logarithm of a common upper bound of at least two on "
        "expanded word lengths in the specified alphabet."),
    "order": ("ord · element order", "lem:preparation", r"element orders?",
        "The order of x is the least positive integer t with x<sup>t</sup> = 1. "
        "For a permutation it is the least common multiple of its cycle lengths."),
    "conjugation": ("Ad · conjugation", "lem:innerreturn", r"inner automorphisms?|conjugation",
        "Ad<sub>x</sub>(g) = xgx<sup>−1</sup>. Conjugation by an element of G is "
        "an inner automorphism of G."),
    "automorphism": ("Aut, Inn and Out", "lem:innerreturn", r"outer automorphisms?|automorphism groups?",
        "Aut(G) is the group of all isomorphisms G → G. The inner automorphisms form "
        "the normal subgroup Inn(G). The quotient Aut(G)/Inn(G) is Out(G)."),
    "support": ("supp · support", "lem:point-images", r"supports? of (?:a permutation|3-cycles?)",
        "The support of a permutation is the set of points it moves. The support of a "
        "3-cycle contains exactly three points."),
    "difference": ("Differences and their group", "lem:diffwindow", r"difference groups?",
        "For current letters x,y<sub>j</sub>, write D<sub>j</sub> = y<sub>j</sub>x<sup>−1</sup>. "
        "Conjugation by x repeated i times gives D<sub>i,j</sub>. The difference group H "
        "is generated by all these elements, and any R consecutive times suffice."),
    "mask": ("Masks, blanks and marks", "prop:control", r"masks?|initial marks?|preceding marks?",
        "A mask selects one current letter at every position. Zero selects x. A mark j "
        "selects y<sub>j</sub>. The selected word has value W<sub>a</sub>x<sup>L</sup>, "
        "where W<sub>a</sub> multiplies the differences D<sub>i,aᵢ</sub> in time order "
        "and a blank contributes 1."),
    "comparison": ("Comparison", "lem:normal", r"comparisons?",
        "Two distinct masks a,b of equal length form a comparison for a family if "
        "π(W<sub>a</sub>) = π(W<sub>b</sub>) on every assignment and for every surjection "
        "π from the difference group onto a group in the family."),
    "families": ("Natural and bounded families", "prop:control", r"(?:natural|bounded) famil(?:y|ies)",
        "The scales g are powers of two up to the least such power ≥ λ. At scale g the "
        "natural family consists of alternating groups of degree 10 through min(k,2<sup>g</sup>). "
        "The bounded family consists of nonabelian simple groups of order at most 2<sup>λg</sup>."),
    "stream": ("Stream and period h", "lem:phaseorder", r"(?:prepared )?streams?|periods?(?! trees?\b)",
        "Applying the quotient map π to the differences gives the list d<sub>i</sub> "
        "with entries d<sub>i,j</sub> = π(D<sub>i,j</sub>). The period h is the least "
        "positive shift matching the entire stream by one automorphism. After preparation "
        "the shift is conjugation by a unique return element v."),
    "return-element": ("v · return element", "lem:innerreturn", r"return elements?",
        "On a prepared stream shifting forward one period replaces every entry z by "
        "vzv<sup>−1</sup>. The return element v is unique because the group has trivial center."),
    "preparation": ("Preparation and eligible periods", "lem:preparation", r"preparation|eligible periods?",
        "Replacing the first letter by a suitable power preserves the difference group "
        "and removes all prime divisors ≤ B = 512λ² from its order. An eligible period "
        "satisfies 1 ≤ h ≤ R and has no prime divisor ≤ B."),
    "chain": ("Subnormal chains", "lem:crude", r"subnormal(?: chains?| subgroups?)?|composition series",
        "A subgroup is subnormal if a descending chain reaches it from the whole group "
        "with every term normal in the preceding one. A chain ending at 1 whose successive "
        "quotients are simple is a composition series."),
    "socle": ("Solvable radical and socle", "lem:pieces", r"solvable radical|socle",
        "The solvable radical V is the largest solvable normal subgroup of G. The socle "
        "of G/V is generated by its minimal nontrivial normal subgroups. The action on "
        "their simple components is analyzed first."),
    "signed": ("Positive, signed and mixed words", "lem:padding", r"(?:positive|signed|mixed) words?",
        "A positive word uses input letters alone. A signed word may also use inverses. "
        "A mixed word may use group constants. The degree of a signed word counts forward "
        "occurrences minus inverse occurrences."),
    "diameter": ("Signed diameter", "lem:product", r"signed diameters?",
        "The least bound Δ such that every element has a signed word of length at most "
        "Δ in the given generating list."),
    "candidate": ("Positive inverse candidates", "lem:merge-inv", r"(?:positive )?inverse candidates?|positive invers(?:es?|ion)",
        "A candidate supplies a positive word for each input letter. It is correct on an "
        "assignment when all these words give the respective inverses there. The merging "
        "construction needs just one correct candidate on each assignment."),
    "mixed": ("Mixed identity", "prop:mixed", r"mixed identit(?:y|ies)",
        "A nontrivial word with group constants evaluates to 1 for every substitution. "
        "Section 6 uses a product (gc<sub>1</sub>)⋯(gc<sub>L</sub>) with even constants "
        "and only forward occurrences of g."),
    "phi": ("Φ · reading an even conjugator", "lem:read", r"even conjugator",
        "The list 𝒟 contains all 3-cycles in a fixed order. From 𝒟 and its entrywise "
        "conjugate by g, the signed word Φ recovers the even permutation g."),
    "tablebits": ("Point table", "prop:selector", r"point tables?",
        "For a labeled permutation s the entry (i,j) is 1 exactly when is = j. Padding "
        "with zeros to degree k lets one circuit work across different degrees."),
    "bounded": ("ℓ_b and the bounded order parameter", "prop:uniform", None,
        "For |G| ≤ q = 2<sup>b</sup> put ℓ<sub>b</sub> = (b+1)(1+⌊log₂(b+1)⌋). "
        "Section 9 takes b = 32λg for the bounded family."),
    "psi": ("Ψ · recovering the conjugator", "raw:conj", r"conjugator recovery",
        "For a list Y containing every element of an admissible bounded group, the "
        "signed word Ψ on Y and its entrywise conjugate gYg<sup>−1</sup> returns g."),
    "schedule": ("Schedule", "prop:preceding-mark", r"schedules?",
        "A schedule is a mask evaluated on a prepared stream. A blank contributes 1 "
        "and a mark ν at time i contributes d<sub>i,ν</sub>. Each position takes one "
        "current letter, including a blank. Multiply the contributions in time order."),
    "raw": ("Raw letters", "prop:preceding-mark", r"raw letters?",
        "At time i use the entries from d<sub>i</sub> through d<sub>i+3R</sub>. A signed "
        "word in these entries can reuse positions, take inverses and choose the order."),
    "window": ("Generating window and signature", "lem:window-signature", r"(?:generating )?windows?|signatures?",
        "A(i) contains the R consecutive lists starting at i, in order. Its signature "
        "χ(A) records equality tests on signed words. Two signatures agree precisely "
        "when an isomorphism matches the windows entry by entry."),
    "phase": ("Phase of a stream", "lem:detect-return", r"(?:starting )?phases?",
        "In a period of h windows the lexicographically least signature has phase "
        "h − 1. The next window starts phase 0. From phase j the minimum lies "
        "h − 1 − j steps ahead."),
    "shift": ("σ · shift by one position", "lem:schedule-concat", None,
        "K<sub>0</sub> = G<sup>h</sup> records schedule values at all h phases. The shift σ "
        "moves the next entry into each coordinate, wrapping the first entry around "
        "by conjugation with v. A suffix after t positions contributes σ<sup>t</sup>(W)."),
    "natural-request": ("Natural request", "prop:natural-window", r"natural requests?",
        "For fixed degree and period, specify each coordinate by an expression in the "
        "normalized entries, the conjugator v and model constants. Its depth counts "
        "layers of the operations allowed in Section 9."),
    "bounded-request": ("Bounded request", "prop:bounded-window", r"bounded requests?|public (?:dictionary )?letters?",
        "Use one signed word per coordinate. The public letters consist of the complete "
        "dictionary at phase h − 1, the return element v and one normalized period. "
        "Cost is the maximum length of these words."),
    "request": ("Request", "prop:leaf", r"requests?",
        "A request prescribes a tuple of values, one per starting phase. For an initial "
        "mark with tuple U, cancellation requires the suffix tuple σ<sup>−1</sup>(U<sup>−1</sup>). "
        "The natural family measures expression depth and the bounded family measures word length."),
    "tree": ("Period tree and offsets", "lem:periodtree", r"period trees?|tree of periods",
        "Each split divides eligible periods into S and T. For h in S, the offsets "
        "repeat modulo h every h indices and include a zero residue. For h in T, none "
        "is divisible by h. The periods at a leaf have a short common multiple."),
    "row": ("τ and ρ · row width and shift", "lem:joint-merge", r"row widths?|gap requests?|row requests?",
        "The T schedule repeats across a row. The S schedules occupy the intervening "
        "gaps and the final gap, repeating down columns. The row width τ determines "
        "the shift ρ = σ<sup>τ</sup>."),
    "singleton": ("Row response and singleton tuple", "prop:avoid", r"singleton tuples?|testing a singleton",
        "ℛ(Q) is the output of a row that repeats Q in its T positions. Set "
        "F<sub>0</sub>(Q) = ℛ(Q)ℛ(1)<sup>−1</sup>. The singleton I<sub>s</sub>(z) has z in "
        "coordinate s and 1 elsewhere. For periods without a zero residue, "
        "F<sub>0</sub>(I<sub>s</sub>(z)) keeps z at s. Other coordinates may change."),
}


MATH_NS = "http://www.w3.org/1998/Math/MathML"
ET.register_namespace("", MATH_NS)
MATH = re.compile(r"(<math\b[^>]*>.*?</math>)", re.S)
TERMS = [(key, note[2]) for key, note in NOTES.items() if note[2]]
TERM = re.compile(r"\b(?:" + "|".join(
    f"(?P<t{i}>{pattern})" for i, (_, pattern) in enumerate(TERMS)
) + r")\b", re.I)

TOKENS = {
    "Sep": "sep", "Sepp": "sepp", "λ": "size", "Λ": "size", "ε": "table",
    "ord": "order", "Ad": "conjugation", "Aut": "automorphism", "Inn": "automorphism",
    "Out": "automorphism", "supp": "support", "Φ": "phi", "Ψ": "psi", "σ": "shift",
    "χ": "window",
}
VARIANTS = {
    ("fraktur", "A"): "alternating", ("fraktur", "S"): "symmetric",
    ("script", "T"): "transformations", ("script", "F"): "tests",
    ("script", "G"): "stable", ("script", "D"): "phi", ("script", "R"): "singleton",
}
ROW_ITEMS = {"text:physical-positions", "text:blocks-of-rows", "lem:universal-gaps",
             "lem:row-root", "prop:zero", "prop:avoid", "lem:row-slot",
             "lem:row-inverses", "lem:row-test", "lem:joint-merge", "lem:tree-duration"}
STREAM_ITEMS = ROW_ITEMS | {
    "lem:phaseorder", "lem:innerreturn", "prop:preceding-mark", "lem:window-signature",
    "lem:detect-return", "lem:recover-period", "lem:schedule-concat", "lem:case-tests",
    "prop:natural-window", "prop:bounded-window", "prop:leaf", "sec:merge",
}
DIFFERENCE_ITEMS = {"lem:diffwindow", "lem:normal", "lem:phaseorder", "lem:preparation",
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
        if base == "h" and index in {"S", "T"}:
            return "lengths"
        if base == "ℓ" and index == "b":
            return "bounded"
        if base == "W" and index in {"a", "b"}:
            return "mask"
        if base == "K" and index == "0":
            return "shift"
        if base == "D" and ("," in index or index == "j") and item in DIFFERENCE_ITEMS:
            return "difference"
        if base == "d" and "," in index:
            return "stream"
        if base == "I" and index in {"s", "w"} and item in ROW_ITEMS:
            return "singleton"
        if base in {"U", "V", "s"} and index == "n" and item in {"th:separation", "th:sequence"}:
            return "witness"
    if tag(node) not in {"mi", "mo"}:
        return None
    value = glyphs(node)
    variant = node.get("mathvariant")
    if variant in {"script", "fraktur"}:
        return VARIANTS.get((variant, unicodedata.normalize("NFKC", value)))
    if value in {"ρ", "τ"} and item in ROW_ITEMS:
        return "row"
    if value == "h" and item in STREAM_ITEMS:
        return "stream"
    if value == "v" and item in STREAM_ITEMS and item != "lem:phaseorder":
        return "return-element"
    if value == "H" and item in {"lem:stopped", "lem:list", "lem:contract"}:
        return "walk"
    if value == "H" and item in DIFFERENCE_ITEMS:
        return "difference"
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
            if item != "notation:" + key:
                node.attrib.update({
                    "data-ref": "notation:" + key, "data-symbol": "", "role": "button",
                    "tabindex": "0", "aria-label": "Look up " + NOTES[key][0],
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
            ref = "notation:" + key
            if ref == self.item:
                return match[0]
            if key == "comparison" and self.item in {
                "prop:selector", "lem:recognize-triple", "text:formal-statements",
            }:
                return match[0]
            if key == "width" and self.item in ROW_ITEMS:
                return match[0]
            return (f'<button type="button" data-symbol="" data-ref="{ref}">'
                    f'{escape(match[0])}</button>')

        self.output.append(text if self.protected else TERM.sub(replace, text))


def annotate(fragment, item_id, manuscript="polylog"):
    """Preserve the rendered text and TeX annotations while adding lookup controls."""
    linker = ProseLinker(item_id)
    for part in MATH.split(fragment):
        if part.startswith("<math"):
            linker.output.append(part if linker.protected else link_math(part, item_id))
        else:
            linker.feed(part)
    linker.close()
    return "".join(linker.output)


def glossary(manuscript="polylog", by_id=None):
    """Result numbers follow the current copy even after statements are reordered."""
    notes = []
    for key, (title, label, _, body) in NOTES.items():
        item_id = "notation:" + key
        caption = "Related result"
        if by_id is not None:
            target = by_id[label]
            caption = f'{target["kind"]} {target["number"]}'
        source = f'<p><a href="#{label}" data-ref="{label}">{escape(caption)}</a></p>'
        notes.append({"id": item_id, "kind": "Notation", "title": title,
                      "statement": annotate(f"<p>{body}</p>{source}", item_id, manuscript)})
    return notes
