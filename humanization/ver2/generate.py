"""Build the offline explorer from the review TeX and the local Lean proof guide."""

import hashlib
import html
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "superpolylogarithmic_lower_bound.tex"
OUTPUT = HERE / "data.js"
KINDS = "definition|theorem|lemma|proposition|corollary|example"
LABEL = r"\\label\{([^}]+)\}"
REFERENCE = re.compile(r"\\(eqref|ref)\{([^}]+)\}")
BLOCK = re.compile(
    r"\\begin\{(?P<kind>" + KINDS + r"|proof)\}(?:\[(?P<title>[^\]]+)\])?"
    r"\s*(?P<body>.*?)\\end\{(?P=kind)\}", re.S
)
HEADING = re.compile(
    r"^\\(?P<kind>(?:sub){0,2}section)(?P<star>\*?)\{(?P<title>(?:[^{}\n]|\{[^}]*\})+)\}"
    r"(?P<labels>(?:\s*\\label\{[^}]+\})*)", re.M
)
PARTS = ("statement", "proof", "context")
SIGNED = "text:uniform-signed"


def slug(title):
    return "text:" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


def clean(text):
    return re.sub(r"\\resultmark\{[^}]+\}|\\definitionmark\b", "", text).strip()


def extract(source):
    # Preserve newlines for links to the review file. Ignore headings inside
    # proofs, e.g. the subsubsections in the proof of the selector.
    text = re.sub(r"(?m)(?<!\\)%[^\n]*", "", source)
    text = text[:text.index(r"\begin{thebibliography}")]
    text = re.sub(r"\\clearpage\s*\\begingroup.*?(?:\\endgroup|$)",
                  lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    appendix = text.index(r"\appendix")
    text = text.replace(r"\appendix", " " * len(r"\appendix"))
    blocks = list(BLOCK.finditer(text))
    headings = [m for m in HEADING.finditer(text)
                if not any(b.start() < m.start() < b.end() for b in blocks)]
    items, sections = {}, {}
    section = ""
    subsection = None
    sec = sub = subsub = counter = definition = 0
    last = None
    letter = 0

    def line(offset):
        return 1 + text.count("\n", 0, offset)

    def add(key, kind, number, title, body, position, context=""):
        if key in items:
            raise ValueError(f"Duplicate TeX label or reader ID {key}")
        items[key] = dict(id=key, kind=kind, number=number, title=title, section=section,
                          statement=clean(body), context=clean(context), proof="", line=line(position))
        if subsection:
            items[key]["subsection"] = subsection
        return key

    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, re.S)
    if abstract:
        add("text:abstract", "Overview", "", "Abstract",
            abstract[1] + text[abstract.end():headings[0].start()], abstract.start())

    for index, head in enumerate(headings):
        end = headings[index+1].start() if index+1 < len(headings) else len(text)
        title = head["title"].replace("---", "—").replace("--", "–")
        labels = re.findall(LABEL, head["labels"])
        is_section = head["kind"] == "section"
        if head["star"]:
            number, section, subsection = "", title, None
        elif is_section:
            if head.start() > appendix:
                letter += 1
                sec = chr(ord("A") + letter - 1)
            else:
                sec += 1
            section, subsection = title, None
            sub = subsub = counter = definition = 0
            number = str(sec)
        elif head["kind"] == "subsection":
            sub += 1
            subsub = 0
            number = f"{sec}.{sub}"
            subsection = dict(number=number, title=title)
        else:
            subsub += 1
            number = f"{sec}.{sub}.{subsub}"
            subsection = dict(number=number, title=title)

        group = [b for b in blocks if head.end() <= b.start() < end]
        target = None
        cursor = head.end()
        if not group and clean(text[cursor:end]):
            kind = "Overview" if head["star"] else ("Section" if is_section else "Subsection")
            target = add(labels[0] if labels else slug(title), kind, number, title,
                         text[cursor:end], head.start())
            cursor = end
        # Preserve section cards and their existing annotations when setup
        # prose becomes numbered definitions. Link to each new card in place.
        overview = bool(group) and all(b["kind"] == "definition" for b in group)
        if overview:
            kind = "Section" if is_section else "Subsection"
            target = add(labels[0] if labels else slug(title), kind, number, title, "", head.start())
        for block in group:
            gap = clean(text[cursor:block.start()])
            cursor = block.end()
            body = clean(block["body"])
            name = block["title"] or ""
            if block["kind"] == "proof":
                # In Section 4 the proof is anonymous but its subsection names the result.
                ref = REFERENCE.search(name or (title if title.startswith("Proof of ") else ""))
                key = ref[2] if ref else last
                if key not in items:
                    raise ValueError(f"Unattached proof at line {line(block.start())}")
                if name.startswith("Signed part of "):
                    # The signed assertion is used to prove the positive assertion.
                    # Give it its own node so that the corollaries fit between them.
                    parent = items[key]
                    key = add(SIGNED, "Proof", parent["number"] + "a", "Signed part of " + parent["title"],
                              r"This step establishes the signed assertion of Proposition~\ref{prop:uniform}."
                              + "\n\n" + parent["statement"], block.start())
                item = items[key]
                if item["proof"] and key != "prop:avoid":
                    raise ValueError(f"Unexpected second proof of {key}")
                if key == "prop:uniform":
                    body = (r"The signed part is proved " + r"\href{explorerref:" + SIGNED +
                            r"}{separately}." + "\n\n" + r"\paragraph{Positive part.} " + body)
                if key == "prop:avoid":
                    heading = name.split(" in ", 1)[1].capitalize()
                    body = r"\paragraph{" + heading + ".} " + body
                item.setdefault("proofLine", line(block.start()))
                item.setdefault("proofLines", []).append(line(block.start()))
                item["proof"] = "\n\n".join(filter(None, (item["proof"], gap, body)))
            else:
                is_def = block["kind"] == "definition"
                if is_def:
                    definition += 1
                    display_number = f"D{sec}.{definition}"
                else:
                    counter += 1
                    display_number = f"{sec}.{counter}"
                label = re.match(LABEL, body)
                if label:
                    body = body[label.end():].strip()
                key = label[1] if label else slug(name or f"{block['kind']}-{sec}-{counter}")
                if is_def and (not key.startswith("def:") or not name):
                    raise ValueError(f"Definition at line {line(block.start())} needs a title and def: label")
                if overview:
                    heading = r"Definition~\ref{" + key + "} (" + name + ")."
                    items[target]["statement"] += "\n\n" + gap + "\n\n" + heading
                    gap = ""
                last = add(key, block["kind"].title(), display_number, name, body, block.start(), gap)
            target = target or key
        tail = clean(text[cursor:end])
        if overview:
            items[target]["statement"] = (items[target]["statement"] + "\n\n" + tail).strip()
        elif tail:
            if target is None:
                raise ValueError(f"Unassigned text in {title}")
            if tail.startswith(r"\paragraph{How short must"):
                add("text:length-scales", "Overview", "", "How short must the identities be?",
                    tail, cursor + len(text[cursor:end]) - len(text[cursor:end].lstrip()))
            else:
                items[key]["context"] = (items[key]["context"] + "\n\n" + tail).strip()
        for label in labels:
            sections[label] = dict(number=number, item=target)
    for item in items.values():
        if item["kind"] in {"Theorem", "Lemma", "Proposition", "Corollary"} and not item["proof"]:
            raise ValueError(f"Missing proof for {item['id']}")
    if sum(len(i.get("proofLines", [])) for i in items.values()) != text.count(r"\begin{proof}"):
        raise ValueError("Some proofs were not attached")
    return items, sections


# Links in the prose include previews and applications as well as hypotheses.
# These extra dependencies record proofs elsewhere in the paper, including
# arguments made between numbered environments and uses by name.
USES = {
    "th:bounds": ["sec:sum", "prop:stages", "lem:abelian", "lem:normal", "lem:preparation"],
    "th:regularizer": ["lem:contract", "lem:closed-entry", "lem:pair-return"],
    "lem:closed-entry": ["lem:contract"],
    "lem:diffwindow": ["sec:reduce"],
    "lem:innerreturn": ["prop:selector"],
    "lem:crude": ["lem:normal", "lem:preparation", "lem:abelian", "prop:control"],
    "sec:sum": ["prop:control", "prop:stages", "lem:abelian"],
    "lem:product": ["sec:tools"],
    "lem:lookup": ["sec:mixed"],
    "lem:dict": ["sec:names"],
    "prop:selector": ["lem:recognize-triple"],
    SIGNED: ["raw:count"],
    "prop:uniform": [SIGNED],
    "lem:detect-return": ["lem:innerreturn"],
    "lem:schedule-concat": ["lem:innerreturn"],
    "sec:merge": ["lem:periodtree"],
    "text:physical-positions": ["sec:merge", "lem:frequent"],
    "prop:zero": ["lem:universal-gaps", "text:physical-positions"],
    "text:blocks-of-rows": ["text:physical-positions", "lem:padding"],
    "lem:row-slot": ["prop:mixed", "text:blocks-of-rows"],
    "lem:row-inverses": ["text:blocks-of-rows"],
    "lem:row-test": ["text:blocks-of-rows"],
    "prop:avoid": ["text:blocks-of-rows"],
    "th:sequence": ["sec:verification"],
}

# Mathematical notation is often used without an explicit TeX reference.
# These are direct reading prerequisites, keyed by stable labels, never numbers.
DEFINITIONS_USED = {
    "lem:prescribed": "point-table circuit labels",
    "ap:th:diam": "group action monoids",
    "ap:lem:powers": "products group quotient",
    "ap:prop:trans": "action socle quotient",
    "ap:lem:rank": "group",
    "ap:prop:quot": "action socle quotient maps",
    "ap:cor:lift": "action maps support",
    "ap:lem:dense": "product-sets support",
    "ap:prop:descent": "action conjugation support",
    "ap:lem:support": "conjugation sampling support",
    "ap:lem:grow": "action product-sets",

    "th:separation": "automata separation identity",
    "th:bounds": "identity monoids lengths",
    "lem:threshold": "automata separation monoids lengths identity",
    "th:regularizer": "table return replacement pair-table closed",
    "cor:transfer": "lengths identity return",
    "lem:choose": "choices",
    "lem:stopped": "alphabet walk local",
    "lem:list": "choices walk local",
    "lem:contract": "width replacement local",
    "lem:closed-entry": "closed width replacement",
    "lem:pair-return": "kernel pair-table closed alphabet",
    "lem:small-image": "table monoids lengths identity image-code",
    "def:image-code": "automata identity",
    "prop:rank-limit": "table automata separation",
    "th:short-ranks": "witness identity table image-code separation",
    "text:a-cycle-with-local-resets": "width replacement",
    "lem:diffwindow": "parameters differences quotient",
    "lem:escape": "quotient conjugation group",
    "lem:normal": "comparison differences maps",
    "lem:phaseorder": "period families maps",
    "lem:preparation": "preparation differences",
    "lem:innerreturn": "inner-return preparation period",
    "lem:abelian": "comparison group",
    "prop:control": "families preparation mask comparison",
    "prop:stages": "stage action subnormal socle",
    "lem:crude": "stage subnormal",
    "lem:solvable": "stage solvable",
    "lem:pieces": "socle maps",
    "sec:sum": "stage parameters",
    "lem:product": "products words quotient conjugation",
    "lem:slots": "product-sets words",
    "lem:walk": "sampling words",
    "lem:merge-inv": "template",
    "lem:padding": "degree",
    "lem:lookup": "labels",
    "lem:read": "even-reader support",
    "prop:mixed": "mixed interval-product support",
    "lem:conditional-cycle": "interval-product support",
    "lem:dict": "natural support",
    "lem:randomize": "error",
    "lem:exact": "names error",
    "lem:candidate-circuit": "faithful circuit",
    "prop:selector": "point-table point-name circuit natural",
    "lem:recognize-triple": "support",
    "lem:point-images": "point-name",
    "lem:invert": "natural mixed template",
    "prop:uniform": "bounded dictionary signal",
    "text:uniform-signed": "signal dictionary bounded circuit",
    "raw:count": "dictionary bounded",
    "lem:pair-gate": "signal bounded",
    "lem:pair-test": "signal bounded circuit",
    "lem:orders": "bounded",
    "lem:three-colors": "period offsets",
    "lem:aux-offset": "frequent offsets",
    "raw:first": "signal",
    "raw:conj": "bounded-reader",
    "raw:recipe": "dictionary bounded-reader template",
    "prop:preceding-mark": "schedule raw-letters request",
    "lem:window-signature": "window signature dictionary",
    "lem:detect-return": "period signature",
    "lem:recover-period": "phase period-data raw-letters",
    "lem:schedule-concat": "semidirect shift schedule",
    "lem:case-tests": "request phase signature",
    "lem:fixed-condition": "words support",
    "lem:fixed-operations": "factorization-rule",
    "prop:natural-window": "natural-request raw-letters",
    "prop:bounded-window": "bounded-request raw-letters",
    "lem:periodtree": "period-tree offsets",
    "lem:frequent": "frequent offsets",
    "lem:randomcut": "frequent offsets",
    "lem:offsets": "frequent offsets",
    "prop:leaf": "node-request leaf-block degree",
    "sec:merge": "period-tree",
    "text:physical-positions": "row",
    "lem:universal-gaps": "gaps",
    "lem:row-root": "row-root semidirect",
    "prop:zero": "gap-shift row-root row node-request",
    "prop:avoid": "local-response response row node-request",
    "text:blocks-of-rows": "row-block probe",
    "lem:row-slot": "natural-probes local-response probe",
    "lem:row-inverses": "row-block natural-probes template",
    "lem:row-test": "bounded-probes local-response probe",
    "lem:joint-merge": "row node-request response",
    "lem:tree-duration": "duration node-request",
    "th:sequence": "witness separation identity",
    "def:support": "conjugation monoids",
    "def:bounded": "quotient",
    "def:factorization-rule": "support",
    "def:semidirect": "maps",
    "def:signature": "words",
    "def:raw-letters": "parameters",
    "def:preparation": "differences",
    "def:response": "shift",
    "def:row-block": "shift",
    "def:period-data": "inner-return",
    "def:bounded-request": "dictionary",
    "def:window": "parameters",
    "def:request": "families",
    "def:row-root": "node-request",
    "def:natural-probes": "support",
    "def:duration": "node-request",
    "def:witness": "identity",
}


def dependencies(items, owners):
    edges = {(dep, key) for key, deps in USES.items() for dep in deps}
    for key, names in DEFINITIONS_USED.items():
        edges.update(("def:" + name, key) for name in names.split())
    for key, item in items.items():
        if item["kind"] in {"Section", "Subsection", "Overview"}:
            continue
        for field in ("statement", "proof"):
            for _, label in REFERENCE.findall(item[field]):
                dep = owners.get(label, label)
                if dep not in items or dep == key:
                    continue
                # "and hence" and "also gives ... used in" point forward.
                if (key, dep) in {("th:bounds", "th:separation"),
                                   ("prop:selector", "lem:innerreturn"), (SIGNED, "prop:uniform")}:
                    continue
                if dep == "prop:uniform" and key in {"raw:first", "prop:bounded-window", "lem:row-test"}:
                    dep = SIGNED
                edges.add((dep, key))
    return [{"from": a, "to": b} for a, b in sorted(edges)]


def render_tikz(tikz, filename):
    # Reuse the vector rendering offline. Only changes to the TikZ picture
    # require pdflatex and PyMuPDF. Captions are always read from this copy.
    import tempfile
    path = HERE / filename
    stamp = "<!-- " + hashlib.sha256(tikz.encode()).hexdigest() + " -->"
    if not path.exists() or not path.read_text(encoding="utf-8").startswith(stamp):
        import pymupdf
        with tempfile.TemporaryDirectory() as folder:
            tex = (r"\documentclass[11pt]{article}\usepackage{lmodern,tikz}"
                   r"\pagestyle{empty}\begin{document}\noindent " + tikz + r"\end{document}")
            (Path(folder) / "diagram.tex").write_text(tex, encoding="utf-8")
            subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode",
                            "diagram.tex"], cwd=folder, check=True)
            with pymupdf.open(Path(folder) / "diagram.pdf") as pdf:
                page = pdf[0]
                box = pymupdf.Rect()
                for _, bounds, *_ in page.get_bboxlog():
                    box |= pymupdf.Rect(bounds)
                page.set_cropbox(box + (-3, -3, 3, 3))
                svg = page.get_svg_image()
            path.write_text(stamp + "\n" + svg, encoding="utf-8")


def inline_figure(match):
    if r"Residue $j$" in match[1]:
        render_tikz(match[1], "three-colors.svg")
        return "\n\nEXPLORERCOLORS\n\n"
    render_tikz(match[1], "pair-return.svg")
    return "\n\nEXPLORERPAIR\n\n"


def merge_figure(match):
    tikz, caption = match.groups()
    render_tikz(tikz, "merge.svg")
    return "\n\nEXPLORERFIGURE\n\n" + r"\textbf{Figure 1.} " + caption + "\n\n"


PAIR_FIGURE = re.compile(r"\\begin\{center\}\s*(\\begin\{tikzpicture\}.*?\\end\{tikzpicture\})"
                         r"\s*\\end\{center\}", re.S)
FIGURE = re.compile(r"\\begin\{figure\}.*?(\\begin\{tikzpicture\}.*?\\end\{tikzpicture\})"
                    r"\s*\\caption\{(.*?)\}\\label\{fig:merge\}\s*\\end\{figure\}", re.S)
EQUATION = re.compile(r"\\begin\{equation\}\s*" + LABEL + r"(.*?)\\end\{equation\}", re.S)
ALIGN = re.compile(r"\\begin\{align\}(.*?)\\end\{align\}", re.S)


def align_rows(match):
    def row(line):
        key = re.search(LABEL, line)[1]
        return (r"\begin{equation}\label{" + key + "}" + re.sub(LABEL, "", line).replace("&", "")
                + r"\end{equation}")
    return "\n\n".join(row(line) for line in match[1].split(r"\\") if line.strip())


def bibliography(source):
    entries = {}
    for index, match in enumerate(re.finditer(
        r"\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", source, re.S
    ), 1):
        text = match[2].strip()
        link = re.search(r"\\(?:url|href)\{([^}]+)\}", text)
        entries[match[1]] = {"number": index, "tex": text.split("\n\n")[0],
                             "url": link[1] if link else ""}
    return entries


def render(source, items, sections):
    # Compile in a single Pandoc process so all fragments share exactly the
    # manuscript's macro definitions; the unique headings delimit the output.
    expanded = ALIGN.sub(align_rows, source)
    equations = {m[1]: str(i) for i, m in enumerate(EQUATION.finditer(expanded), 1)}
    owners = {label: key for key, item in items.items() for part in PARTS
              for label in re.findall(LABEL, item[part])}
    if set(owners) != set(equations) | {"fig:merge"}:
        raise ValueError(f"Unknown or missing labeled equations: {set(owners) ^ set(equations)}")
    if len(equations) != expanded.count(r"\begin{equation}"):
        raise ValueError("Give each numbered equation a unique opening label")
    cites = bibliography(source)
    citation_targets = []
    edges = dependencies(items, owners)

    def reference(match):
        kind, label = match.groups()
        if label in items:
            number = items[label]["number"]
        elif label == "fig:merge":
            number = "1"
        elif label in sections:
            number = sections[label]["number"]
        else:
            number = equations[label]
        return r"\href{explorerref:" + label + "}{" + (f"({number})" if kind == "eqref" else number) + "}"

    def citation(label, locator, url):
        number = cites[label]["number"]
        caption = f"[{number}, {locator}]" if locator else f"[{number}]"
        index = len(citation_targets)
        citation_targets.append((label, url))
        return f"\\href{{explorercite:{index}}}{{{caption}}}"

    def equation(match):
        label, formula = match.groups()
        return r"\[" + formula + r"\]EXPLOREREQUATION" + equations[label] + "END"

    fragments = []
    for item in items.values():
        for part in ("statement", "proof", "context"):
            original = item[part]
            if not original:
                continue
            fragment = REFERENCE.sub(reference, original).replace(r"\qedhere", "")
            fragment = FIGURE.sub(merge_figure, ALIGN.sub(align_rows, fragment))
            fragment = PAIR_FIGURE.sub(inline_figure, fragment)
            fragment = re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}",
                              lambda m: ", ".join(citation(k.strip(), m[1], cites[k.strip()]["url"])
                                                  for k in m[2].split(",")), fragment)
            # Pandoc's TeX math reader accepts the modern math font command.
            fragment = re.sub(r"\{\\rm\s+([a-zA-Z]+)\}", r"{\\mathrm{\1}}", fragment)
            fragment = fragment.replace(r"[label=(\roman*)]", "[(i)]")
            fragments.append((item, part, EQUATION.sub(equation, fragment)))

    for entry in cites.values():
        # Only the bibliographic entry is needed for the citation tooltip.
        tex = entry["tex"].replace(r"\newblock", " ")
        fragments.append((entry, "text", tex))

    macros = re.findall(r"(?m)^\\newcommand(?!\{\\(?:resultmark|definitionmark)\})[^\n]+", source)
    for command, name in re.findall(r"\\DeclareMathOperator\{(\\\w+)\}\{([^}]+)\}", source):
        macros.append(r"\newcommand{" + command + r"}{\operatorname{" + name + "}}")
    document = "\n".join(macros) + "\n\n" + "\n\n".join(
        r"\section*{ExplorerFragment" + str(i) + "}\n\n" + frag
        for i, (_, _, frag) in enumerate(fragments)
    )
    result = subprocess.run(["pandoc", "-f", "latex", "-t", "html5", "--mathml", "--wrap=none"],
                            input=document, encoding="utf-8", capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    rendered = re.split(r'<h1[^>]*>ExplorerFragment\d+</h1>\s*', result.stdout)
    if len(rendered) != len(fragments) + 1 or rendered[0].strip():
        raise RuntimeError("Unexpected Pandoc fragment boundaries")
    for (record, key, _), value in zip(fragments, rendered[1:]):
        record[key] = value.strip()

    equation_ids = {value: key for key, value in equations.items()}

    def equation_number(match):
        math, number = match.groups()
        if not number:
            return math
        return (f'<span class="numbered-equation" data-equation-target="{equation_ids[number]}">{math}'
                f'<span class="equation-number">({number})</span></span>')

    def link(match):
        family, label, caption = match.groups()
        if family == "cite":
            label, url = citation_targets[int(label)]
            entry = cites[label]
            tip = html.escape(" ".join(html.unescape(re.sub("<[^>]+>", "", entry["text"])).split()), quote=True)
            if url:
                return f'<a class="citation" href="{html.escape(url, quote=True)}" title="{tip}">{caption}</a>'
            return f'<span class="citation" tabindex="0" title="{tip}">{caption}</span>'
        target = sections.get(label, {}).get("item", owners.get(label, label))
        eq_attr = f' data-equation="{label}"' if label in equations or label == "fig:merge" else ""
        return f'<a href="#{target}" data-ref="{target}"{eq_attr}>{caption}</a>'

    for item in items.values():
        for part in ("statement", "proof", "context"):
            fragment = re.sub(r'<a href="explorer(ref|cite):([^"]+)">(.*?)</a>', link,
                              item[part], flags=re.S)
            fragment = fragment.replace("<p>EXPLORERCOLORS</p>",
                '<img src="three-colors.svg" style="max-width:100%" '
                'alt="On residues 0 to 4 the colors are A B A B C. In the two columns of color A, '
                'residues 0 and 2, the first copy requests z and every later copy requests 1.">')
            fragment = fragment.replace("<p>EXPLORERPAIR</p>",
                '<img src="pair-return.svg" alt="The two runs from p and q meet at z after v. '
                'The return word w takes both to zw, so p and q are equal.">')
            fragment = fragment.replace("<p>EXPLORERFIGURE</p>", '<img src="merge.svg" style="max-width:100%" data-equation-target="fig:merge" alt="Repeated T schedules in rows and S schedules in columns">')
            item[part] = re.sub(r"(<math\b[^>]*>.*?</math>)(?:\s*EXPLOREREQUATION(\d+)END)?",
                                equation_number, fragment, flags=re.S)
    return edges


def link_lean(items):
    """Attach the checked links already maintained in the review proof guide."""
    root = HERE.parents[1] / "revision" / "lean"
    guide = (root / "README.md").read_text(encoding="utf-8").split("## Guide to the proof", 1)[1]
    targets = {item["kind"] + " " + item["number"]: item for item in items
               if item["kind"] in {"Theorem", "Lemma", "Corollary", "Proposition"}}
    rows = re.findall(r"^\| ((?:Theorem|Lemma|Corollary|Proposition) [\dA-Z.]+) \| (.*?) \| (.*) \|$", guide, re.M)
    for number, title, row in rows:
        item = targets.pop(number, None)
        if not item or title != item["title"]:
            raise ValueError(f"Update the Lean proof guide for {number}: {title}")
        links = []
        for name, source, line in re.findall(r"\[`([^`]+)`\]\((DFA/\w+\.lean)#L(\d+)\)", row):
            lines = (root / source).read_text(encoding="utf-8").splitlines()
            if not 1 <= int(line) <= len(lines) or name.split(".")[-1] not in lines[int(line)-1]:
                raise ValueError(f"Stale declaration for {number}: {name} in {source} at line {line}")
            links.append({"name": name, "source": source, "line": int(line)})
        if not links:
            raise ValueError(f"Missing Lean links for {number}")
        item["lean"] = links
    if targets:
        raise ValueError(f"Missing rows in the Lean proof guide: {sorted(targets)}")


def build():
    from graph_layout import build_graph
    from symbols import annotate, check_targets

    source = SOURCE.read_text(encoding="utf-8")
    by_id, sections = extract(source)
    edges = render(source, by_id, sections)
    items = list(by_id.values())
    link_lean(items)
    for item in items:
        for part in PARTS:
            if item[part]:
                item[part] = annotate(item[part], item["id"])
    check_targets(by_id)
    targets = set(by_id)
    for entry in items:
        for field in PARTS:
            links = re.findall(r'\bdata-ref="([^"]+)"', entry.get(field, ""))
            missing = set(links) - targets
            if missing:
                raise ValueError(f"Unknown references in {entry['id']}: {sorted(missing)}")
    return {"source": SOURCE.name, "sha256": hashlib.sha256(source.encode()).hexdigest(),
            "items": items, "edges": edges, "graph": build_graph(items, edges)}


def generate():
    data = build()
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    # Publish only a complete snapshot. A failed rebuild leaves the reader usable.
    temporary = OUTPUT.with_suffix(".js.tmp")
    temporary.write_text("window.PROOF_DATA=" + payload + ";\n", encoding="utf-8", newline="\n")
    temporary.replace(OUTPUT)
    print(f"{OUTPUT.name}: {len(data['items'])} entries, {len(data['edges'])} links, "
          f"{sum(i['kind'] == 'Definition' for i in data['items'])} definitions.", flush=True)


if __name__ == "__main__":
    import argparse
    import time
    import traceback

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--watch", action="store_true", help="rebuild on each saved review TeX change")
    if not parser.parse_args().watch:
        generate()
    else:
        print(f"Watching {SOURCE}. Refresh the page after each build. Ctrl+C to stop.", flush=True)
        previous = None
        try:
            while True:
                # Editors may replace the file instead of writing it in place.
                if SOURCE.is_file() and (stamp := SOURCE.stat().st_mtime_ns) != previous:
                    previous = stamp
                    try:
                        generate()
                    except Exception:
                        traceback.print_exc()
                time.sleep(1)
        except KeyboardInterrupt:
            pass
