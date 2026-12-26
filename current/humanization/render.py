"""Render one offline, linked HTML and MathML snapshot with Pandoc."""

import html
import re
import shutil
import subprocess
import unicodedata
from xml.etree import ElementTree as ET

from manuscript import LABEL, PARTS, TERM

MATH = re.compile(r"\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", re.S)
MATHML = re.compile(r"<math\b.*?</math>", re.S)
JUMP = re.compile(r"\\(term|jump)\{([^{}]+)\}(?=\s*\{)")
EQUATION = re.compile(r"\\begin\{equation\}\s*" + LABEL + r"(.*?)\\end\{equation\}", re.S)
REF = re.compile(r"\\(ref\*?|eqref|pageref|focusresult|dref)\{([^}]+)\}")
CITE = re.compile(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}")
ANCHOR = re.compile(r'<a href="reader(\w+):([^"]+)">(.*?)</a>', re.S)


def pandoc():
    if path := shutil.which("pandoc"):
        return path
    try:
        import pypandoc
        return pypandoc.get_pandoc_path()
    except (ImportError, OSError):
        raise RuntimeError("Install Pandoc or pypandoc-binary to generate the reader.") from None


def bibliography(source):
    entries = {}
    for n, m in enumerate(re.finditer(
            r"\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", source, re.S), 1):
        urls = re.findall(r"\\(?:url|href)\{(https?://[^}]+)\}", m[2])
        # Follow the edition used by the paper's locators. For journal
        # articles with a linked PDF, open it at the supplied page.
        preprints = ("https://arxiv.org/", "https://hexagonmath.org/")
        link = next((u for u in urls if u.startswith(preprints)), None)
        if not link:
            link = next((u for u in urls if u.partition("#")[0].lower().endswith(".pdf")),
                        urls[0] if urls else "")
        entries[m[1]] = dict(number=n, text=m[2].strip().replace(r"\newblock", " "),
                             url=link)
    return entries


def symbol_list(match):
    """Read three braced arguments per sym, retaining nested math groups."""
    def read_row(m):
        fields, start, depth = [], 0, 0
        for i, c in enumerate(m[1]):
            if i and m[1][i-1] == "\\":
                continue
            if c == "{":
                if depth == 0:
                    start = i + 1
                depth += 1
            elif c == "}":
                depth -= 1
                if depth == 0:
                    fields.append(m[1][start:i])
        if len(fields) != 3 or depth:
            raise ValueError("Bad notation row " + m[0])
        key, formula, meaning = fields
        return r"\item \term{" + key + "}{$" + formula + r"$}\enspace " + meaning
    body = re.sub(r"\\sym(.*)", read_row, match[1])
    return "\n\n" + r"\textbf{Notation}" + "\n" + r"\begin{itemize}" + body + r"\end{itemize}" + "\n\n"


TABLE_HEADER = re.compile(
    r"\\begin\{center\}\s*\\refstepcounter\{table\}\s*" + LABEL
    + r"\s*([^\n]+?)\\\\(?:\[[^]]*\])?\s*"
    r"(?:\\small\s*)?(?:\\renewcommand\{\\arraystretch\}\{[0-9.]+\}\s*)?"
    r"\\begin\{tabular\*\}\{\\linewidth\}\{@\{\\extracolsep\{\\fill\}\}([lcr]+)@\{\}\}")


def table_header(match):
    """Use the compiled table number and keep the source caption and column alignments."""
    key, title, columns = match.groups()
    title = title.replace(r"\thetable", r"\ref*{" + key + "}")
    return ("\n\n" + r"\label{" + key + "}" + title +
            "\n\n" + r"\begin{tabular}{" + columns + "}")


def layout(text):
    """Replace print-specific formatting while retaining tables, the tree and steps."""
    text = re.sub(r"\\(?:Needspace|prooflink)\{[^}]*\}|\\pdfbookmark.*|\\addtocontents.*", "", text)
    text = re.sub(r"\\(?:appendix|phantomsection|clearpage|qedhere|noindent|medskip|smallskip)\b", "", text)
    text = re.sub(r"\\begin\{symbols\}(.*?)\\end\{symbols\}", symbol_list, text, flags=re.S)
    text = TABLE_HEADER.sub(table_header, text)
    text = text.replace(r"\end{tabular*}", r"\end{tabular}").replace(r"\end{center}", "")
    text = text.replace(r"\\[3pt]", r"\\")
    text = re.sub(r"\\par\\vbox\{\\small\\offinterlineskip(.*?)\}\s*\\par",
                  lambda m: "\n\n" + m[1] + "\n\n", text, flags=re.S)
    text = re.sub(r"\\proofbranch\{([IOTL]*)\}\{([^}]+)\}\{([^}]+)\}",
                  lambda m: "\n\n" + r"\href{readerbranch:" + m[2] + "}" +
                  "{" + str(len(m[1])) + " " + m[3] + "}\n\n", text)
    text = text.replace(r"\begin{enumerate}[label=\textup{(\roman*)}]", r"\begin{enumerate}[(i)]")
    text = re.sub(r"\\begin\{enumerate\}(?!\[)", lambda _: r"\begin{enumerate}[(a)]", text)
    text = text.replace(r"\psetup", "")
    steps = iter(range(1, text.count(r"\pstep") + 1))
    text = re.sub(r"\\pstep\b", lambda _: "\n\nREADERSTEP" + str(next(steps)) + "END ", text)
    text = TERM.sub("", text)
    text = EQUATION.sub(lambda m: r"\[" + m[2] + r"\]READEREQ" + m[1] + "END", text)
    text = re.sub(LABEL, lambda m: "READERTARGET" + m[1] + "END ", text)
    text = re.sub(r"\\hyperref\[([^\]]+)\]", r"\\jump{\1}", text)
    text = re.sub(r"\{\\rm\s+([A-Za-z]+)\}", r"{\\mathrm{\1}}", text)
    return text.strip()


def render(source, items, labels, owners):
    refs = bibliography(source)
    markers = {}

    def reference(m):
        op, key = m.groups()
        number, page = labels[key]
        if op == "ref*":
            return number
        prefix = ""
        if op == "dref":
            return r"\term{" + key + "}{Definition~" + number + "}"
        if op == "focusresult":
            prefix = items[key]["kind"] + "~"
        if op == "eqref":
            number = f"({number})"
        if op == "pageref":
            number = str(page)
        return r"\jump{" + key + "}{" + prefix + number + "}"

    def citation(m):
        def cite(k):
            locator = ", " + m[1] if m[1] else ""
            return r"\href{readercite:" + k + "}{[" + str(refs[k]["number"]) + locator + "]}"
        return ", ".join(cite(k.strip()) for k in m[2].split(","))

    def formula(m):
        # Pandoc drops href inside math. A temporary underscript survives
        # conversion as a distinct subtree even under a subscript or a power.
        def mark(link):
            index = markers.setdefault(link.groups(), len(markers))
            return r"\underset{\text{Link" + str(index) + "}}"
        def math_text(t):
            # Lift a link out of \text before marking it. Inline math nested
            # in that text remains math, e.g. "for every ... sequence $u$".
            value = t[1]
            if not JUMP.search(value):
                return t[0]
            parts = re.split(r"(\$[^$]+\$|\\(?:term|jump)\{[^{}]*\}\{[^{}]*\})", value)
            def split(piece):
                if piece.startswith("$"):
                    return piece[1:-1]
                if link := JUMP.match(piece):
                    return link[0] + r"{\text{" + piece[link.end()+1:-1] + "}}"
                return r"\text{" + piece + "}"
            return "".join(split(p) for p in parts if p)

        raw = re.sub(r"\\text\{((?:[^{}]|\{[^{}]*\})*)\}", math_text, m[0])
        return JUMP.sub(mark, raw.replace(r"\tbinom", r"\binom"))

    fragments = []
    for item in items.values():
        for part in PARTS:
            value = layout(item[part])
            if not value:
                item[part] = ""
                continue
            value = CITE.sub(citation, REF.sub(reference, value))
            value = MATH.sub(formula, value)
            value = JUMP.sub(lambda m: r"\href{reader" + m[1] + ":" + m[2] + "}", value)
            fragments.append((item, part, value))
    fragments.extend((item, "text", item["text"]) for item in refs.values())
    macros = re.findall(r"(?m)^\\newcommand\{\\\w+\}\{[^%\n]+\}$", source)
    doc = "\n".join(macros) + "\n\n" + "\n\n".join(
        r"\section*{ReaderFragment" + str(i) + "}\n\n" + text
        for i, (_, _, text) in enumerate(fragments))
    process = subprocess.run([pandoc(), "-f", "latex", "-t", "html5", "--mathml", "--wrap=none"],
                             input=doc, capture_output=True, encoding="utf-8")
    if process.returncode or process.stderr.strip():
        raise RuntimeError(f"Pandoc failed ({process.returncode}): {process.stderr}")
    rendered = re.split(r"<h1[^>]*>ReaderFragment\d+</h1>\s*", process.stdout)
    if len(rendered) != len(fragments) + 1 or rendered[0].strip():
        raise ValueError("Unexpected Pandoc fragment boundaries")
    for (record, key, _), value in zip(fragments, rendered[1:]):
        record[key] = value.strip()

    def attributes(op, key):
        target = owners[key]
        attrs = {"data-ref": target}
        if key.startswith("ps:"):
            attrs["data-proof"] = ""
        elif key != target:
            attrs["data-equation"] = key
        elif op == "term":
            attrs["data-symbol"] = ""
        return attrs

    tokens = list(markers)

    def mathml(m):
        code = m[0].replace(' xmlns="http://www.w3.org/1998/Math/MathML"', "")
        if "Link" not in code:
            return code
        node = ET.fromstring(code)
        for pair in node.iter("munder"):
            if len(pair) != 2 or pair[1].tag != "mtext":
                continue
            link = re.fullmatch(r"Link(\d+)", unicodedata.normalize("NFKC", pair[1].text or ""))
            if not link:
                continue
            op, key = tokens[int(link[1])]
            item = items[owners[key]]
            pair.tag = "mrow"
            pair.remove(pair[1])
            pair.attrib.update(attributes(op, key))
            pair.attrib.update({"role": "button", "tabindex": "0",
                                "title": f"{item['kind']} {item['number']} · {item['title']}"})
        ann = node.find(".//annotation")
        if ann is not None:
            ann.text = re.sub(r"\\underset\s*\{\\text\{Link\d+\}\}", "", ann.text or "")
        return ET.tostring(node, encoding="unicode", short_empty_elements=False)

    def hyperlink(m):
        op, key, caption = m.groups()
        if op == "cite":
            ref = refs[key]
            plain = re.sub(r"<annotation.*?</annotation>|<[^>]*>", "", ref["text"], flags=re.S)
            tip = html.escape(" ".join(html.unescape(plain).split()), quote=True)
            if not ref["url"]:
                return f'<span class="citation" tabindex="0" title="{tip}">{caption}</span>'
            url = html.escape(ref["url"], quote=True)
            return f'<a class="citation" href="{url}" target="_blank" rel="noreferrer" title="{tip}">{caption}</a>'
        if op == "branch":
            depth, summary = caption.split(" ", 1)
            entry = items[key]
            page = entry["page"] if entry["kind"] == "External" else entry["proofPage"]
            return (f'<span class="branch" style="--depth:{int(depth)}"><a href="#{key}" data-ref="{key}">'
                    f'{entry["kind"]} {entry["number"]}</a> {summary} '
                    f'<a href="review.pdf#page={page}" target="_blank" rel="noopener">p. {page}</a></span>')
        attrs = " ".join(f'{k}="{html.escape(v, quote=True)}"' for k, v in attributes(op, key).items())
        return f'<a href="#{owners[key]}" {attrs}>{caption}</a>'

    def equation(m):
        return (f'<span class="numbered-equation" data-equation-target="{m[2]}">{m[1]}'
                f'<span class="equation-number">({labels[m[2]][0]})</span></span>')

    for item in items.values():
        for part in PARTS:
            value = MATHML.sub(mathml, item[part])
            value = ANCHOR.sub(hyperlink, value)
            value = re.sub(r"(<math\b(?:(?!</math>).)*</math>)\s*READEREQ([\w:-]+?)END",
                           equation, value, flags=re.S)
            value = re.sub(r"READERTARGET([\w:-]+?)END\s?",
                           r'<span data-equation-target="\1"></span>', value)
            item[part] = re.sub(r"READERSTEP(\d+)END", r'<span class="step" data-step="\1">S\1</span>', value)
