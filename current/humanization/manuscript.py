"""Read the labelled review copy, the LaTeX counters and the checked Lean index."""

from bisect import bisect_left
from collections import defaultdict
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "review.tex"
LEAN = HERE.parent / "lean"
RESULTS = {"Theorem", "Lemma", "Corollary", "Proposition", "External"}
GLOSSARY = {"Definition", "Notation"}
PARTS = ("statement", "proof", "context")
LABEL = r"\\label\{([^{}]+)\}"
TERM = re.compile(r"\\localterm\{([^{}]+)\}\{([^{}]+)\}")
BLOCK = re.compile(
    r"\\begin\{(definition|theorem|lemma|proposition|corollary|externalresult|proof)\}"
    r"(.*?)\\end\{\1\}", re.S)
HEADING = re.compile(
    r"^\\((?:sub){0,2}section)\{(.*?)\}(?:\\label\{([^{}]+)\})?\s*$", re.M)
CITATION = re.compile(r"\\(?:ref\*?|eqref|hyperref|autoref|cref)[{\[]([^}\]]+)[}\]]")


def heading_text(title):
    title = re.sub(r"\\texorpdfstring\{[^}]+\}\{([^}]+)\}", r"\1", title)
    return " ".join(title.replace(r"\'a", "á").replace("--", "–").split())


def title_and_source(title):
    # Retain citations in the statement even when they occur in the heading.
    title = re.sub(r"\\def(cite|compare)\{([^}]+)\}\{([^}]*)\}",
                   lambda m: ("Cf. " if m[1] == "compare" else "") + r"\cite"
                   + (f"[{m[3]}]" if m[3] else "") + "{" + m[2] + "}", title)
    parts = re.split(r"[\s~]*(?=\{?\\cite\b|Cf\. \\cite\b)", title, maxsplit=1)
    return heading_text(parts[0]), parts[1].strip() if len(parts) > 1 else ""


def tex_labels():
    aux = (HERE / "build/review.aux").read_text(encoding="utf-8")
    labels = {key: (num, int(page)) for key, num, page in re.findall(
        r"\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", aux)}
    sizes = {key: int(n) for key, n in re.findall(r"\\saveproofsize\{ps:([^}]+)\}\{(\d+)\}", aux)}
    toc = (HERE / "build/review.toc").read_text(encoding="utf-8")
    outline = [(level, number, int(page)) for level, number, page in re.findall(
        r"\\contentsline \{((?:sub)*section)\}\{\\numberline \{([^}]+)\}.*?\}\{(\d+)\}", toc)]
    return labels, sizes, outline


def extract(source):
    """Bind each proof by its proofid, including proofs in a different section."""
    labels, sizes, outline = tex_labels()
    text = re.sub(r"(?m)(?<!\\)%[^\n]*", "", source)
    text = text[:text.index(r"\begin{thebibliography}")]
    text = re.sub(r"\\begingroup\s*\\makeatletter.*?\\tableofcontents\s*\\endgroup",
                  lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    breaks = [i for i, c in enumerate(text) if c == "\n"]
    items, owners, contents = {}, {}, defaultdict(list)
    section, section_num, sub = "", "", None
    sections = {}
    blocks = list(BLOCK.finditer(text))
    heads = list(HEADING.finditer(text))
    if len(heads) != len(outline):
        raise ValueError("Review headings disagree with the LaTeX table of contents")

    def add(key, kind, number, title, pos, body, page=None):
        if key in items:
            raise ValueError(f"Repeated reader key {key}")
        item = dict(id=key, kind=kind, number=number, title=title, section=section,
                    sectionNumber=section_num, line=bisect_left(breaks, pos) + 1,
                    page=page or labels[key][1], statement=body.strip(), context="", proof="")
        if sub:
            item["subsection"] = sub
        items[key] = item
        owners[key] = key
        return item

    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, re.S)
    add("text:abstract", "Overview", "", "Abstract", abstract.start(), abstract[1], 1)
    for n, (head, (level, number, page)) in enumerate(zip(heads, outline)):
        title = heading_text(head[2])
        key = head[3] or "text:" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
        if level != head[1] or (head[3] and labels[key] != (number, page)):
            raise ValueError(f"Heading mismatch at {title}")
        if level == "section":
            section, section_num, sub = title, number, None
        else:
            sub = dict(number=number, title=title)
            contents[sections[number.rsplit(".", 1)[0]]].append(key)
        sections[number] = key
        chapter = add(key, "Section" if not sub else "Subsection", number, title, head.start(), "", page)
        end = heads[n+1].start() if n+1 < len(heads) else len(text)
        cursor = head.end()
        last = chapter
        for block in (b for b in blocks if cursor <= b.start() < end):
            gap = text[cursor:block.start()].strip()
            if last is chapter:
                chapter["statement"], gap = gap, ""
            cursor = block.end()
            if block[1] == "proof":
                proof = re.fullmatch(r"\s*(?:\[.*?\])?\s*\\proofid\{ps:([^}]+)\}(.*)", block[2], re.S)
                if not proof or proof[1] not in items:
                    raise ValueError("Unattached proof near " + block[2][:80])
                label = proof[1]
                last = items[label]
                if last["proof"] or sizes[label] != proof[2].count(r"\pstep"):
                    raise ValueError(f"Check proof and step count for {label}")
                last.update(proof=proof[2].strip(), proofLine=bisect_left(breaks, block.start()) + 1,
                            proofPage=labels["ps:" + label][1], steps=sizes[label])
                owners["ps:" + label] = label
                if last["statementSection"] != key:
                    last["proofSection"] = key
                    contents[key].append(label)
            else:
                block_head = re.match(r"\s*\[(.*?)\]\s*" + LABEL, block[2], re.S)
                if not block_head:
                    raise ValueError("Expected title and label near " + block[2][:80])
                label = block_head[2]
                title, cite = title_and_source(block_head[1])
                body = block[2][block_head.end():].strip()
                if cite:
                    body = cite + "\n\n" + body
                kind = "External" if block[1] == "externalresult" else block[1].title()
                last = add(label, kind, labels[label][0], title, block.start(), body)
                last["statementSection"] = key
                contents[key].append(label)
            if gap:
                last["context"] = (last["context"] + "\n\n" + gap).strip()
        tail = text[cursor:end].strip()
        if last is chapter:
            chapter["statement"] = tail
        elif tail:
            last["context"] = (last["context"] + "\n\n" + tail).strip()

        # Local anchors can name several quantities in a single sentence or
        # list. Give each a stable key, quoting the complete defining passage.
        for term in TERM.finditer(text, head.end(), end):
            block = next((b for b in blocks if b.start() < term.start() < b.end()), None)
            if block:
                start = max(text.rfind(tag, block.start(), term.start())
                            for tag in (r"\psetup", r"\pstep"))
                stop = re.search(r"\\(?:pstep|end\{proof\})", text[term.end():block.end()])
                if start < 0 or not stop:
                    raise ValueError(f"Missing proof step for {term[1]}")
                paragraph = re.sub(r"^\\p(?:step|setup)\s*", "", text[start:term.end()+stop.start()])
            else:
                start = max([head.end()] + [b.end() for b in blocks if b.end() <= term.start()])
                stop = min([end] + [b.start() for b in blocks if b.start() >= term.end()])
                prefix = text[start:term.start()]
                suffix = text[term.end():stop]
                # Only split at whole paragraphs, outside lists and displays.
                left = list(re.finditer(r"\n\s*\n", prefix))
                right = re.search(r"\n\s*\n", suffix)
                a = start + left[-1].end() if left else start
                b = term.end()+right.start() if right else stop
                paragraph = text[a:b]
                if paragraph.count(r"\begin{") != paragraph.count(r"\end{"):
                    paragraph = text[start:stop]
            item = add(term[1], "Notation", "N" + labels[term[1]][0], term[2],
                       term.start(), paragraph)
            item["statementSection"] = key
            contents[key].append(term[1])

    for key, item in items.items():
        if item["kind"] == "Notation":
            continue
        if item["kind"] in RESULTS:
            terms = [m[1] for m in TERM.finditer(item["proof"])]
            if terms:
                item["introduced"] = terms
        for part in PARTS:
            for label in re.findall(LABEL, item[part]):
                if label in owners and owners[label] != key:
                    raise ValueError(f"Duplicate target {label}")
                owners[label] = key
    if missing := labels.keys() - owners.keys():
        raise ValueError(f"Unattached manuscript labels {sorted(missing)}")
    if set(sizes) != {key for key, item in items.items() if item["proof"]}:
        raise ValueError("The proof list disagrees with the compiled manuscript")
    for key, children in contents.items():
        items[key]["children"] = sorted(set(children), key=lambda k: (
            items[k]["proofLine"] if items[k].get("proofSection") == key else items[k]["line"], k))
    return dict(sorted(items.items(), key=lambda pair: pair[1]["line"])), labels, owners


def link_lean(items):
    """Read declaration locations and setup citations from the audited table."""
    guide = (LEAN / "README.md").read_text(encoding="utf-8")
    rows = [line[2:-2].split(" | ") for line in guide.splitlines()
            if line.startswith("| [") and "<br>`" in line]
    by_number = {}
    results = {k for k, x in items.items() if x["kind"] in RESULTS}
    sources = {}
    for paper, declarations, tail in rows:
        key = paper.split("`")[1]
        number = paper.split("]")[0][1:]
        if key not in results or number in by_number:
            raise ValueError(f"Stale index row {key}")
        by_number[number] = key
        item = items[key]
        links = []
        for name, path, line in re.findall(r"\[`([^`]+)`\]\((SWP/[\w/]+\.lean)#L(\d+)\)", declarations):
            if path not in sources:
                sources[path] = (LEAN / path).read_text(encoding="utf-8").splitlines()
            lines = sources[path]
            if not 1 <= int(line) <= len(lines) or name.rsplit(".", 1)[-1] not in lines[int(line)-1]:
                raise ValueError(f"Stale declaration for {number}: {name} at {path}:{line}")
            links.append(dict(name=name, source=path, line=int(line)))
        if not links or len(links) != declarations.count("](SWP/"):
            raise ValueError(f"Missing Lean links for {key}")
        item["lean"] = links
        if item["kind"] == "External":
            item["scope"] = tail
        elif not item["proof"]:
            raise ValueError(f"No proof for {key}")
    if results != set(by_number.values()):
        raise ValueError(f"Missing Lean rows for {results - set(by_number.values())}")

    # Recompute direct proof references. The dagger in the index records a
    # dependency introduced in a statement or in the setup outside a proof.
    anchors = {**{k: k for k in results}, **{
        label: k for k in results for part in ("statement", "proof")
        for label in re.findall(LABEL, items[k][part])}}
    edges = []
    for paper, _, deps in rows:
        key = paper.split("`")[1]
        item = items[key]
        if not item["proof"]:
            continue
        indexed = {by_number[n]: bool(mark) for n, mark in re.findall(
            r"\[((?:\d+|A)\.\d+)\]\([^)]+\.tex#L\d+\)(†?)", deps)}
        def citations(part):
            return {anchors[x] for x in CITATION.findall(item[part])
                    if x in anchors and anchors[x] != key}
        direct = citations("proof")
        if mismatch := direct ^ {k for k, context in indexed.items() if not context}:
            raise ValueError(f"Check citations in {key} against current/lean/README.md: {mismatch}")
        if missing := citations("statement") - indexed.keys():
            raise ValueError(f"Missing statement dependencies for {key}: {missing}")
        for other, context in indexed.items():
            edges.append({"from": other, "to": key, "kind": "setup" if context else "proof"})
    return edges
