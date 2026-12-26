"""Check that the source bundle matches the clean-build report. No Lean install needed.

The hash protects against stale results and accidental changes. Run rebuild.py
with the pinned dependencies to check the proofs independently.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re


def verify(directory: Path) -> tuple[int, int, int]:
    base = directory
    report = (base / "verification.txt").read_text(encoding="utf-8")
    # The archived report hashes filenames in case-sensitive POSIX order.
    modules_on_disk = sorted((base / "DFA").rglob("*.lean"), key=Path.as_posix)
    paths = [base / "DFA.lean", *modules_on_disk]
    digest = sha256()
    modules = set()
    for p in paths:
        name = p.relative_to(base)
        modules.add(".".join(name.with_suffix("").parts))
        digest.update(name.as_posix().encode() + b"\0" + p.read_bytes() + b"\0")
    for aux in ("Audit.lean", "Replay.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "rebuild.py"):
        digest.update(aux.encode() + b"\0" + (base / aux).read_bytes() + b"\0")
    saved = re.findall(r"^Proof sources and verification files, SHA-256 (\w+)$", report, re.M)
    if saved != [digest.hexdigest()]:
        raise ValueError("The proof sources or verification files differ from the report.")
    # Concurrent workers can print the next module before a trailing newline.
    lines = re.sub(r"(?<=\w)(?=Building DFA)", "\n", report)
    built = re.findall(r"^Building (DFA(?:\.\w+)*)$", lines, re.M)
    if set(built) != modules or len(built) != len(modules):
        raise ValueError("The set of Lean modules differs from the report.")
    replay = (base / "Replay.lean").read_text(encoding="utf-8").split("def roots :", 1)[1].split("def permitted", 1)[0]
    chosen = re.findall(r"\x60(DFA(?:\.\w+)+)", replay)
    checked = re.findall(r"^Selected (DFA(?:\.\w+)+)$", report, re.M)
    if not chosen or chosen != checked or len(chosen) != len(set(chosen)):
        raise ValueError("The selected theorem list differs from the report.")
    entries = re.findall(r"^Project module (DFA(?:\.\w+)*): (\d+) theorem declarations$", report, re.M)
    if len(entries) != len(modules) or {key for key, _ in entries} != modules:
        raise ValueError("The kernel replay did not cover every project module.")
    total = sum(int(count) for _, count in entries)
    if total < len(chosen):
        raise ValueError("Too few theorem declarations in the kernel replay.")
    # Read the same list of public statements that Replay checks one at a time.
    replay_src = (base / "Replay.lean").read_text(encoding="utf-8")
    main = "DFA.Cited.finiteSimpleGroups"
    table = "DFA.Cited.subgroupIndices"
    statements = {
        main: ("DFA.Cited", "DFA.Verification.Coverage"),
        table: ("DFA.IndexCited", "DFA.Verification.IndexCoverage"),
    }
    cited = re.findall(r"^Cited axiom (\S+) in (\S+) has type (\S+)$", report, re.M)
    if len(cited) != 2 or {n: (owner, prop) for n, owner, prop in cited} != statements:
        raise ValueError("Wrong external axiom declarations or types.")
    foundations = {"Classical.choice", "propext", "Quot.sound"}
    expected_deps = {"Core": set(), "Paper": {main}, "Comparison": {table},
                     "Combined": {main, table}}
    for group, external in (("mainResults", main), ("tableResults", table)):
        block = replay_src.split(f"def {group} : List Name :=", 1)[1].split("]", 1)[0]
        public = re.findall(r"\x60(DFA(?:\.\w+)+)", block)
        if not public or not set(public) <= set(chosen):
            raise ValueError(f"Missing public results for {group}.")
        for name in public:
            label = "Theorem " + name
            if label in expected_deps:
                raise ValueError(f"Duplicate result {name}.")
            expected_deps[label] = {external}
    deps = re.findall(r"^(.+?) axiom dependencies: #\[(.*?)\]$", report, re.M)
    if len(deps) != len(expected_deps) or {name for name, _ in deps} != set(expected_deps):
        raise ValueError("Incomplete axiom checks.")
    for label, names in deps:
        actual = set(names.split(", ")) if names else set()
        if actual - foundations != expected_deps[label]:
            raise ValueError(f"Unexpected axiom dependencies for {label}.")
        if label.startswith("Theorem "):
            name = label.removeprefix("Theorem ")
            printed = re.findall(rf"^'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]",
                                 report, re.M)
            if len(printed) != 1 or set(re.split(r",\s*", printed[0].strip())) != actual:
                raise ValueError(f"The Lean audit differs from the replay for {name}.")
    expected = (r"Replaying (\d+) declarations beyond Init\.Prelude\n"
                rf"Kernel replay accepted all {total} theorem declarations in {len(modules)} project modules\.\n"
                r"Clean build and kernel replay passed\.\s*\Z")
    last = re.search(expected, report)
    if not last:
        raise ValueError("Missing successful kernel replay.")
    return len(paths), total, int(last[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--review", action="store_true", help="check the annotated Revision 1 project")
    base = Path(__file__).resolve().parent
    if parser.parse_args().review:
        base = base.parent / "humanization" / "lean"
    modules, theorems, declarations = verify(base)
    print(f"Report matches {modules} modules, {theorems} theorem declarations, {declarations} replayed declarations.")
