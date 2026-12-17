"""Check that the source bundle matches the clean-build report. No Lean install needed.

The hash protects against stale results and accidental changes. Run rebuild.py
with the pinned dependencies to check the proofs independently.
"""
from hashlib import sha256
from pathlib import Path
import re


def verify(directory: Path) -> tuple[int, int, int]:
    base = directory
    report = (base / "verification.txt").read_text()
    paths = [base / "DFA.lean", *sorted((base / "DFA").rglob("*.lean"))]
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
    replay = (base / "Replay.lean").read_text().split("def roots :", 1)[1].split("def permitted", 1)[0]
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
    if re.search(r"^Cited axiom |error:|PANIC|sorryAx", report, re.M):
        raise ValueError("Unexpected axiom or diagnostic in the report.")
    foundations = {"Classical.choice", "propext", "Quot.sound"}
    expected_deps = {"All project declarations": set()}
    expected_deps.update({"Theorem " + name: set() for name in chosen})
    fields = re.findall(r"^  DFA\.Cubic\.Inputs\.(\w+) : (DFA(?:\.\w+)+)$", report, re.M)
    if fields != [("tables", "DFA.Verification.Tables"),
                  ("products", "DFA.Linear.TwoClasses"),
                  ("length", "DFA.Descent.PrimitiveLength")]:
        raise ValueError("The statement of the three group inputs has changed.")
    required = {"DFA.Cubic." + key for key in (
        "transitive_groups", "alternating", "identity_lengths", "balanced_identities",
        "separation_bound", "superpolylog", "rank_fraction")}
    required.update({"DFA.pair_shortest_transfer", "DFA.DiameterProof.Cubic.alternating_quotients"})
    if not required <= set(chosen):
        raise ValueError("A principal result is absent from the audit.")
    for name in ("identity_lengths", "balanced_identities", "separation_bound", "rank_fraction"):
        if not re.search(rf"^DFA\.Cubic\.{name}(?:\.\{{[^}}]*\}})? \(h : DFA\.Cubic\.Inputs\)", report, re.M):
            raise ValueError(f"Missing explicit hypothesis on {name}.")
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
    modules, theorems, declarations = verify(Path(__file__).resolve().parent)
    print(f"Report matches {modules} modules, {theorems} theorem declarations, {declarations} replayed declarations.")
