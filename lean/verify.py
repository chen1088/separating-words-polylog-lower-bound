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
    deps = re.findall(r"^Combined axiom dependencies: #\[(.*?)\]$", report, re.M)
    if len(deps) != 1 or not set(deps[0].split(", ")) <= {"Classical.choice", "propext", "Quot.sound"}:
        raise ValueError("Missing or unexpected axiom dependencies.")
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
