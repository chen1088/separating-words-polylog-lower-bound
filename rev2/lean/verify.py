"""Check that the source bundle matches the clean-build report. No Lean install needed.

The hash protects against stale results and accidental changes. Run rebuild.py
with the pinned dependencies to check the proofs independently.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys


def verify(directory: Path, transcript: Path | None = None) -> tuple[int, int, int]:
    base = directory
    report = (transcript or base / "verification.txt").read_text()
    if not report.startswith("Lean (version 4.19.0,"):
        raise ValueError("Expected a Lean 4.19.0 report.")
    paths = [base / "DFA.lean", *sorted((base / "DFA").rglob("*.lean"))]
    digest = sha256()
    modules = set()
    for p in paths:
        name = p.relative_to(base)
        modules.add(".".join(name.with_suffix("").parts))
        digest.update(name.as_posix().encode() + b"\0" + p.read_bytes() + b"\0")
    for aux in ("Audit.lean", "Replay.lean", "lean-toolchain", "lakefile.toml",
                "lake-manifest.json", "rebuild.py", "verify.py"):
        digest.update(aux.encode() + b"\0" + (base / aux).read_bytes() + b"\0")
    saved = re.findall(r"^Proof sources and verification files, SHA-256 (\w+)$", report, re.M)
    if saved != [digest.hexdigest()]:
        raise ValueError("The proof sources or verification files differ from the report.")
    built = re.findall(r"^Building (DFA(?:\.\w+)*)$", report, re.M)
    if set(built) != modules or len(built) != len(modules):
        raise ValueError("The set of Lean modules differs from the report.")
    replay = (base / "Replay.lean").read_text().split("def roots :", 1)[1].split("def permitted", 1)[0]
    chosen = re.findall(r"\x60(DFA(?:\.\w+)+)", replay)
    checked = re.findall(r"^Selected (DFA(?:\.\w+)+)$", report, re.M)
    if not chosen or chosen != checked or len(chosen) != len(set(chosen)):
        raise ValueError("The selected theorem list differs from the report.")
    audit = (base / "Audit.lean").read_text()
    for command in ("#check", "#print axioms"):
        if re.findall(rf"^{command} (DFA(?:\.\w+)+)$", audit, re.M) != chosen:
            raise ValueError(f"Audit {command} list differs from Replay.lean.")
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
        raise ValueError("The earlier cube-root interface has changed.")
    required = {"DFA.Cubic." + key for key in (
        "transitive_groups", "alternating", "identity_lengths", "balanced_identities",
        "separation_bound", "superpolylog", "rank_fraction")}
    revision = "DFA.Revision."
    conclusions = {
        "permutation_bound", "transformation_bound", "identity_lengths",
        "balanced_identities", "integer_separation", "separation_bound", "family_bound",
        "superpolylog", "extrema", "rank_fraction", "rank_uniform", "tips",
        "alternating_diameter", "transitive_diameter",
    }
    required.update(revision + "Paper." + key for key in conclusions)
    required.update(revision + key for key in (
        "Composition.primitive_series", "Rank.comparison", "Rank.endpoint", "Rank.upto_rank",
        "length_comparison", "permutation_minimum", "transformation_minimum", "balanced_permutation"))
    required.update({"DFA.pair_shortest_transfer", "DFA.DiameterProof.Cubic.alternating_quotients"})
    if not required <= set(chosen):
        raise ValueError("A principal result is absent from the audit.")
    for name in ("identity_lengths", "balanced_identities", "separation_bound", "rank_fraction"):
        if not re.search(rf"^DFA\.Cubic\.{name}(?:\.\{{[^}}]*\}})? \(h : DFA\.Cubic\.Inputs\)", report, re.M):
            raise ValueError(f"Missing explicit hypothesis on {name}.")
    for name in conclusions:
        data = "Coverage" if name.endswith("_diameter") else "Tables"
        if not re.search(rf"^DFA\.Revision\.Paper\.{name}(?:\.\{{[^}}]*\}})?\s+"
                         rf"\(h : DFA\.Verification\.{data}\)", report, re.M):
            raise ValueError(f"Missing explicit {data} hypothesis for {name}.")
    boundaries = re.findall(r"^Dependency check passed for (.+)\n  Required (.+)\n  Excluded (.+)$",
                            report, re.M)
    if [b[0] for b in boundaries] != [
        "the state lower bound", "all revision 2 conclusions", "diameter",
        "finite rank comparison", "finite identity comparison",
    ]:
        raise ValueError("Incomplete proof dependency checks.")
    for label, needed, unused in boundaries:
        banned = {"DFA.Cubic.Inputs", "DFA.Linear.TwoClasses",
                  "DFA.Descent.PrimitiveLength", "DFA.Linear.universal_gate"}
        if label == "diameter" or label.startswith("finite "):
            banned.update({"DFA.Verification.Tables", "DFA.Verification.OrderCoverage"})
        if label.startswith("finite "):
            banned.update({"DFA.Verification.Coverage", "DFA.Reference.Kohl", "DFA.Descent.CoarseLength"})
        if set(re.findall(r"DFA(?:\.\w+)+", unused)) != banned:
            raise ValueError(f"Incorrect dependency exclusions for {label}.")
        if label == "the state lower bound" and not {
            "DFA.Verification.Tables", "DFA.Revision.Composition.primitive_series",
            "DFA.Averaging.gate_charge", "DFA.Revision.ClassicalData.registry",
            "DFA.Revision.Paper.permutation_bound", "DFA.pair_shortest_transfer"
        } <= set(re.findall(r"DFA(?:\.\w+)+", needed)):
            raise ValueError("Missing parts of the revision 2 proof.")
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
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 verify.py [verification.txt]")
    supplied = Path(sys.argv[1]) if len(sys.argv) == 2 else None
    modules, theorems, declarations = verify(Path(__file__).resolve().parent, supplied)
    print(f"Report matches {modules} modules, {theorems} theorem declarations, {declarations} replayed declarations.")
