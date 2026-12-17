"""Rebuild every project module from source, print the theorems, replay their proofs.

Run with a working Lean 4.19.0 mathlib environment, e.g. lake env python3 rebuild.py.
This script writes fresh object files to a temporary directory outside the source tree.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parent
os.chdir(base)
paths = [Path("DFA.lean")] + sorted(Path("DFA").rglob("*.lean"))
names = {".".join(p.with_suffix("").parts): p for p in paths}
deps = {}
digest = sha256()
for name, p in names.items():
    digest.update(p.as_posix().encode() + b"\0" + p.read_bytes() + b"\0")
    deps[name] = set(re.findall(r"^import (DFA(?:\.\w+)*)$", p.read_text(), re.M))
for aux in ("Audit.lean", "Replay.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "rebuild.py"):
    digest.update(aux.encode() + b"\0" + Path(aux).read_bytes() + b"\0")

def check(*args):
    result = subprocess.run(["lean", *args], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=env)
    if result.stdout:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    if "PANIC" in result.stdout or "error:" in result.stdout:
        raise RuntimeError("Lean printed a diagnostic")

with tempfile.TemporaryDirectory(prefix="dfa-verification-") as target:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    env["LEAN_PATH"] = os.pathsep.join([target, env.get("LEAN_PATH","")])
    check("--version")
    print("Proof sources and verification files, SHA-256", digest.hexdigest(), flush=True)
    def build(name):
        p = names[name]
        print(f"Building {name}\n", end="", flush=True)
        out = Path(target) / p.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        check("-j2", "-DwarningAsError=true", "-DautoImplicit=false", "-o", str(out), str(p))
    jobs = int(os.environ.get("DFA_JOBS", "1"))
    graph = TopologicalSorter(deps)
    graph.prepare()
    # Only submit modules whose project dependencies all finished successfully.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in sorted(graph.get_ready()):
                pending[pool.submit(build, name)] = name
            ready, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in ready:
                task.result()
                graph.done(pending.pop(task))
    check("Audit.lean")
    check("--run", "Replay.lean")
    print("Clean build and kernel replay passed.", flush=True)
