"""Check the finite table and sample family orders against GAP 4.14 and SmallGrp.

After building DFA, run from the Lean project with
    lake env python3 ../verification/group_orders.py
Use GAP to select a GAP executable if the command is not named gap.
"""
from ast import literal_eval, parse
import json
import os
from pathlib import Path
from subprocess import PIPE, run

HERE = Path(__file__).resolve().parent
FINITE = """A5 A6 A7 A8 L2(7) M11 M12 M22 M23 M24 J1 J2 J3 J4 Co1 Co2 Co3
HS McL Suz He HN Th ON Ru Ly Fi22 Fi23 F3+ B M 2F4(2)'""".split()
# DataAboutSimpleGroup in GAP 4.14 has no outer-order data for these samples.
ORDER_ONLY = {"2F4(8)", "E6(2)", "E6(4)", "2E6(2)", "2E6(3)", "E7(2)", "E7(3)", "E8(2)"}

GAP_TEST = r"""
if LoadPackage("smallgrp") <> true then Error("Install SmallGrp"); fi;
for row in rows do
    name := row[1];;
    n := row[2];;
    # The order 20160 and the pairs of types B and C need disambiguation.
    group := fail;;
    if name = "A8" then group := AlternatingGroup(8);
    elif name = "L3(4)" then group := PSL(3,4);
    elif name = "S6(3)" then group := PSp(6,3);
    elif name = "O7(3)" then group := POmega(0,7,3);
    elif name = "O7(5)" then group := POmega(0,7,5);
    fi;
    if group = fail then
        c := IsomorphismTypeInfoFiniteSimpleGroup(n);
    else
        if Size(group) <> n then Error("Wrong order for ",name); fi;
        c := IsomorphismTypeInfoFiniteSimpleGroup(group);
    fi;
    if c = fail or not IsBound(c.series) then Error("Unknown order for ",name); fi;
    if name in orderOnly then
        Print(c.shortname, " -", "\n");
    else
        info := DataAboutSimpleGroup(c);
        if name in finite then label := info.tomName; else label := c.shortname; fi;
        Print(label, " ", info.fullAutGroup[1], "\n");
    fi;
od;
QUIT;
"""


def main():
    lean = run(["lean", "-DwarningAsError=true", "-DautoImplicit=false",
                str(HERE / "OrderSamples.lean")], text=True, stdout=PIPE)
    if lean.returncode:
        raise RuntimeError(lean.stdout)
    finite, samples = (literal_eval(expr.value) for expr in parse(lean.stdout).body)
    rows = [(name, n, b) for name, (n, b) in zip(FINITE, finite, strict=True)] + samples
    if len(samples) != 49 or len({name for name, _, _ in rows}) != len(rows):
        raise ValueError("Missing or duplicate rows")
    if not ORDER_ONLY <= {name for name, _, _ in samples}:
        raise ValueError("Check the list of types without GAP outer-order data")
    program = (f"rows := {json.dumps(rows)};;\nfinite := {json.dumps(FINITE)};;\n"
               f"orderOnly := {json.dumps(sorted(ORDER_ONLY))};;\n" + GAP_TEST)
    gap = run([os.environ.get("GAP", "gap"), "-A", "-r", "-q", "-b", "-T", "-x", "4096"],
              input=program, text=True, capture_output=True)
    if gap.returncode or gap.stderr:
        raise RuntimeError(gap.stdout + gap.stderr)
    results = gap.stdout.splitlines()
    for (name, _, b), observed in zip(rows, results, strict=True):
        expected = f"{name} {'-' if name in ORDER_ONLY else b}"
        if observed != expected:
            raise ValueError(f"Expected {expected!r}, GAP returned {observed!r}")
    print(json.dumps({
        "finite_table_rows": len(finite),
        "sample_family_rows": len(samples),
        "orders_compared": len(rows),
        "outer_indices_compared": len(rows) - len(ORDER_ONLY),
        "orders_without_outer_comparison": sorted(ORDER_ONLY),
    }, indent=2))


if __name__ == "__main__":
    main()
