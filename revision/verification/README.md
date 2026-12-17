# Finite checks for the revision

With Python 3.10 or later, from this directory run

```sh
python3 arithmetic.py > /tmp/dfa-arithmetic.json
diff -u arithmetic.json /tmp/dfa-arithmetic.json
python3 noncommuting.py > /tmp/dfa-noncommuting.json
diff -u noncommuting.json /tmp/dfa-noncommuting.json
```

Both programs use only the standard library, fixed random seeds and assertions. Use the normal interpreter with assertions enabled.

[Arithmetic](arithmetic.py) checks the split, the return and avoidance conditions, positive offsets, prime powers and periodicity. Small densely populated examples use a reduced cutoff. A separate case uses the full cutoff. The [recorded output](arithmetic.json) includes 1,170 splits and 35,894 explicit return calculations.

[Noncommuting tests](noncommuting.py) use all 60 elements of the alternating group on five letters with the paper's right-action convention. They test the signal, the inverse substitutions, twisted responses and the three-color construction. The [output](noncommuting.json) includes cases detecting intentionally wrong colors and merges. These checks test finite instances. The general proof and its literature inputs are described in the [Lean guide](../lean/README.md).
