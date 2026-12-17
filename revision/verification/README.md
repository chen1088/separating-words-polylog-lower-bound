# Finite checks for the earlier cube-root estimate

These tests accompany the [formalized proof](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex). See [revision 2](../README.md) for the current manuscript and its verification status.

With Python 3.10 or later, from this directory run

```sh
python3 arithmetic.py > /tmp/dfa-arithmetic.json
diff -u arithmetic.json /tmp/dfa-arithmetic.json
python3 noncommuting.py > /tmp/dfa-noncommuting.json
diff -u noncommuting.json /tmp/dfa-noncommuting.json
```

The two programs above use only the standard library, fixed random seeds and assertions. Use the normal interpreter with assertions enabled.

[Arithmetic](arithmetic.py) checks the split, the return and avoidance conditions, positive offsets, prime powers and periodicity. Small densely populated examples use a reduced cutoff. A separate case uses the full cutoff. The [recorded output](arithmetic.json) includes 1,170 splits and 35,894 explicit return calculations.

[Noncommuting tests](noncommuting.py) use all 60 elements of the alternating group on five letters with the paper's right-action convention. They test the signal, the inverse substitutions, twisted responses and the three-color construction. The [output](noncommuting.json) includes cases detecting intentionally wrong colors and merges. These checks test finite instances. The general proof and its literature inputs are described in the [Lean guide](../lean/README.md).

## Comparison with GAP

After building the [Lean project](../lean/README.md#reproduce-the-verification), install GAP with the SmallGrp package. The recorded run used GAP 4.14.0 and SmallGrp 1.5.4. From this directory run

```sh
cd ../lean
lake env python3 ../verification/group_orders.py > /tmp/dfa-orders.json
diff -u ../verification/group_orders.json /tmp/dfa-orders.json
```

[OrderSamples.lean](OrderSamples.lean) exports the 32 pairs in the actual finite table. It also proves the [order predicate](../lean/DFA/Families.lean#L31-L46) for 49 numerical examples, including the twists, triality and exceptional characteristics. These auxiliary calculations are separate from the proof replay.

[The comparison](group_orders.py) asks GAP to identify the simple group from each order and compares the result with the intended name. An order alone can be ambiguous. For example, $A_8$ and $\mathrm{PSL}_3(4)$ both have order 20,160, but their outer indices are 2 and 12. The test uses actual GAP groups for these two cases and the sampled symplectic and odd orthogonal groups of identical order.

GAP matched [all 81 orders and 73 outer indices](group_orders.json). GAP 4.14's `DataAboutSimpleGroup` lacks outer-index data for eight of the samples. The following calculations use $q=p^f$ and [the exceptional-family formulas in the group note](../../verification/group_inputs.tex#L1733-L1754) for those entries.

| Type | Formula for the outer index | Values in order of the listed $q$ |
| --- | --- | --- |
| $E_6$ | $2 f \gcd(3,q-1)$ | $q=2,4$ give $2,12$ |
| $\,{}^2 E_6$ | $2 f \gcd(3,q+1)$ | $q=2,3$ give $6,2$ |
| $\,{}^2 F_4$ | $f$ | $q=8$ gives $3$ |
| $E_7$ | $f \gcd(2,q-1)$ | $q=2,3$ give $1,2$ |
| $E_8$ | $f$ | $q=2$ gives $1$ |

These checks can detect errors in the numerical data. Coverage of all simple groups and the existence of the specified models remain [external inputs](../lean/AXIOMS.md).
