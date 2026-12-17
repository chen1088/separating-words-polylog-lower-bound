# Axioms of the Lean proof

**The DFA lower bound uses four axioms.** Lean reports the following for
[`DFA.separation_bound`](DFA/Paper.lean#L61-L67), Theorem 1.1.

```text
'DFA.separation_bound' depends on axioms: [propext, Classical.choice, Quot.sound, DFA.Cited.finiteSimpleGroups]
```

The project declares two mathematical axioms. Each collects several
published facts. The main proof uses the first, and a separate proof
of the permutation bound uses the second.

| Axiom | Meaning | Main proof | Comparison |
| --- | --- | :---: | :---: |
| `propext` | Logically equivalent propositions are equal. | Yes | Yes |
| `Classical.choice` | A proof that a type is nonempty lets us choose an element. | Yes | Yes |
| `Quot.sound` | Related elements have equal images in the quotient by that relation. | Yes | Yes |
| [`DFA.Cited.finiteSimpleGroups`](DFA/Cited.lean#L44) | Classification, numerical data and specific group models. | Yes | No |
| [`DFA.Cited.subgroupIndices`](DFA/IndexCited.lean#L32) | Classification, order formulas and lower bounds on subgroup indices. | No | Yes |

The first three are standard Lean foundations. They suffice for the
transfer from permutations to transformations (`DFA.pair_shortest_transfer`)
and the characterization of the maximum over equal-length word pairs
(`DFA.exact_extremum`).
The [audit](verification.txt#L1678-L1723) lists the dependencies of each result.

The same three foundations suffice for [`DFA.pair_bound`](DFA/Transfer.lean#L85),
[`DFA.two_letter_images`](DFA/SmallImage.lean#L57) and both parts of Proposition 15.3,
[`DFA.prefix_rank_bound`](DFA/PrefixImages.lean#L147) and
[`DFA.prefix_rank_log`](DFA/PrefixImages.lean#L158). [`DFA.short_word_ranks`](DFA/Paper.lean#L92),
Theorem 15.2, uses the same fourth axiom as Theorem 1.1.

## Main proof

[`DFA.Cited.finiteSimpleGroups`](DFA/Cited.lean) asserts
[`DFA.Verification.Coverage`](DFA/Families.lean#L80-L84).
For every nonabelian finite simple group $T$, either $T$ is isomorphic
to an alternating group $A_m$ with $m\ge 9$, or there is a family label
for which **both** of the following hold.

1. [`Family.parameters`](DFA/Families.lean#L31-L56) gives the order of
   the outer automorphism group and the applicable field and rank data.
   It also supplies the order of $T$ for the [32 listed cases](DFA/ClassicalOrders.lean#L11-L31)
   and for the exceptional families other than Suzuki. The list includes
   $A_5$ through $A_8$, $\mathrm{PSL}_2(7)$, the 26 sporadic groups
   and the Tits group.
2. [`Family.model`](DFA/Families.lean#L63-L76) supplies the specified
   realizations for groups of Lie type. These include [classical matrix
   groups and quotient maps](DFA/ClassicalModels.lean#L91-L127),
   [root subgroups with a field action and the two Ree subgroup descriptions](DFA/ExceptionalModels.lean#L30-L75),
   and [Suzuki matrices](DFA/SuzukiModel.lean#L17-L21).
   The finite list requires only the numerical data.

Lean derives the needed size bounds for classical and Suzuki groups
from the models. It proves the forms of Kohl's inequality and the
Helfgott–Seress diameter bound used here, then the permutation and
DFA bounds. The [source guide](README.md#where-the-inputs-come-from)
and [group note, §§6–7](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/a2a3159e07bc4cfbc7406ddc702e83097f39ac72/verification/group_inputs.tex#L1354) explain
which literature results supply the input. Lean checks the deductions
from these facts. The facts themselves remain external.

The main theorem has no group-theoretic arguments. To see exactly
where the assumption enters, compare [`Coverage.standard`](DFA/Families.lean#L154-L158),
which takes `Coverage` as a premise, with [`DFA.permutation_bound`](DFA/Paper.lean#L36-L38),
which supplies it using `DFA.Cited.finiteSimpleGroups`.

## Separate comparison

[`DFA.Cited.subgroupIndices`](DFA/IndexCited.lean) asserts
[`DFA.Verification.IndexCoverage`](DFA/IndexFormulas.lean#L73-L78).
It has the same alternating case. Otherwise a single family label gives
the [full group and outer automorphism orders](DFA/Families.lean#L31-L46)
and a [lower bound](DFA/IndexFormulas.lean#L16-L68) on the index
$[T:B]$ of every proper subgroup $B$ of $T$. The bound need not be
attained. [Appendices A and B](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/a2a3159e07bc4cfbc7406ddc702e83097f39ac72/verification/group_inputs.tex#L2122)
give the tables and sources.

From these data [`DFA.ReferenceResults`](DFA/ReferenceResults.lean)
derives the version of Maróti's theorem used in the comparison and
proves `DFA.comparison_bound`. The main module [`DFA.Paper`](DFA/Paper.lean)
does not import this axiom. Both names appear in the
[combined report](verification.txt#L2123-L2144) because it covers both proofs.

## Check the dependencies

From the repository root with [Lean 4.19.0](lean-toolchain) installed, run

```sh
cd humanization/ver1/lean
lake build DFA
lake env lean --stdin <<'LEAN'
import DFA
#print axioms DFA.pair_shortest_transfer
#print axioms DFA.two_letter_images
#print axioms DFA.prefix_rank_bound
#print axioms DFA.prefix_rank_log
#print axioms DFA.short_word_ranks
#print axioms DFA.separation_bound
#print axioms DFA.superpolylog
#print axioms DFA.comparison_bound
#print DFA.Verification.Coverage
#print DFA.Verification.IndexCoverage
LEAN
```

For the full check, follow the [rebuild instructions](README.md#reproduce-the-verification).
The [replay](Replay.lean#L385-L391) checks all 13 main results and all
5 comparison results individually, then checks the combined dependencies.
