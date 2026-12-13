# Positive identities and deterministic word separation

Lean 4.19.0 and Mathlib v4.19.0. Start with
[Paper.lean](DFA/Paper.lean) and the [verification report](verification.txt).
The accompanying documents are the
[manuscript](../quasipolynomial_identities.tex) and the
[group input note](../group_inputs.tex).

## The statements

`DFA.separation_bound` says that for some absolute $c>0$
and every sufficiently large $n$, two distinct binary words of length
$n$, with the same letter counts, require at least

$$\exp\left(c\left(\frac{\log n}{\log\log n}\right)^{1/4}\right)$$

states to separate. It quantifies over Mathlib automata `A : DFA Bool σ`
on arbitrary finite state types and uses membership in `A.accepts`.
All logs in this statement are natural.

| Result | Lean statement |
| --- | --- |
| Bound on both shortest identity lengths | `DFA.identity_lengths` |
| Balanced witnesses from every start | `DFA.balanced_identities` |
| Integer form of the separation estimate | `DFA.integer_separation` |
| Lower bound for one computable sequence | `DFA.family_bound` |
| Divergence after division by $(\log n)^a$ for every fixed real $a$ | `DFA.superpolylog` and `DFA.family_superpolylog` |

## External facts

None of the statements above takes a group theorem as an argument.
The project has two cited mathematical axioms. They are used in
separate proofs. Each packages several published facts.

* **Main proof.** [`DFA.Cited.finiteSimpleGroups`](DFA/Cited.lean)
  has type [`DFA.Verification.Coverage`](DFA/Families.lean).
  Every nonabelian finite simple group is alternating of degree at
  least nine or has one of the listed sets of data. These are the
  group and outer automorphism orders and standard realizations
  for the groups of Lie type. Section 6 of the note explains the
  classification, models and sources.
* **Independent comparison.** [`DFA.Cited.subgroupIndices`](DFA/IndexCited.lean)
  has type [`DFA.Verification.IndexCoverage`](DFA/IndexFormulas.lean).
  This uses the classification and order data with lower bounds
  on indices of proper subgroups in place of matrix models. See
  Appendices A and B of the note. `DFA.Paper` does not import this axiom.

The kernel checks the deductions from the cited facts. Establishing
the cited facts themselves and matching the Lean formulations to
the original sources remain external to that check. For example,
the main proof uses central quotients of classical groups, two root
subgroups with a specified field action, two Ree direct products,
and particular matrices in the Suzuki group. It does not assume a
bound on a permutation degree, a diameter, or a word length.

To inspect just the main proof after building, run

```sh
lake env lean --stdin <<'LEAN'
import DFA.Paper
#check DFA.separation_bound
#print axioms DFA.separation_bound
#print DFA.Verification.Coverage
#print axioms DFA.Verification.Coverage.standard
LEAN
```

## Proof without minimum permutation degrees

* [Elementary](DFA/Elementary.lean) proves generation of the special
  linear group by elementary matrices and perfectness in dimensions
  at least three. [DualPairs](DFA/DualPairs.lean),
  [Hermitian](DFA/Hermitian.lean) and [ClassicalModels](DFA/ClassicalModels.lean)
  construct the linear subgroups, check preservation of the forms
  and control the kernel after passing to a central quotient.
* [ExceptionalModels](DFA/ExceptionalModels.lean) passes from the
  action of Frobenius on two root subgroups to the fixed copy of
  the special linear group over the base field. It also handles the
  two Ree cases. [SuzukiMatrices](DFA/SuzukiMatrices.lean) and
  [SuzukiModel](DFA/SuzukiModel.lean) construct a faithful affine
  subgroup from a root matrix and a torus.
  [Families](DFA/Families.lean) proves `Coverage.standard`, which
  supplies the intermediate statement `StandardData`.
* [ClassicalOrders](DFA/ClassicalOrders.lean) contains the exact finite
  list and the order formulas for classical groups. Appendix A of
  the note links the finite cases to the ATLAS and GAP tables.
  [ExceptionalOrders](DFA/ExceptionalOrders.lean) treats exceptional
  groups. [Catalogue](DFA/Catalogue.lean) proves the two estimates
  used in both degree inductions.
* [OrbitIndex](DFA/OrbitIndex.lean) applies the orbit counting formula
  to the coset action on an arbitrary proper subgroup.
  [ConjugateRows](DFA/ConjugateRows.lean) and
  [LinearBlock](DFA/LinearBlock.lean) supply the affine and special
  linear calculations. This proves the index estimate, with no
  classification of maximal subgroups.
* [ComponentOrbits](DFA/ComponentOrbits.lean),
  [LargeFactors](DFA/LargeFactors.lean) and [PrimitiveCheck](DFA/PrimitiveCheck.lean)
  replace the primitive order theorem in the induction on degree.
  [ScaledCalendar](DFA/ScaledCalendar.lean) extends permutations by
  fixed points so the weaker degree estimate suffices.
* [CoordinateBound](DFA/CoordinateBound.lean) and [PowerDiameter](DFA/PowerDiameter.lean)
  control simultaneous actions. [PrimitiveOrders](DFA/PrimitiveOrders.lean),
  [PrimitivePrice](DFA/PrimitivePrice.lean) and [TransitiveDiameter](DFA/TransitiveDiameter.lean)
  prove the estimate for transitive groups with a product of diameters
  on smaller alternating degrees.
* [OrbitMixing](DFA/OrbitMixing.lean), [SupportSplit](DFA/SupportSplit.lean)
  and [SmallSupport](DFA/SmallSupport.lean) give the short walks,
  splitting and commutator arguments. [InstructionPaths](DFA/InstructionPaths.lean)
  and [Centralizer](DFA/Centralizer.lean) construct five words whose
  common centralizer moves few points.
* [TripleComponents](DFA/TripleComponents.lean) and [LocalAction](DFA/LocalAction.lean)
  find an alternating action on most of a list. [SparseDescent](DFA/SparseDescent.lean)
  supplies the power step in [LayerDescent](DFA/LayerDescent.lean).
  [LayerCreation](DFA/LayerCreation.lean) and [ExtendList](DFA/ExtendList.lean)
  give many short words fixing the list and use them for repeated splitting.
* [ListAccounting](DFA/ListAccounting.lean), [OrbitRounds](DFA/OrbitRounds.lean),
  [DiameterReduction](DFA/DiameterReduction.lean) and [DiameterRecursion](DFA/DiameterRecursion.lean)
  account for word lengths and finish both inductions.
  [Structure](DFA/Structure.lean) combines the estimates.
  `DFA.helfgott_seress` gives the undirected alternating-group
  diameter estimate uniformly over all generating sets.
  `DFA.permutation_bound` proves `DFA.SharpInput 4`, the dyadic
  permutation identity estimate. [MainResults](DFA/MainResults.lean)
  converts the estimates to real logarithms, and [Paper](DFA/Paper.lean)
  gives the final theorems.

## Independent proof of the reference statements

[ReferenceResults](DFA/ReferenceResults.lean) proves
`DFA.comparison_results` from the numerical table alone. It is the
conjunction of the following three statements, with exactly the
scope needed here.

* [MarotiReference](DFA/MarotiReference.lean) defines `DFA.Reference.Maroti`
  for primitive actions on more than 64 points. It gives the strict
  order threshold $n^{1+\lfloor\log_2 n\rfloor}$ or an action on tuples
  of subsets containing all independent even permutations. The stronger
  product bound in Maróti’s paper and small degrees lie outside this claim.
* [OuterReference](DFA/OuterReference.lean) defines `DFA.Reference.Kohl`
  as $2^{|\operatorname{Out}(T)|}<|T|$ for every nonabelian finite simple $T$.
* [DiameterReference](DFA/DiameterReference.lean) defines
  `DFA.Reference.HelfgottSeress` for all sufficiently large alternating
  degrees. Words can use generators and their inverses.

[ClassicalIndices](DFA/ClassicalIndices.lean), [ExceptionalIndices](DFA/ExceptionalIndices.lean)
and [OrderProducts](DFA/OrderProducts.lean) estimate the exact formulas.
[FiniteRows](DFA/FiniteRows.lean), [LinearRows](DFA/LinearRows.lean),
[OrthogonalRows](DFA/OrthogonalRows.lean) and [ExceptionalRows](DFA/ExceptionalRows.lean)
check the numerical inequalities. [IndexDerivation](DFA/IndexDerivation.lean)
proves `IndexCoverage.actions`, deriving [`ActionData`](DFA/IndexRows.lean)
and hence [`SimpleGroupData`](DFA/SimpleGroupData.lean).
[TableChecks](DFA/TableChecks.lean) and [Classification](DFA/Classification.lean)
use these estimates for the sharper degree bound and the diameter theorem.

[BlockIndex](DFA/BlockIndex.lean), [ComponentOrders](DFA/ComponentOrders.lean),
[LocalStabilizer](DFA/LocalStabilizer.lean) and [SubsetCoordinates](DFA/SubsetCoordinates.lean)
recover the primitive action. [MarotiDerivation](DFA/MarotiDerivation.lean)
combines the three arguments. `DFA.comparison_bound` then applies
`DFA.from_references` to give a second proof of `DFA.SharpInput 4`.
The two proofs share the diameter argument and the identity construction.

## Numbered results in the group note

The links point to the statements and their proofs. Lemma 4.6 is
checked for every doubly transitive group of degree at least two,
with constant $1200$ for both occurrences in the lemma.

| Group note | Step | Lean declarations |
| --- | --- | --- |
| 3.1 | Order versus proper subgroup index | [ReferenceResults](DFA/ReferenceResults.lean) `automorphism_index` · [IndexRows](DFA/IndexRows.lean) `ActionRow.price` |
| 4.1 | Diameter of products with simple factors | [PowerDiameter](DFA/PowerDiameter.lean) `comm_power`, `nonabelian_power`, `alt_power` |
| 4.2 | Transitive groups | [Paper](DFA/Paper.lean) `transitive_diameter` · [TransitiveDiameter](DFA/TransitiveDiameter.lean) `transitive_estimate` |
| 4.3 | Small support | [SmallSupport](DFA/SmallSupport.lean) `small_support` |
| 4.4 | Common centralizer of five words | [Centralizer](DFA/Centralizer.lean) `central_words` |
| 4.5 | Large alternating action and orbit | [TripleComponents](DFA/TripleComponents.lean) `giant` · [LocalAction](DFA/LocalAction.lean) `layer` · [LayerDescent](DFA/LayerDescent.lean) `Layer.orbit` |
| 4.6 | Splitting under double transitivity | [SplittingBound](DFA/SplittingBound.lean) `splitting_log` · [SupportSplit](DFA/SupportSplit.lean) `pair_splitting` |
| 5.1 | Degree and outer order from index bounds | [ReferenceResults](DFA/ReferenceResults.lean) `index_estimates` · [TableChecks](DFA/TableChecks.lean) `SimpleGroupData.degree`, `SimpleGroupData.kohl` |
| 6.1 | Degree from standard subgroups | [Paper](DFA/Paper.lean) `simple_degree` · [Catalogue](DFA/Catalogue.lean) `StandardData.degree` |

## Reproduce the verification

From this directory with Elan, Git and Python 3.9 or newer installed, run

```sh
lake build DFA
lake env lean Audit.lean
```

The [manifest](lake-manifest.json) pins Mathlib and its dependencies.
The first build can be slow. Where available, running
`lake exe cache get` before the build fetches precompiled Mathlib files.
If the cache is unavailable, use the following commands instead to
compile from source with the pinned manifest.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake build DFA
lake env lean Audit.lean
```

For a fresh build of the project in a temporary directory and a second
kernel check, run

```sh
lake env python3 rebuild.py
```

The rebuild uses the compiled dependencies and creates fresh project
objects. It uses one build worker by default.
Set `DFA_JOBS=3` for three workers if memory permits. It compiles every
project module with automatic implicit parameters disabled and warnings
treated as errors, then runs the audit and [Replay.lean](Replay.lean).
Replay enumerates declarations by their defining modules, covering
every theorem in the project, including private and generated lemmas.
It checks the name, defining module and full type of both cited axioms.
It traverses the dependencies of each of the 12 main results and 5
comparison results and checks them against the two separate lists.
Apart from `propext`, `Classical.choice` and `Quot.sound`, each result
must use exactly the indicated axiom. The remaining proof modules
use only the three foundations, including the proofs of the intermediate
implications with their inputs abstracted. [Audit.lean](Audit.lean)
prints the actual statements, definitions and axiom dependencies.

Replay checks the logical declarations and their dependencies in a
fresh Lean kernel environment starting with `Init.Prelude`. The two
cited axioms are accepted as axioms during replay. Compiler-generated
unsafe code is skipped and the checker rejects any proof dependency
on unsafe or partial declarations beyond the prelude. It uses the
same trusted Lean kernel and prelude.

The short list of named results in `Replay.lean` checks that the
expected entry points are still present. The number of theorem
declarations in the report includes auxiliary lemmas generated by Lean.

[verification.txt](verification.txt) records the clean run. The command
`python3 verify.py` checks the source digest, coverage of every
module, selected theorem names, axiom list and completion markers. This quick check
does not run Lean. To verify the mathematics from the sources use the
rebuild command above.

## Guide to the proof

The numbers refer to the paper’s named results unless a section is
indicated. Each link opens the file containing the listed declarations.
The names are given without the enclosing namespaces.

| Paper | Step | Lean declarations |
| --- | --- | --- |
| 1.1 | All sufficiently large lengths | [Paper](DFA/Paper.lean) `separation_bound`, `superpolylog`, `family_bound`, `family_superpolylog` |
| 1.2, 2.1–2.2 | Length estimates and the transfer | [Paper](DFA/Paper.lean) `identity_lengths`, `balanced_identities` · [Transfer](DFA/Transfer.lean) `regularizer_bound`, `shortest_transfer` · [SharpThree](DFA/SharpThree.lean) `direct_input` · [IdentityBounds](DFA/IdentityBounds.lean) `SharpInput.real_identities` |
| 2.3–2.4 | Common lists and stopped walks | [Averages](DFA/Averages.lean) `covers` · [LocalMoves](DFA/LocalMoves.lean) `descent` · [StoppedWalk](DFA/StoppedWalk.lean) `local_lists` |
| 2.5–2.7 | Contraction, counts and a stable image | [LocalMoves](DFA/LocalMoves.lean) `contract`, `test_menu` · [Regularizer](DFA/Regularizer.lean) `common_gain`, `advance_twice`, `stable_word` |
| 3.1–3.2 | Escape from a subgroup and the common replacement | [Mixing](DFA/Mixing.lean) `short_shift` · [Isolation](DFA/Isolation.lean) `escape` · [Differences](DFA/Differences.lean) `normal_replacement`, `quotient_replacement` |
| 3.2–3.3 | Return phases, preparation and abelian images | [Phases](DFA/Phases.lean) `phase_return` · [Preparation](DFA/Preparation.lean) `prepare_preserves` · [Abelian](DFA/Abelian.lean) `abelian_pair` |
| 4.1 | One comparison for both families | [GroupInputs](DFA/GroupInputs.lean) `natural_mask` · [Comparison](DFA/Comparison.lean) `comparison` · [Comparisons](DFA/Comparisons.lean) `uniform_both` |
| 4.2–4.4 | Vanishing on actions and simple components | [Descent](DFA/Descent.lean) `strong_actions`, `strong_vanish`, `jointly_faithful` · [Stages](DFA/Stages.lean) `wait_simple` · [Automorphisms](DFA/Automorphisms.lean) `order_steps` · [Socle](DFA/Socle.lean) `Component.simple`, `piece_count` |
| 5.1–5.2 | Direct products and consecutive choices | [Products](DFA/Products.lean) `product_diameter` · [NaturalProducts](DFA/NaturalProducts.lean) `natural_marking` · [Reachability](DFA/Reachability.lean) `all_values` |
| Lemma 5.3 and the rest of Section 5 | Positive sampling, inversion and padding | [Mixing](DFA/Mixing.lean) `positive_walk` · [PositiveInverse](DFA/PositiveInverse.lean) `merge_correct`, `exact_length` |
| 6.1–6.2 | Reading a conjugator and the mixed identity | [NaturalRead](DFA/NaturalRead.lean) `natural_read` · [NaturalProducts](DFA/NaturalProducts.lean) `conditional_cycle` · [NaturalMixed](DFA/NaturalMixed.lean) `natural_mixed` |
| 7.1–7.3 | Enlarging a list and detecting errors | [Sampling](DFA/Sampling.lean) `Sampler.enlarge`, `triple_hit` · [Circuits](DFA/Circuits.lean) `err_diameter`, `detector` · [Tests](DFA/Tests.lean) `power_condition` |
| 7.4–7.5 | Recovering labels and positive inverses | [Recognition](DFA/Recognition.lean) `recognize` · [Labels](DFA/Labels.lean) `natural_labels` · [NaturalInverse](DFA/NaturalInverse.lean) `natural_inverses` |
| 8.1–8.2 | Conditional words and sampling | [OpenDictionary](DFA/OpenDictionary.lean) `Context.gate`, `sample`, `Sample.truth`, `Sample.cover` · [BoundedInverse](DFA/BoundedInverse.lean) `open_inverse` |
| 8.3–8.4 | Signal propagation and equality tests | [Isolation](DFA/Isolation.lean) `trees_chance`, `equality_leaves`, `conditional_tower` |
| 8.5–8.7 | First match, conjugator and common template | [Coordinates](DFA/Coordinates.lean) `Context.first` · [BoundedInverse](DFA/BoundedInverse.lean) `Context.recover`, `Context.recipe` |
| Section 9 | Generating windows and signatures | [Windows](DFA/Windows.lean) `Context.read` · [Signatures](DFA/Signatures.lean) `canonical` |
| 10.1 | A shallow tree of periods | [Splitting](DFA/Splitting.lean) `random_cut` · [Periods](DFA/Periods.lean) `narrow_tree`, `narrowWidth` |
| Sections 11–13 | Leaves, offsets and rows | [LocalSignals](DFA/LocalSignals.lean) `literal_leaves` · [Residues](DFA/Residues.lean) `universal_gaps` · [RowLayout](DFA/RowLayout.lean) `avoiding_rows` · [Rows](DFA/Rows.lean) `See.right` |
| Sections 12–13 | Merging schedules | [Requests](DFA/Requests.lean) `one_mask` · [Sheets](DFA/Sheets.lean) `one_mask` |
| Section 14 | Total expanded length and agreement | [Summation](DFA/Summation.lean) `level_cost` · [Calendar](DFA/Calendar.lean) `direct_cost` · [SharpThree](DFA/SharpThree.lean) `direct_agreement` |
| Section 15 | Extrema, balanced search and limits | [Search](DFA/Search.lean) `price_minimal` · [Inversion](DFA/Inversion.lean) `bounds` · [Automata](DFA/Automata.lean) `exact_extremum`, `Search.le_card` · [MainResults](DFA/MainResults.lean) `SharpInput.ratios` · [Paper](DFA/Paper.lean) `integer_separation` |

The entries track the proof of the two main theorems. Some arguments
are split across files or use different parameters. Lean uses inverse
permutations for right actions and allows natural degrees through
$2^{g+4}$, as explained in Section 15.2.

For example, to read Proposition 8.1 in `Context.gate`, take $r=b$,
$L=1+\lfloor\log_2(b+1)\rfloor$ and $S=(b+1)L$. Choose a fixed integer
$c$ with at most $2^{c(b+1)}$ letters. Testing a word equality costs
at most $2t$ after multiplying by the inverse of one side. Take the
least nonnegative $a,d$ with $2t\le 2^{aS}$ and $D\le d(b+1)$.
By [Costs](DFA/Costs.lean) and [OpenDictionary](DFA/OpenDictionary.lean)
the length bound is

$$
  2^{(a+61(c+2)+22d+810)S}.
$$

Since $2^{aS}\le 2(t+1)2^S$ and $dS\le(D+b+1)L$, this is at most
$(t+1)2^{O((b+D)\log(b+2))}$. This rounding explains both the
dependence on circuit depth and the linear dependence on word length.

`DFA.shortest_transfer` proves the two-sided comparison between the
shortest identity lengths using only the usual Lean foundations.
`DFA.exact_extremum` and `DFA.separation_threshold` identify the maximum
of the least separating state counts and its relation to identity length.
`DFA.Search.pair` computes a single balanced pair for each $n\ge2$ by
maximizing at half the length, swapping the blocks and padding if needed.
`DFA.Search.bounds` brackets its exact cost between the unrestricted
extrema at $\lfloor n/2\rfloor$ and $n$. These finite statements also
use only the usual Lean foundations.

To reproduce the length-eight example in Section 15.1 after `lake build DFA`, run

```sh
lake env lean --stdin <<'LEAN'
import DFA.Inversion
open DFA.Search
#eval (worst 4, value (worst 4))
#eval (pair 8, states 8)
LEAN
```

Read `false` as 0 and `true` as 1. The first maximizing pair at length
four is `0001`, `0111`. The resulting pair at length eight is `00010111`,
`01110001`. Both pairs need exactly three states.
