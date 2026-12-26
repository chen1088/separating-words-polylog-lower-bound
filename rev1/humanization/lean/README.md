# Superpolylogarithmic Lower Bound For the Separating Words Problem

## Review project, December 16, 2026

This directory is a complete Lean project for the review version. Build it
from `rev1/humanization/lean/` or extract it into an empty directory. It has its
own Lake manifest, audit and verification report. Its proof builds independently. The two projects share a checker for their archived reports.

Lean 4.19.0 and Mathlib v4.19.0. Start with
[Paper.lean](DFA/Paper.lean), the [axiom list](AXIOMS.md)
and the [verification report](verification.txt).
The accompanying documents are the
[manuscript](../quasipolynomial_identities.tex) and the
[group verification note](../../lean/verification/group_inputs.tex).

The [proof guide](#guide-to-the-proof) links the statements to their Lean source lines.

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
| Return word on the pair table with exponent $460\lceil\log_2 k\rceil+124$ | `DFA.pair_bound` |
| Transfer with exponent $460\lceil\log_2 k\rceil+126$ | `DFA.pair_shortest_transfer` |
| An identity on every table where either letter has rank at most $k$ | `DFA.two_letter_images` |
| Simultaneous rank bound in every separator for all words of length at most $a\lfloor(\log_2 n)/(a+2)\rfloor$ | `DFA.short_word_ranks` |
| Bound on both shortest identity lengths | `DFA.identity_lengths` |
| Balanced witnesses from every start | `DFA.balanced_identities` |
| Integer form of the separation estimate | `DFA.integer_separation` |
| Lower bound for one computable sequence | `DFA.family_bound` |
| Divergence after division by $(\log n)^a$ for every fixed real $a$ | `DFA.superpolylog` and `DFA.family_superpolylog` |

For Theorem 15.2, `wordRank A z` is the number of possible endpoints
after reading `z` from every state of `A`. The pair is chosen before the
automaton and the short word. Theorem 15.2 in `Paper.lean` uses only the
main group input in addition to the Lean foundations. In `SmallImage.lean`
the finite results use only those foundations, and `SharpInput.large_images`
states the asymptotic implication with the permutation bound as a hypothesis.
The sentence about pan tips uses the inclusion of the image of one letter in
the set of tips. The Lean project does not define a pan automaton.

At the endpoint `d = Nat.log 2 n`, [`DFA.prefix_rank_log`](DFA/PrefixImages.lean#L158)
constructs a separator with a rank of at most two for *some* word of length
`d`. Its proof uses no external group facts.

## External facts

Lean reports exactly four axioms for `DFA.separation_bound` and
`DFA.superpolylog` — `propext`, `Classical.choice`, `Quot.sound`
and `DFA.Cited.finiteSimpleGroups`. The [axiom list](AXIOMS.md)
explains each one and identifies the separate comparison axiom.

None of the statements above takes a group theorem as an argument.
[Audit.lean](Audit.lean) applies `DFA.separation_bound`, `DFA.superpolylog`
and `DFA.identity_lengths` directly to the stated goals, with no
extra premises. The project has two cited mathematical axioms, each
packaging several published facts for a different proof.

* **Main proof.** [`DFA.Cited.finiteSimpleGroups`](DFA/Cited.lean)
  has type [`DFA.Verification.Coverage`](DFA/Families.lean).
  Every nonabelian finite simple group is alternating of degree at
  least nine or has a family label. For a label, `Family.parameters`
  gives the outer automorphism order and the field and rank data
  where applicable. It specifies group orders for the finite list
  and the exceptional families other than Suzuki. `Family.model` gives
  standard realizations of the groups of Lie type. Section 6 of the
  note explains the classification, models and sources.
* **Independent comparison.** [`DFA.Cited.subgroupIndices`](DFA/IndexCited.lean)
  has type [`DFA.Verification.IndexCoverage`](DFA/IndexFormulas.lean).
  This uses the classification and full order formulas with lower bounds
  on indices of proper subgroups in place of matrix models. See
  Appendices A and B of the note. `DFA.Paper` does not import this axiom.

The kernel checks the deductions from the cited facts. The group
note records the comparison with the sources. The classification
and the cited data themselves remain external to Lean. For example,
the main proof uses central quotients of classical groups, two root
subgroups with a specified field action, two Ree direct products,
and particular matrices in the Suzuki group. It does not assume a
bound on a permutation degree, a diameter, or a word length.

Intermediate lemmas state their inputs explicitly to make the
dependencies visible. For example, `DFA.from_structure` takes
`StandardData`. The main proof supplies this argument with
`DFA.Cited.finiteSimpleGroups.standard`. The independent comparison
derives `SimpleGroupData` from `DFA.Cited.subgroupIndices` via
`IndexCoverage.actions` and `ActionData.tables`.

### Where the inputs come from

The statement `Coverage` collects facts in the notation of this project.
The table identifies the sources for each clause.
Section 6 of the group note spells out the field conventions and the
choices of model.

| Part of the main input | Source |
| --- | --- |
| Family labels and small isomorphisms | [Wilson, *The Finite Simple Groups*](https://doi.org/10.1007/978-1-84800-988-2), Chapters 2–4 |
| Orders for the finite list and remaining exceptional types | *Atlas of Finite Groups*, Tables 5–6, [ATLAS online](https://brauer.maths.qmul.ac.uk/Atlas/v3/) and [Garge](https://doi.org/10.1007/BF02829803), p. 415 |
| Outer automorphism factors | [Steinberg](https://doi.org/10.4153/CJM-1960-054-6), Sections 3.2–3.6, and [Broto, Møller and Oliver](https://arxiv.org/abs/1601.04566v1), Definition 3.3 and Theorem 3.4 |
| Classical forms and projective quotients | [Cameron, Chapters 2–6](https://webspace.maths.qmul.ac.uk/p.j.cameron/class_gps/cg.pdf), and Kleidman and Liebeck, [Chapter 2](https://doi.org/10.1017/CBO9780511629235.004) and [Chapter 5](https://doi.org/10.1017/CBO9780511629235.007) |
| Root embedding and field action | [Broto, Møller and Oliver](https://arxiv.org/abs/1601.04566v1), Notation 2.2(B), proof of Proposition 2.5 and Definition 3.1 |
| Suzuki matrices and the two Ree subgroups | [Wilson](https://doi.org/10.1112/plms/pds091), Sections 4.2, 6.1, 8.1, 9.3 and 9.4 |

To inspect just the main proof after building, run

```sh
lake env lean --stdin <<'LEAN'
import DFA.Paper
#check DFA.separation_bound
#print axioms DFA.separation_bound
#print axioms DFA.superpolylog
#print DFA.Verification.Coverage
#print DFA.Verification.Family.parameters
#print DFA.Verification.Family.model
#print DFA.Verification.Family.orders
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
* [ModelSize](DFA/ModelSize.lean) and [LinearSize](DFA/LinearSize.lean)
  count matrices with a fixed entry even after projection by scalars.
  For example, bordering a determinant-one matrix gives at least
  $q^{d(d-1)}$ elements in a central quotient of $\mathrm{SL}_d(q)$.
  [ThreeBlocks](DFA/ThreeBlocks.lean) and [OppositeBlocks](DFA/OppositeBlocks.lean)
  count products of unipotent matrices with an intervening diagonal block.
* [FieldTrace](DFA/FieldTrace.lean), [HyperbolicForm](DFA/HyperbolicForm.lean)
  and [UnitaryCount](DFA/UnitaryCount.lean) establish the unitary bound
  in every characteristic. [OrthogonalRadical](DFA/OrthogonalRadical.lean)
  and [OrthogonalPairs](DFA/OrthogonalPairs.lean) construct elements of
  the derived group. [TrialityCount](DFA/TrialityCount.lean) counts at
  least $q^{16}$ elements in dimension eight for odd $q$. This handles
  the outer automorphism factor from triality.
* [MatrixEstimates](DFA/MatrixEstimates.lean) and [MatrixOuter](DFA/MatrixOuter.lean)
  prove the size and outer automorphism inequalities for the classical
  and Suzuki families without using their simple group order formulas.
  [ClassicalOrders](DFA/ClassicalOrders.lean) checks the finite list
  and [ExceptionalOrders](DFA/ExceptionalOrders.lean) handles the other
  exceptional families. Appendix A links the finite cases to the ATLAS
  and GAP tables.
* [Families](DFA/Families.lean) combines the constructions and estimates
  in `Family.estimates` and `Coverage.standard`. The intermediate result
  `StandardData` suffices for the two estimates in [Catalogue](DFA/Catalogue.lean).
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
  product bound in [Maróti’s Theorem 1.1](https://users.renyi.hu/~maroti/primitive.pdf)
  and small degrees lie outside this claim.
* [OuterReference](DFA/OuterReference.lean) defines `DFA.Reference.Kohl`
  as $2^{|\operatorname{Out}(T)|}<|T|$ for every nonabelian finite simple $T$.
  This is Theorem 1 of [Kohl’s 2003 note](https://stefan-kohl.github.io/preprints/outbound.pdf).
* [DiameterReference](DFA/DiameterReference.lean) defines
  `DFA.Reference.HelfgottSeress` for all sufficiently large alternating
  degrees. Words can use generators and their inverses. See the
  [Main Theorem of Helfgott and Seress](https://doi.org/10.4007/annals.2014.179.2.4).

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

The [report checker](../../lean/verify.py) uses the original case-sensitive file order on Windows and Linux. To reproduce the archived build with the same file order, run `rebuild.py` on Linux or in WSL.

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
It traverses the dependencies of each of the 13 main results and 5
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
`python3 ../../lean/verify.py --review` checks the source digest, coverage of every
module, selected theorem names, axiom list and completion markers. This quick check
does not run Lean. To verify the mathematics from the sources use the
rebuild command above.

## Guide to the proof

The table follows the manuscript’s numbered statements in order.
Each declaration links to its source line. Some results use several
declarations, and the formalization sometimes proves the instance
needed in a later argument. For example, the threshold entries in
Lemma 1.3 cover the DFA case. The paper gives the parallel permutation
argument. Proposition 11.1 allows any fixed constant in the depth
budget. The formal proof fixes a budget sufficient for the comparison.

| Result | Statement | Lean source and declarations |
| --- | --- | --- |
| Theorem 1.1 | Separation at every sufficiently large length | Paper [`separation_bound`](DFA/Paper.lean#L61), [`superpolylog`](DFA/Paper.lean#L86) |
| Theorem 1.2 | Transfer and positive identities | Transfer [`pair_shortest_transfer`](DFA/Transfer.lean#L314) · Paper [`identity_lengths`](DFA/Paper.lean#L42), [`balanced_identities`](DFA/Paper.lean#L48) · SharpThree [`direct_input`](DFA/SharpThree.lean#L91) · IdentityBounds [`SharpInput.real_identities`](DFA/IdentityBounds.lean#L31) |
| Lemma 1.3 | Separation threshold and balancing | Automata [`law_iff_automata`](DFA/Automata.lean#L45), [`exact_extremum`](DFA/Automata.lean#L89) · Search [`price_iff`](DFA/Search.lean#L90) · Transfer [`separation_threshold`](DFA/Transfer.lean#L425) · Inversion [`balanced`](DFA/Inversion.lean#L184), [`balanced_half`](DFA/Inversion.lean#L205) |
| Theorem 2.1 | A common return word | Transfer [`pair_bound`](DFA/Transfer.lean#L85), [`universal_regularizer`](DFA/Transfer.lean#L96) |
| Corollary 2.2 | Transfer of permutation identities | Transfer [`pair_shortest_transfer`](DFA/Transfer.lean#L314), [`shortest_transfer`](DFA/Transfer.lean#L339) |
| Lemma 2.3 | Simultaneous choices | Averages [`covers`](DFA/Averages.lean#L299) · LocalMoves [`descent`](DFA/LocalMoves.lean#L137) |
| Lemma 2.4 | Entry and local moves of the stopped walk | StoppedWalk [`enters`](DFA/StoppedWalk.lean#L321), [`local_lower`](DFA/StoppedWalk.lean#L351) |
| Lemma 2.5 | A common list of local moves | StoppedWalk [`local_lists`](DFA/StoppedWalk.lean#L440) |
| Lemma 2.6 | Halving the width | LocalMoves [`contract`](DFA/LocalMoves.lean#L19), [`alphabet`](DFA/LocalMoves.lean#L77) |
| Lemma 2.7 | Entry into closed components | LocalMoves [`enter_all`](DFA/LocalMoves.lean#L285) |
| Lemma 2.8 | A pair in a closed component | Regularizer [`pair_never_merges`](DFA/Regularizer.lean#L73), [`pair_regularizes`](DFA/Regularizer.lean#L82) |
| Lemma 2.10 | Restriction to a small image | SmallImage [`wordRank_factor`](DFA/SmallImage.lean#L22), [`TransformationLaw.small_image`](DFA/SmallImage.lean#L34), [`two_letter_images`](DFA/SmallImage.lean#L57) |
| Lemma 3.1 | Consecutive generators for the difference group | Differences [`diff_min`](DFA/Differences.lean#L234), [`diff_normal`](DFA/Differences.lean#L259) · Preparation [`window_generates`](DFA/Preparation.lean#L144) |
| Lemma 3.2 | Escaping a subgroup by conjugation | Mixing [`short_shift`](DFA/Mixing.lean#L427) · Isolation [`escape`](DFA/Isolation.lean#L403) |
| Lemma 3.3 | Normal replacement | Differences [`normal_replacement`](DFA/Differences.lean#L345), [`quotient_replacement`](DFA/Differences.lean#L409) |
| Lemma 3.4 | Period of a simple quotient | Phases [`independent_quotients`](DFA/Phases.lean#L17), [`kernel_bound`](DFA/Phases.lean#L35), [`return_iff`](DFA/Phases.lean#L68), [`phase_return`](DFA/Phases.lean#L110) |
| Lemma 3.5 | Removing small prime factors | Preparation [`preparation`](DFA/Preparation.lean#L321), [`prepare_preserves`](DFA/Preparation.lean#L233), [`strip_prime`](DFA/Preparation.lean#L310), [`prep_cost`](DFA/Preparation.lean#L363) |
| Lemma 3.6 | Inner action after one period | Phases [`inner_return`](DFA/Phases.lean#L171), [`faithful_conjugation`](DFA/Phases.lean#L147) |
| Lemma 3.7 | One comparison for all abelian images | Abelian [`abelian_pair`](DFA/Abelian.lean#L472) |
| Proposition 4.1 | Cost of a nonabelian comparison | GroupInputs [`natural_mask`](DFA/GroupInputs.lean#L119) · Comparison [`comparison`](DFA/Comparison.lean#L187) · Comparisons [`uniform_both`](DFA/Comparisons.lean#L211) |
| Proposition 4.2 | Time to clear an action | Descent [`strong_actions`](DFA/Descent.lean#L167), [`strong_vanish`](DFA/Descent.lean#L194), [`jointly_faithful`](DFA/Descent.lean#L44) · Automorphisms [`order_steps`](DFA/Automorphisms.lean#L99) |
| Lemma 4.3 | Waiting times for composition factors | Stages [`wait_simple`](DFA/Stages.lean#L337) |
| Lemma 4.4 | Solvable images in one stage | Calendar [`SolvableStep.next`](DFA/Calendar.lean#L38), [`solvable_rounds`](DFA/Calendar.lean#L82), [`solvable_budget`](DFA/Calendar.lean#L91) |
| Lemma 4.5 | Action on the socle | Socle [`Component.simple`](DFA/Socle.lean#L215), [`piece_count`](DFA/Socle.lean#L324) |
| Lemma 5.1 | Products of simple groups | Products [`product_diameter`](DFA/Products.lean#L373) · NaturalProducts [`natural_marking`](DFA/NaturalProducts.lean#L557) |
| Lemma 5.2 | Consecutive choices | Reachability [`all_values`](DFA/Reachability.lean#L369) |
| Lemma 5.3 | Positive random words | Mixing [`positive_walk`](DFA/Mixing.lean#L617) |
| Lemma 5.4 | Merging positive inverse candidates | PositiveInverse [`merge_correct`](DFA/PositiveInverse.lean#L178), [`merge_cost`](DFA/PositiveInverse.lean#L186), [`merge_uniform`](DFA/PositiveInverse.lean#L222) |
| Lemma 5.5 | Exact positive length | PositiveInverse [`two_sizes`](DFA/PositiveInverse.lean#L339), [`prescribed`](DFA/PositiveInverse.lean#L368), [`exact_length`](DFA/PositiveInverse.lean#L424) |
| Lemma 6.1 | Lookup on separated labels | NaturalRead [`table`](DFA/NaturalRead.lean#L400), [`read_label`](DFA/NaturalRead.lean#L523) |
| Lemma 6.2 | Reading an even conjugator | NaturalRead [`point_read`](DFA/NaturalRead.lean#L539), [`rank_read`](DFA/NaturalRead.lean#L597), [`natural_read`](DFA/NaturalRead.lean#L679) |
| Proposition 6.3 | A mixed identity with small supports | NaturalMixed [`power_slots`](DFA/NaturalMixed.lean#L158), [`natural_mixed`](DFA/NaturalMixed.lean#L202) |
| Lemma 6.4 | A conditional cycle in prescribed positions | NaturalProducts [`local_word`](DFA/NaturalProducts.lean#L702), [`conditional_cycle`](DFA/NaturalProducts.lean#L836) |
| Lemma 7.1 | A common list containing all 3-cycles | Sampling [`Sampler.enlarge`](DFA/Sampling.lean#L158), [`triple_hit`](DFA/Sampling.lean#L360) |
| Lemma 7.2 | Randomization by nontrivial errors | Circuits [`err_diameter`](DFA/Circuits.lean#L56) |
| Lemma 7.3 | An exact value when all errors vanish | Circuits [`detector`](DFA/Circuits.lean#L91) · Tests [`power_condition`](DFA/Tests.lean#L497) |
| Lemma 7.4 | Boolean evaluation in a candidate group | Circuits [`circuit`](DFA/Circuits.lean#L459), [`signed_bit`](DFA/Circuits.lean#L470) |
| Proposition 7.5 | Reading and selecting permutations | Labels [`natural_labels`](DFA/Labels.lean#L689) |
| Lemma 7.6 | Recognizing a single 3-cycle | Recognition [`recognize`](DFA/Recognition.lean#L268) |
| Lemma 7.7 | Reading point images from supports | Recognition [`acts_iff`](DFA/Recognition.lean#L452), [`valid_iff`](DFA/Recognition.lean#L476), [`any_point`](DFA/Recognition.lean#L496), [`action`](DFA/Recognition.lean#L491) |
| Lemma 7.8 | Positive inverses in the natural family | NaturalInverse [`natural_inverses`](DFA/NaturalInverse.lean#L59) |
| Proposition 8.1 | Conditional values and positive inverses | OpenDictionary [`Context.gate`](DFA/OpenDictionary.lean#L209) · BoundedInverse [`open_inverse`](DFA/BoundedInverse.lean#L413) |
| Lemma 8.2 | Representatives of the inputs | OpenDictionary [`sample`](DFA/OpenDictionary.lean#L40), [`Sample.truth`](DFA/OpenDictionary.lean#L118), [`Sample.cover`](DFA/OpenDictionary.lean#L166) |
| Lemma 8.3 | A nontrivial signal at every height | Isolation [`trees_chance`](DFA/Isolation.lean#L540) |
| Lemma 8.4 | Leaf words for an equality | Isolation [`equality_leaves`](DFA/Isolation.lean#L87) |
| Lemma 8.5 | Switching a prescribed tree | Circuits [`shared_tests`](DFA/Circuits.lean#L409) · Isolation [`ready_circuit`](DFA/Isolation.lean#L155), [`conditional_tower`](DFA/Isolation.lean#L565) |
| Lemma 8.6 | Covering a target by trial products | Isolation [`chosen_seeds`](DFA/Isolation.lean#L671) |
| Corollary 8.7 | First matching value | Coordinates [`Context.first`](DFA/Coordinates.lean#L114) |
| Corollary 8.8 | Conjugator recovery | BoundedInverse [`Context.recover`](DFA/BoundedInverse.lean#L201) |
| Lemma 8.9 | A common inverse template | BoundedInverse [`Context.recipe`](DFA/BoundedInverse.lean#L264) |
| Proposition 9.1 | Undoing the preceding mark | Signatures [`opposite_form`](DFA/Signatures.lean#L78), [`first_mark`](DFA/Signatures.lean#L83) · Sheets [`mark_known`](DFA/Sheets.lean#L325), [`mark_done`](DFA/Sheets.lean#L332) · Apply the reading bounds of Propositions 9.9 and 9.10 |
| Lemma 9.2 | Recognizing a generating window | GroupInputs [`natural_book`](DFA/GroupInputs.lean#L87) · Signatures [`sign_test`](DFA/Signatures.lean#L371), [`same_signature`](DFA/Signatures.lean#L382) · Coordinates [`diagram_iso`](DFA/Coordinates.lean#L27), [`pattern_eq`](DFA/Coordinates.lean#L62) |
| Lemma 9.3 | Detecting a return | SimpleRounds [`project_distinct`](DFA/SimpleRounds.lean#L72) · Signatures [`key_iff`](DFA/Signatures.lean#L502), [`canonical`](DFA/Signatures.lean#L525) · Windows [`key_iff`](DFA/Windows.lean#L211), [`normalize`](DFA/Windows.lean#L231) |
| Lemma 9.4 | Recovering the return element and the entries | WindowSelection [`anchor_return`](DFA/WindowSelection.lean#L282), [`chosen_turn`](DFA/WindowSelection.lean#L298), [`from_next`](DFA/WindowSelection.lean#L324), [`chosen_letter`](DFA/WindowSelection.lean#L336) · Windows [`Context.read`](DFA/Windows.lean#L280) · WindowTests [`public_known`](DFA/WindowTests.lean#L327) |
| Lemma 9.5 | Concatenating schedules | Residues [`join`](DFA/Residues.lean#L97) · Signatures [`read_at`](DFA/Signatures.lean#L470) · Grid [`rotate_pow`](DFA/Grid.lean#L590), [`rotate_period`](DFA/Grid.lean#L598), [`Form.undo`](DFA/Grid.lean#L511) |
| Lemma 9.6 | Testing the period and phase | WindowSelection [`seat_gate`](DFA/WindowSelection.lean#L225) · Coordinates [`Context.least`](DFA/Coordinates.lean#L199) · WindowTests [`located`](DFA/WindowTests.lean#L85), [`test_focus`](DFA/WindowTests.lean#L408) |
| Lemma 9.7 | Conditional values in the fixed model | Grid [`natural_test`](DFA/Grid.lean#L365), [`circuit`](DFA/Grid.lean#L254), [`Gate.apply`](DFA/Grid.lean#L274) |
| Lemma 9.8 | Powers and individual factors | NaturalMixed [`natural_power`](DFA/NaturalMixed.lean#L309), [`spell_slots`](DFA/NaturalMixed.lean#L409) |
| Proposition 9.9 | Reading a natural request | WindowSelection [`local_inputs`](DFA/WindowSelection.lean#L353), [`upper_local`](DFA/WindowSelection.lean#L405) · Grid [`Term.cost`](DFA/Grid.lean#L424) · Signatures [`form_cost`](DFA/Signatures.lean#L61) |
| Proposition 9.10 | Reading a bounded request | WindowTests [`public_known`](DFA/WindowTests.lean#L327), [`test_focus`](DFA/WindowTests.lean#L408), [`read_target`](DFA/WindowTests.lean#L455) |
| Lemma 10.1 | A shallow tree of periods | Periods [`narrow_tree`](DFA/Periods.lean#L352), [`narrowWidth`](DFA/Periods.lean#L198) |
| Lemma 10.2 | A leaf from frequent primes | Splitting [`low_leaf`](DFA/Splitting.lean#L686), [`low_recurs`](DFA/Splitting.lean#L689), [`other_avoids`](DFA/Splitting.lean#L695), [`nth_upper`](DFA/Splitting.lean#L633) · Periods [`multiples_narrow`](DFA/Periods.lean#L243) |
| Lemma 10.3 | A balanced split by quadratic residues | Splitting [`random_cut`](DFA/Splitting.lean#L372), [`blocker_bounds`](DFA/Splitting.lean#L265), [`balanced`](DFA/Splitting.lean#L204) |
| Lemma 10.4 | Offsets realizing the split | Periods [`adjusted_includes`](DFA/Periods.lean#L158), [`adjusted_excludes`](DFA/Periods.lean#L177), [`adjusted_narrow`](DFA/Periods.lean#L227) |
| Proposition 11.1 | One schedule for a leaf | LocalSignals [`flat_leaf`](DFA/LocalSignals.lean#L251), [`literal_leaves`](DFA/LocalSignals.lean#L268) · Comparison [`leaves`](DFA/Comparison.lean#L72) · PositiveInverse [`exact_length`](DFA/PositiveInverse.lean#L424) |
| Lemma 12.1 | Gap values independent of the repeated tuple | Residues [`universal_gaps`](DFA/Residues.lean#L23) |
| Lemma 12.2 | A root for repeated rows | RowControl [`row_power`](DFA/RowControl.lean#L433), [`shortRoot_eq`](DFA/RowControl.lean#L478) · Requests [`shared_root`](DFA/Requests.lean#L65) |
| Proposition 12.3 | Gap requests for periods with a zero residue | Residues [`plug`](DFA/Residues.lean#L56) · Requests [`left_child`](DFA/Requests.lean#L84), [`left_tasks`](DFA/Requests.lean#L147) · Sheets [`left_tasks`](DFA/Sheets.lean#L51) |
| Proposition 13.1 | Row requests for periods without a zero residue | RowLayout [`avoiding_rows`](DFA/RowLayout.lean#L656), [`avoiding_control`](DFA/RowLayout.lean#L630) · Rows [`See.right`](DFA/Rows.lean#L215) · Requests [`right_tasks`](DFA/Requests.lean#L162) · Sheets [`right_tasks`](DFA/Sheets.lean#L66) |
| Lemma 13.2 | Isolating a 3-cycle | Tests [`deterministic_gate`](DFA/Tests.lean#L147) · Columns [`named_slot`](DFA/Columns.lean#L178) · RowLayout [`Offered.name`](DFA/RowLayout.lean#L58) |
| Lemma 13.3 | Positive block inverses | RowControl [`trial_correct`](DFA/RowControl.lean#L32), [`coordinate_inverses`](DFA/RowControl.lean#L59) · RowLayout [`Offered.inverses`](DFA/RowLayout.lean#L164) |
| Lemma 13.4 | Testing a singleton | RowControl [`identify`](DFA/RowControl.lean#L141) · Avoidance [`Context.isolate`](DFA/Avoidance.lean#L151) |
| Lemma 14.1 | One schedule for both children | Requests [`combine`](DFA/Requests.lean#L263), [`merge`](DFA/Requests.lean#L296) · Sheets [`combine`](DFA/Sheets.lean#L93), [`merge`](DFA/Sheets.lean#L125) |
| Lemma 14.2 | Duration of a period tree | Requests [`assemble`](DFA/Requests.lean#L324), [`one_mask`](DFA/Requests.lean#L339) · Sheets [`assemble`](DFA/Sheets.lean#L154), [`one_mask`](DFA/Sheets.lean#L179), [`split_bound`](DFA/Sheets.lean#L253) · RowCosts [`upper_rows`](DFA/RowCosts.lean#L86) · Rows [`row_price`](DFA/Rows.lean#L243) |
| Theorem 15.1 | One computable sequence of witnesses | Search [`worst_value`](DFA/Search.lean#L153) · Inversion [`pair_valid`](DFA/Inversion.lean#L248), [`bounds`](DFA/Inversion.lean#L274) · Paper [`family_bound`](DFA/Paper.lean#L72), [`family_superpolylog`](DFA/Paper.lean#L81) |
| Theorem 15.2 | Ranks of all short words | Paper [`short_word_ranks`](DFA/Paper.lean#L92) · SmallImage [`fixed_budget`](DFA/SmallImage.lean#L112), [`fits`](DFA/SmallImage.lean#L145), [`SharpInput.large_images`](DFA/SmallImage.lean#L200) |
| Proposition 15.3 | The logarithmic endpoint | PrefixImages [`prefix_rank_bound`](DFA/PrefixImages.lean#L147), [`prefix_rank_log`](DFA/PrefixImages.lean#L158) |

[Summation](DFA/Summation.lean) `level_cost` and
[Calendar](DFA/Calendar.lean) `direct_cost` account for the successive
comparisons in Section 4.4. [SharpThree](DFA/SharpThree.lean)
`direct_agreement` gives the resulting identity. Lean uses inverse
permutations for right actions and allows natural degrees through
$2^{g+4}$, as explained in Section 15.4.

In Section 9 the paper states the first cancellation as Proposition 9.1.
In Lean, `opposite_form` and `mark_known` express the required suffix
as a request in the two families. Its signed length follows by applying
the general reading results in the last two rows for Section 9.
The lemmas `first_mark` and `mark_done` check cancellation once a schedule
realizes that request. For the shifts following Lemma 9.5, Lean treats
forward shifts and inverse shifts separately.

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

`DFA.pair_shortest_transfer` proves the sharpened factor
$k^{460\lceil\log_2 k\rceil+126}$ by running the entry lemma on ordered pairs.
The earlier numerical statement remains available as `DFA.shortest_transfer`.
Both results give the two-sided comparison between the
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
