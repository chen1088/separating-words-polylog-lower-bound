# Lean verification of revision 2

[Paper](../A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.pdf) · [Proof guide](PROOF.md) · [Group data](AXIOMS.md) · [Verification transcript](verification.txt) · [Finite checks](verification/README.md)

The main declaration is [`separation_bound`](DFA/LogPaper.lean#L50) in the namespace `DFA.Revision.Paper`. Given [`h : DFA.Verification.Tables`](DFA/OrderLists.lean#L67-L71), it gives an absolute $c>0$ and, for every sufficiently large $n$, two distinct binary words of length exactly $n$ with equal letter counts. Every complete DFA separating them has at least

$$
\exp\!\left(c(\log n\,\log\log n)^{1/3}\right)
$$

states. **One pair works simultaneously for all separators.** Acceptance is Mathlib's `A.accepts` for `A : DFA Bool σ`, where the finite type `σ` can be in any universe.

**Scope.** `Tables` specifies classification, order, outer automorphism and realization data for nonabelian finite simple groups. It is an explicit hypothesis. The project does not prove this classification input or introduce it as an axiom. The formal proof derives the primitive composition length estimate and replaces the earlier two-class argument by a proof using finite averages. The [proof guide](PROOF.md) explains other differences from the mathematical manuscript. The paper and the translation of the classification data still need independent review.

## Main declarations

The first column uses the numbering of the [Revision 2 TeX](../A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.tex). The finite comparisons and the two balancing arguments are independent of all group classification data.

| Result | Where to read it | What the statement gives |
| --- | --- | --- |
| Theorem 1.1 | [`separation_bound`](DFA/LogPaper.lean#L50) and [`extrema`](DFA/LogResults.lean#L27) | Balanced witnesses and a lower bound for both the exact and at-most length conventions. |
| Computable witnesses | [`family_bound` and `superpolylog`](DFA/LogPaper.lean#L59-L77) | The same finite search works for every fixed real power of $\log n$. No efficiency claim is made. |
| Theorem 1.2, finite part | [Exact minima and comparison](DFA/IdentityDegrees.lean), [integer transfer](DFA/Transfer.lean#L314), [balancing for maps](DFA/Inversion.lean#L165) | For $k\ge2$ the transfer costs at most $k^{460\lceil\log_2 k\rceil+126}$. Balancing costs a factor of two in each monoid. |
| Theorem 1.2, asymptotic part | [`identity_lengths` and `balanced_identities`](DFA/LogPaper.lean#L31-L44) | Log length $O((\log k)^3/\log\log k)$ for permutations and maps. The witness pair agrees from every start on every machine with at most $k$ states. |
| Theorem 15.1 | [`Rank.comparison`](DFA/RankComparison.lean#L71), [`Rank.upto_rank`](DFA/RankExtrema.lean#L101) | Both finite inequalities, the balanced lower comparison, and equivalence of the two conventions for the length of the rank witness. |
| Corollary 15.2 | [`rank_uniform`](DFA/LogResults.lean#L38), [`rank_fraction`](DFA/LogPaper.lean#L79) | The bound at the real scale $w=n/2^d$ holds for all words of length at most $d$ and every separator at once. |
| Tips and endpoint | [`tips`](DFA/LogResults.lean#L52), [`Rank.endpoint`](DFA/CoveredRank.lean#L73) | The tips bound assumes every 1-transition lands at a tip. The unconditional endpoint supplies rank at most two at $d=\lfloor\log_2 n\rfloor$ for $n\ge2$. |
| Theorem A.1 | [`transitive_diameter`](DFA/LogDiameter.lean#L75) and [`alternating_diameter`](DFA/LogDiameter.lean#L58) | For degree $n\ge5$ a word in the generating set and its inverses has length at most $\exp(C(\log n)^3/\log\log n)$. These statements need only `Coverage`, which follows from `Tables`. |

## Using the state bound

Here is how to recover the statement for transition tables without choosing an accepting set in advance. Fix any start state and accept just the endpoint of the first word. If the two endpoints differ, this DFA separates the pair, contradicting the strict size bound. The same words work for every table and every start.

Save this example as `Use.lean` in this directory and run `lake env lean Use.lean` after the [build](#reproduce-the-verification).

```lean
import DFA
open Real

example (h : DFA.Verification.Tables) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b, x.count b = y.count b) ∧
      ∀ (σ : Type) [Fintype σ] (step : σ → Bool → σ) (s : σ),
        (Fintype.card σ : ℝ) < exp (c * (log n * log (log n))^(1/3 : ℝ)) →
        x.foldl step s = y.foldl step s := by
  obtain ⟨c, pos, N, pairs⟩ := DFA.Revision.Paper.separation_bound.{0} h
  refine ⟨c, pos, N, ?_⟩
  intro n hn
  obtain ⟨x, y, ne, lx, ly, counts, bound⟩ := pairs n hn
  refine ⟨x, y, ne, lx, ly, counts, ?_⟩
  intro σ fin step s small
  let A : DFA Bool σ := { step, start := s, accept := {x.foldl step s} }
  have same : x ∈ A.accepts ↔ y ∈ A.accepts := by
    by_contra separates
    exact (not_le_of_gt small) (bound σ A separates)
  have eq : y.foldl step s = x.foldl step s := same.mp rfl
  exact eq.symm
```

## Reproduce the verification

Run the archived Python checks on Linux or in WSL. The saved digest uses case-sensitive filename order. Native Windows Python orders some Lean filenames differently.

The [recorded run](verification.txt) rebuilt 385 project modules and replayed 63,068 declarations beyond `Init.Prelude`, including 8,295 project theorems. All five mathematical dependency checks passed. The only foundational axioms reported for the project were `propext`, `Classical.choice` and `Quot.sound`. The explicit hypothesis `Tables` appears in the type of the state bound.

Lean 4.19.0 and Mathlib v4.19.0 are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Use Git, Lake and Python 3.10 or later. Run these commands in `rev2/lean`.

```sh
python3 verify.py
```

This quick check uses Python alone. It compares the saved transcript with the source digest, imported modules, selected declarations, hypotheses, dependency checks and kernel replay counts. It does not execute Lean. For an independent rebuild, use the following commands.

```sh
lake exe cache get
lake build DFA
lake env python3 rebuild.py > /tmp/dfa-revision-2.txt
python3 verify.py /tmp/dfa-revision-2.txt
```

If the cache is unavailable, `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build DFA` builds the dependencies from source. With the pinned dependencies already built, the last two commands suffice. To compile independent modules concurrently, set `DFA_JOBS=2` or another positive worker count. Check the return status of the rebuild before using its transcript.

* [`rebuild.py`](rebuild.py) checks that `DFA.lean` imports every project module directly or indirectly. It excludes existing DFA builds from the search path and compiles into a fresh temporary directory. It disables implicit variables and treats warnings as errors.
* [`Audit.lean`](Audit.lean) prints the definitions, types and axiom dependencies of 154 selected results. It also checks direct reformulations of the bounds on states, lengths and ranks. Run `lake env lean Audit.lean` to inspect them separately.
* [`Replay.lean`](Replay.lean) selects declarations by defining module, including private theorems. It checks the dependencies of every logical declaration, rejects additional axioms and unsafe proof dependencies, and replays the proofs in Lean's kernel starting from `Init.Prelude`. Separate checks track the group assumptions actually used by the new proofs.
* [`verification.txt`](verification.txt) records the run. Independent builds can vary in the order of parallel jobs. The digest covers all project Lean files, both audit programs, both Python scripts and the pinned build configuration.

## Earlier cube-root manuscript

The [annotated version 2 reader](../humanization/README.md) preserves its original theorem numbering, examples and comments. The following notes and table belong to the [earlier manuscript](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex). Its [original Lean snapshot](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/lean) remains in Git history. The current code retains `DFA.Cubic.Inputs` for compatibility and shares some newer proofs with that older interface.

### How the earlier formal proof relates to its article

* **Words and tables.** The paper writes actions on the right. The Lean development uses inverse permutations when converting right actions to group homomorphisms. The transfer uses the projection to the first coordinate of a pair of runs. Its word has length at most $k^{460\lceil\log_2 k\rceil+124}$. Encoding and padding give the extra two powers of $k$. The larger, older numerical estimate remains as `shortest_transfer`.
* **Primitive actions.** The article uses Maróti's theorem for the primitive alternatives. The [formal argument](DFA/PrimitiveCheck.lean) derives alternatives from the simple degree estimate and actions on the socle. It scales the bit parameter by 16. The [final calculation](DFA/ScaledCalendar.lean) charges the factor $16^3$ in the constant.
* **Cost of the comparisons.** The bounded family may use the order cutoff $2^{64(r+1)+g^2}$ in [Stages](DFA/Stages.lean#L182). [Counting](DFA/Counting.lean) treats carry propagation in the point labels. [LinearSignal](DFA/LinearSignal.lean) constructs the two-component signal used for a Boolean operation of bounded cost. [OrderLists](DFA/OrderLists.lean) enumerates at most $64(2^r+1)(b+1)(b+3)$ possibilities for the order of a simple factor. Its final bound is weakened to a power of two on the range used by the construction.
* **Schedules.** In Section 9 the formal statements separate the suffix request from the cancellation once a schedule supplies it. [Segments](DFA/Segments.lean) allows a separate auxiliary progression for each avoiding period, where the paper can reuse one progression for a prime. Each progression still needs only three colors. The formal proof keeps the number of segments polynomial and charges their length in [Signatures](DFA/Signatures.lean), including in the bounded family.
* **Summation.** [`direct_cost`](DFA/Calendar.lean#L237) charges the full sequence of comparisons. [`scaled_input`](DFA/ScaledCalendar.lean#L65) uses $256(16r)$ stages at the scaled degree and gives `SharpInput 3`. This is a bound on logarithmic length. The two losses after the permutation estimate are the explicit transfer factor and a factor two for balancing.
* **Diameter.** The key steps are the [fixed-radius list](DFA/CubicList.lean), [eight common letters](DFA/CubicAverage.lean), [single-orbit correction](DFA/CubicCorrection.lean), [combination by commutators](DFA/CubicMerge.lean) and [cost of a phase](DFA/CubicPhases.lean). The transitive estimate is proved through a product of smaller alternating diameters. The formal component count $2\lfloor\log_2 r\rfloor$ in the quotient argument suffices where the paper gives $\log_2 r$.
* **Quantifiers.** The integer version `short_word_ranks` uses the cutoff $a\lfloor(\log_2 n)/(a+2)\rfloor$. [Fractions](DFA/Fractions.lean) proves that this covers any fixed real fraction below one for large $n$. The theorem about tips of 0-pan automata is a direct application of the rank statement to the letter 1 under the stated transition convention.

## Guide to the proof

This table follows the **earlier cube-root article** used by the annotated reader. For the current results, use the [revision 2 proof guide](PROOF.md). Links point to the declarations that prove a statement, a component, or the version used by the formal argument. The scope notes above explain changes in constants and intermediate formulations. Each link is checked against its source line when generating the version 2 reader. Appendices A through F have their own entries.

| Result | Title | Lean declarations |
| --- | --- | --- |
| Theorem 1.1 | Separation at every sufficiently large length | [`separation_bound`](DFA/CubicPaper.lean#L79) · [`superpolylog`](DFA/CubicPaper.lean#L104) |
| Theorem 1.2 | Transfer and positive identities | [`pair_shortest_transfer`](DFA/Transfer.lean#L314) · [`identity_lengths`](DFA/CubicPaper.lean#L60) · [`balanced_identities`](DFA/CubicPaper.lean#L66) · [`permutation_bound`](DFA/CubicPaper.lean#L51) · [`scaled_input`](DFA/ScaledCalendar.lean#L65) |
| Lemma 1.3 | Separation threshold and balancing | [`law_iff_automata`](DFA/Automata.lean#L45) · [`exact_extremum`](DFA/Automata.lean#L89) · [`price_iff`](DFA/Search.lean#L90) · [`separation_threshold`](DFA/Transfer.lean#L425) · [`balanced`](DFA/Inversion.lean#L165) · [`balanced_half`](DFA/Inversion.lean#L186) |
| Theorem 2.1 | A common return word | [`pair_bound`](DFA/Transfer.lean#L85) · [`universal_regularizer`](DFA/Transfer.lean#L96) |
| Corollary 2.2 | Transfer of permutation identities | [`pair_shortest_transfer`](DFA/Transfer.lean#L314) · [`shortest_transfer`](DFA/Transfer.lean#L339) |
| Lemma 2.3 | Simultaneous choices | [`covers`](DFA/Averages.lean#L299) · [`descent`](DFA/LocalMoves.lean#L137) |
| Lemma 2.4 | Entry and local moves of the stopped walk | [`enters`](DFA/StoppedWalk.lean#L321) · [`local_lower`](DFA/StoppedWalk.lean#L351) |
| Lemma 2.5 | A common list of local moves | [`local_lists`](DFA/StoppedWalk.lean#L440) |
| Lemma 2.6 | Halving the width | [`contract`](DFA/LocalMoves.lean#L19) · [`alphabet`](DFA/LocalMoves.lean#L77) |
| Lemma 2.7 | Entry into closed components | [`enter_all`](DFA/LocalMoves.lean#L285) |
| Lemma 2.8 | A pair in a closed component | [`pair_never_merges`](DFA/Regularizer.lean#L73) · [`pair_regularizes`](DFA/Regularizer.lean#L82) |
| Lemma 2.10 | Restriction to a small image | [`wordRank_factor`](DFA/SmallImage.lean#L22) · [`TransformationLaw.small_image`](DFA/SmallImage.lean#L34) · [`two_letter_images`](DFA/SmallImage.lean#L57) |
| Lemma 3.1 | Consecutive generators for the difference group | [`diff_min`](DFA/Differences.lean#L234) · [`diff_normal`](DFA/Differences.lean#L259) · [`window_generates`](DFA/Preparation.lean#L144) |
| Lemma 3.2 | Escaping a subgroup by conjugation | [`short_shift`](DFA/Mixing.lean#L427) · [`escape`](DFA/Isolation.lean#L403) |
| Lemma 3.3 | Normal replacement | [`normal_replacement`](DFA/Differences.lean#L345) · [`quotient_replacement`](DFA/Differences.lean#L409) |
| Lemma 3.4 | Period of a simple quotient | [`independent_quotients`](DFA/Phases.lean#L17) · [`kernel_bound`](DFA/Phases.lean#L35) · [`return_iff`](DFA/Phases.lean#L68) · [`phase_return`](DFA/Phases.lean#L110) |
| Lemma 3.5 | Removing small prime factors | [`preparation`](DFA/Preparation.lean#L321) · [`prepare_preserves`](DFA/Preparation.lean#L233) · [`strip_prime`](DFA/Preparation.lean#L310) · [`prep_cost`](DFA/Preparation.lean#L364) |
| Lemma 3.6 | Inner action after one period | [`inner_return`](DFA/Phases.lean#L171) · [`faithful_conjugation`](DFA/Phases.lean#L147) |
| Lemma 3.7 | One comparison for all abelian images | [`abelian_pair`](DFA/Abelian.lean#L472) |
| Proposition 4.1 | Cost of a nonabelian comparison | [`natural_mask`](DFA/GroupInputs.lean#L119) · [`comparison`](DFA/Comparison.lean#L186) · [`uniform_both`](DFA/Comparisons.lean#L244) · [`direct_cost`](DFA/Calendar.lean#L237) |
| Proposition 4.2 | Time to clear an action | [`actions`](DFA/PrimitiveCheck.lean#L252) · [`moderate_steps`](DFA/PrimitiveCheck.lean#L234) · [`jointly_faithful`](DFA/Descent.lean#L44) · [`order_steps`](DFA/Automorphisms.lean#L99) · [`scaled_agreement`](DFA/ScaledCalendar.lean#L40) |
| Lemma 4.3 | Waiting times for composition factors | [`finite_factors`](DFA/Automorphisms.lean#L44) · [`order_steps`](DFA/Automorphisms.lean#L99) · [`simple_steps`](DFA/Automorphisms.lean#L107) |
| Lemma 4.4 | Solvable images | [`SolvableStep.next`](DFA/Calendar.lean#L38) · [`solvable_rounds`](DFA/Calendar.lean#L101) · [`solvable_budget`](DFA/Calendar.lean#L116) |
| Lemma 4.5 | Action on the socle | [`Component.simple`](DFA/Socle.lean#L215) · [`piece_count`](DFA/Socle.lean#L324) · [`onPiece`](DFA/Socle.lean#L390) · [`jointly_faithful`](DFA/Descent.lean#L44) |
| Lemma 5.1 | Products of simple groups | [`product_diameter`](DFA/Products.lean#L373) · [`natural_marking`](DFA/NaturalProducts.lean#L557) |
| Lemma 5.2 | Consecutive choices | [`all_values`](DFA/Reachability.lean#L369) |
| Lemma 5.3 | Positive random words | [`positive_walk`](DFA/Mixing.lean#L617) |
| Lemma 5.4 | Merging positive inverse candidates | [`merge_correct`](DFA/PositiveInverse.lean#L178) · [`merge_cost`](DFA/PositiveInverse.lean#L186) · [`merge_uniform`](DFA/PositiveInverse.lean#L222) |
| Lemma 5.5 | Exact positive length | [`two_sizes`](DFA/PositiveInverse.lean#L339) · [`prescribed`](DFA/PositiveInverse.lean#L368) · [`exact_length`](DFA/PositiveInverse.lean#L424) |
| Lemma 6.1 | Lookup on separated labels | [`table`](DFA/NaturalRead.lean#L400) · [`read_label`](DFA/NaturalRead.lean#L523) |
| Lemma 6.2 | Reading an even conjugator | [`point_read`](DFA/NaturalRead.lean#L539) · [`rank_read`](DFA/NaturalRead.lean#L597) · [`natural_read`](DFA/NaturalRead.lean#L679) |
| Proposition 6.3 | A mixed identity with small supports | [`power_slots`](DFA/NaturalMixed.lean#L158) · [`natural_mixed`](DFA/NaturalMixed.lean#L202) |
| Lemma 6.4 | A conditional cycle in prescribed positions | [`local_word`](DFA/NaturalProducts.lean#L702) · [`conditional_cycle`](DFA/NaturalProducts.lean#L836) |
| Lemma 7.1 | A common list containing all 3-cycles | [`Sampler.enlarge`](DFA/Sampling.lean#L158) · [`triple_hit`](DFA/Sampling.lean#L360) · [`diameter_input`](DFA/CubicPaper.lean#L42) |
| Lemma 7.2 | Randomization by nontrivial errors | [`err_diameter`](DFA/Circuits.lean#L56) |
| Lemma 7.3 | An exact value when all errors vanish | [`detector`](DFA/Circuits.lean#L91) · [`power_condition`](DFA/Tests.lean#L497) |
| Lemma 7.4 | Boolean evaluation in a candidate group | [`circuit`](DFA/Circuits.lean#L459) · [`signed_bit`](DFA/Circuits.lean#L470) |
| Proposition 7.5 | Reading and selecting permutations | [`read_labels`](DFA/Labels.lean#L226) · [`Ready.labels`](DFA/Labels.lean#L365) · [`natural_labels`](DFA/Labels.lean#L605) |
| Lemma 7.6 | Recognizing a single 3-cycle | [`recognize`](DFA/Recognition.lean#L268) |
| Lemma 7.7 | Reading point images from supports | [`acts_iff`](DFA/Recognition.lean#L452) · [`valid_iff`](DFA/Recognition.lean#L476) · [`any_point`](DFA/Recognition.lean#L496) · [`action`](DFA/Recognition.lean#L491) |
| Lemma 7.8 | Constants prescribed by the degree | [`natural_labels`](DFA/Labels.lean#L605) · [`resolve`](DFA/Labels.lean#L549) · [`match_table`](DFA/Labels.lean#L499) · [`count`](DFA/Counting.lean#L177) |
| Lemma 7.9 | Positive inverses in the natural family | [`natural_inverses`](DFA/NaturalInverse.lean#L59) · [`natural_price`](DFA/NaturalInverse.lean#L181) · [`natural_generated`](DFA/NaturalInverse.lean#L345) |
| Proposition 8.1 | Conditional values and positive inverses | [`Context.gate`](DFA/OpenDictionary.lean#L209) · [`universal_gate`](DFA/LinearGate.lean#L83) · [`open_inverse`](DFA/BoundedInverse.lean#L370) |
| Lemma 8.2 | Representatives of the inputs | [`sample`](DFA/OpenDictionary.lean#L40) · [`Sample.truth`](DFA/OpenDictionary.lean#L118) · [`Sample.cover`](DFA/OpenDictionary.lean#L166) |
| Lemma 8.3 | Two conjugacy classes | [`Covers`](DFA/LinearSignal.lean#L19) · [`program`](DFA/LinearSignal.lean#L95) · [`gate_left`](DFA/LinearSignal.lean#L52) · [`gate_right`](DFA/LinearSignal.lean#L56) |
| Lemma 8.4 | Testing equalities with a proposed pair | [`test_pair`](DFA/LinearGate.lean#L32) · [`conditional`](DFA/LinearGate.lean#L60) · [`available`](DFA/LinearGate.lean#L17) · [`boolean`](DFA/LinearCircuit.lean#L196) |
| Corollary 8.5 | First matching value | [`Context.first`](DFA/Coordinates.lean#L114) |
| Corollary 8.6 | Conjugator recovery | [`Context.recover`](DFA/BoundedInverse.lean#L201) |
| Lemma 8.7 | A common inverse template | [`Context.recipe`](DFA/BoundedInverse.lean#L264) |
| Lemma 8.8 | The list of orders | [`OrderCoverage.orders`](DFA/OrderLists.lean#L51) · [`Limit.family`](DFA/OrderCodes.lean#L121) · [`Limit.alternating`](DFA/OrderCodes.lean#L109) · [`pool_size`](DFA/OrderLists.lean#L27) · [`order_count`](DFA/CubicPaper.lean#L29) |
| Proposition 9.1 | Undoing the preceding mark | [`opposite_form`](DFA/Signatures.lean#L77) · [`first_mark`](DFA/Signatures.lean#L82) · [`mark_known`](DFA/Sheets.lean#L269) · [`mark_done`](DFA/Sheets.lean#L276) |
| Lemma 9.2 | Recognizing a generating window | [`natural_book`](DFA/GroupInputs.lean#L87) · [`sign_test`](DFA/Signatures.lean#L370) · [`same_signature`](DFA/Signatures.lean#L381) · [`diagram_iso`](DFA/Coordinates.lean#L27) · [`pattern_eq`](DFA/Coordinates.lean#L62) |
| Lemma 9.3 | Detecting a return | [`project_distinct`](DFA/SimpleRounds.lean#L72) · [`key_iff`](DFA/Signatures.lean#L501) · [`canonical`](DFA/Signatures.lean#L524) · [`key_iff`](DFA/Windows.lean#L211) · [`normalize`](DFA/Windows.lean#L231) |
| Lemma 9.4 | Recovering the return element and the entries | [`anchor_return`](DFA/WindowSelection.lean#L282) · [`chosen_turn`](DFA/WindowSelection.lean#L298) · [`from_next`](DFA/WindowSelection.lean#L324) · [`chosen_letter`](DFA/WindowSelection.lean#L336) · [`Context.read`](DFA/Windows.lean#L280) · [`public_known`](DFA/WindowTests.lean#L327) |
| Lemma 9.5 | Concatenating schedules | [`join`](DFA/Residues.lean#L105) · [`read_at`](DFA/Signatures.lean#L469) · [`rotate_pow`](DFA/Grid.lean#L583) · [`rotate_period`](DFA/Grid.lean#L591) · [`Form.undo`](DFA/Grid.lean#L504) |
| Lemma 9.6 | Testing the period and phase | [`seat_gate`](DFA/WindowSelection.lean#L225) · [`Context.least`](DFA/Coordinates.lean#L199) · [`located`](DFA/WindowTests.lean#L85) · [`test_focus`](DFA/WindowTests.lean#L408) |
| Lemma 9.7 | Conditional values in the fixed model | [`natural_test`](DFA/Grid.lean#L358) · [`circuit`](DFA/Grid.lean#L247) · [`Gate.apply`](DFA/Grid.lean#L267) |
| Lemma 9.8 | Powers and individual factors | [`natural_power`](DFA/NaturalMixed.lean#L309) · [`spell_slots`](DFA/NaturalMixed.lean#L409) |
| Proposition 9.9 | Reading a natural request | [`local_inputs`](DFA/WindowSelection.lean#L353) · [`upper_local`](DFA/WindowSelection.lean#L405) · [`Term.cost`](DFA/Grid.lean#L417) · [`form_cost`](DFA/Signatures.lean#L60) |
| Proposition 9.10 | Reading a bounded request | [`public_known`](DFA/WindowTests.lean#L327) · [`test_focus`](DFA/WindowTests.lean#L408) · [`read_target`](DFA/WindowTests.lean#L455) |
| Lemma 10.1 | A shallow tree of periods | [`period_tree`](DFA/Splitting.lean#L211) · [`universal_tree`](DFA/Splitting.lean#L237) · [`contains_return`](DFA/Splitting.lean#L240) |
| Lemma 10.2 | A leaf from frequent powers | [`core_bound`](DFA/Frequent.lean#L35) · [`heavy_leaf`](DFA/Splitting.lean#L77) · [`heavy_returns`](DFA/Splitting.lean#L80) · [`other_avoids`](DFA/Splitting.lean#L87) · [`nth_upper`](DFA/Splitting.lean#L46) |
| Lemma 10.3 | Choosing the excluded primes | [`thin`](DFA/SingleCut.lean#L72) · [`single_cut`](DFA/SingleCut.lean#L89) |
| Lemma 10.4 | Offsets realizing the split | [`offsets_short`](DFA/Offsets.lean#L56) · [`offsets_return`](DFA/Offsets.lean#L80) · [`offsets_miss`](DFA/Offsets.lean#L124) |
| Corollary 10.5 | Additional arithmetic progressions | [`progression_short`](DFA/Auxiliary.lean#L24) · [`progression_returns`](DFA/Auxiliary.lean#L38) · [`cut_aux`](DFA/Auxiliary.lean#L77) · [`heavy_aux`](DFA/Auxiliary.lean#L85) |
| Proposition 11.1 | One schedule for a leaf | [`flat_leaf`](DFA/LocalSignals.lean#L251) · [`literal_leaves`](DFA/LocalSignals.lean#L268) · [`leaves`](DFA/Comparison.lean#L72) · [`exact_length`](DFA/PositiveInverse.lean#L424) · [`open_inverse`](DFA/BoundedInverse.lean#L370) |
| Lemma 12.1 | Gap values independent of the repeated tuple | [`universal_gaps`](DFA/Residues.lean#L31) |
| Lemma 12.2 | A root for repeated rows | [`row_power`](DFA/RowControl.lean#L433) · [`shortRoot_eq`](DFA/RowControl.lean#L478) · [`shared_root`](DFA/SegmentControl.lean#L17) |
| Proposition 12.3 | Gap requests for periods with a zero residue | [`plug`](DFA/Residues.lean#L64) · [`left_segment`](DFA/SegmentControl.lean#L49) · [`left_child`](DFA/SegmentControl.lean#L67) · [`left_tasks`](DFA/Requests.lean#L95) |
| Proposition 13.1 | Row requests for periods without a zero residue | [`avoiding_rows`](DFA/RowLayout.lean#L656) · [`control`](DFA/ColorRows.lean#L113) · [`right_child`](DFA/SegmentControl.lean#L88) · [`right_tasks`](DFA/Requests.lean#L114) |
| Lemma 13.2 | Isolating a 3-cycle | [`deterministic_gate`](DFA/Tests.lean#L147) · [`named_slot`](DFA/Columns.lean#L178) · [`Offered.name`](DFA/RowLayout.lean#L58) |
| Lemma 13.3 | Three sets of coordinates | [`paint`](DFA/ColorMotion.lean#L52) · [`first`](DFA/ColorMotion.lean#L132) · [`sound`](DFA/ColorMotion.lean#L173) · [`colored`](DFA/ColorCost.lean#L119) |
| Lemma 13.4 | Positive block inverses | [`three`](DFA/ColorCost.lean#L155) · [`color_inverses`](DFA/ColorCost.lean#L22) · [`solve`](DFA/ColorCost.lean#L173) · [`plan`](DFA/ColorRows.lean#L86) |
| Lemma 13.5 | Testing a singleton | [`identify`](DFA/RowControl.lean#L141) · [`Context.isolate`](DFA/Avoidance.lean#L151) · [`examines`](DFA/ColorCost.lean#L110) |
| Lemma 14.1 | One schedule for both children | [`Fork.layout`](DFA/Segments.lean#L23) · [`left_child`](DFA/SegmentControl.lean#L67) · [`right_child`](DFA/SegmentControl.lean#L88) · [`combine`](DFA/Requests.lean#L220) · [`merge`](DFA/Requests.lean#L253) |
| Lemma 14.2 | Duration of a period tree | [`assemble`](DFA/Requests.lean#L288) · [`one_mask`](DFA/Requests.lean#L303) · [`total_price`](DFA/Signatures.lean#L22) · [`schedule`](DFA/Signatures.lean#L27) · [`price_bound`](DFA/Comparison.lean#L175) |
| Theorem 15.1 | One computable sequence of witnesses | [`worst_value`](DFA/Search.lean#L153) · [`pair_valid`](DFA/Inversion.lean#L229) · [`bounds`](DFA/Inversion.lean#L255) · [`family_bound`](DFA/CubicPaper.lean#L90) · [`family_superpolylog`](DFA/CubicPaper.lean#L99) |
| Theorem 15.2 | Ranks of all short words | [`short_word_ranks`](DFA/CubicPaper.lean#L110) · [`rank_fraction`](DFA/Fractions.lean#L37) · [`fixed_budget`](DFA/SmallImage.lean#L112) · [`fits`](DFA/SmallImage.lean#L145) · [`SharpInput.large_images`](DFA/SmallImage.lean#L199) |
| Proposition 15.3 | The logarithmic endpoint | [`prefix_rank_bound`](DFA/PrefixImages.lean#L147) · [`prefix_rank_log`](DFA/PrefixImages.lean#L158) |
| Theorem A.1 | Diameter bound | [`transitive_groups`](DFA/CubicPaper.lean#L37) · [`alternating`](DFA/CubicPaper.lean#L31) · [`worst_cubic`](DFA/CubicDiameter.lean#L102) · [`charge_product`](DFA/CubicDiameter.lean#L24) |
| Lemma B.1 | Powers of one simple group | [`nonabelian_power`](DFA/PowerDiameter.lean#L136) · [`comm_power`](DFA/PowerDiameter.lean#L190) · [`simple_charge`](DFA/CubicLength.lean#L86) |
| Proposition B.2 | Transitive diameter | [`transitive`](DFA/CubicTransitive.lean#L142) · [`price_transitive`](DFA/CubicTransitive.lean#L114) · [`price_primitive`](DFA/CubicTransitive.lean#L58) · [`series_charge`](DFA/CubicLength.lean#L95) |
| Lemma C.1 | An alternating section of a linear group | [`section_size`](DFA/AffineSize.lean#L116) · [`log_order`](DFA/AffineSize.lean#L99) · [`card_linear`](DFA/AffineAction.lean#L25) |
| Proposition C.2 | Transitive kernel | [`alternating_quotients`](DFA/RankQuotient.lean#L53) · [`shrink`](DFA/QuotientBlocks.lean#L112) · [`one_factor`](DFA/FactorKernel.lean#L60) · [`affine_bound`](DFA/AffineAction.lean#L50) · [`reduced_bound`](DFA/ReducedQuotient.lean#L79) |
| Corollary C.3 | Lifting on one orbit | [`orbit_lift`](DFA/CubicLift.lean#L150) · [`full_kernel_image`](DFA/CubicLift.lean#L45) · [`large_correctable`](DFA/CubicLift.lean#L182) |
| Lemma D.1 | Short representatives | [`short_section`](DFA/CubicDense.lean#L190) · [`station_large`](DFA/CubicIndex.lean#L149) · [`Chain.chart`](DFA/CubicList.lean#L225) |
| Proposition E.1 | Descent on disjoint orbits | [`common_set`](DFA/CubicAverage.lean#L66) · [`Chart.correct`](DFA/CubicCorrection.lean#L114) · [`Chart.combine`](DFA/CubicMerge.lean#L41) · [`Chart.descend`](DFA/CubicMerge.lean#L121) |
| Lemma E.2 | Small support | [`reduce_support`](DFA/SmallSupport.lean#L261) · [`small_support`](DFA/SmallSupport.lean#L439) |
| Lemma F.1 | Extension at fixed cost | [`Chain.next`](DFA/CubicGrowth.lean#L66) · [`Chain.advance`](DFA/CubicGrowth.lean#L116) · [`Run.phase`](DFA/CubicPhases.lean#L82) · [`cost_of_local`](DFA/CubicPhases.lean#L184) |
