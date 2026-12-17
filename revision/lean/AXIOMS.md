# What remains external to Lean

The strongest [state lower bound](DFA/LogPaper.lean#L50) has one mathematical hypothesis, `h : DFA.Verification.Tables`. This is a statement about **all** nonabelian finite simple groups. Its several clauses are listed below. A proof of `Tables` from the foundations of Lean remains outside this project.

The distinction matters when reading the [transcript](verification.txt). `#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`. The mathematical inputs occur in the **type**. Kernel replay checks a proof of the implication. A reader must still check that the published group results give the stated hypothesis.

| Conclusion in revision 2 | Mathematical inputs |
| --- | --- |
| [Exact minima and transfer](DFA/IdentityDegrees.lean), [finite rank comparison](DFA/RankComparison.lean), [rank endpoint](DFA/CoveredRank.lean#L73) | None |
| [Composition length of primitive groups](DFA/LengthPrimitive.lean#L92) | `Kohl`, derived from `Coverage` |
| [Transitive and alternating diameters](DFA/LogDiameter.lean) | `Coverage`, a consequence of `Tables` |
| [Counting possible orders](DFA/OrderLists.lean#L51) | `OrderCoverage`, another consequence of `Tables` |
| [Logarithmic saving and state lower bound](DFA/LogPaper.lean), [rank asymptotics and tips](DFA/LogResults.lean) | `Tables` |

## Groups, orders and realizations

[`DFA.Verification.Tables`](DFA/OrderLists.lean#L67-L71) gives the following alternative for every nonabelian finite simple group $T$. Either $T$ is isomorphic to $A_m$ for some $m\ge 9$, or **a single family label** supplies both the [order and outer index](DFA/Families.lean#L31-L46) and the [realization](DFA/Families.lean#L63-L76). This is the full classification input used in the proof. A bare list of group names would be insufficient.

* The [finite table](DFA/ClassicalOrders.lean#L11-L31) contains the order and outer index for $A_5$ through $A_8$, $\mathrm{PSL}_2(7)$, the 26 sporadic groups and the Tits group. A finite-table entry requires no additional model.
* For the classical groups, check the central divisors, outer factors and restrictions on small ranks against [the order formulas](DFA/Families.lean) and [the matrix models](DFA/ClassicalModels.lean). The project uses scalar kernels for the indicated projective maps.
* For the exceptional families check the field conventions, [root group action and Ree subgroup data](DFA/ExceptionalModels.lean) and [Suzuki model](DFA/SuzukiModel.lean). Twisted field parameters are particularly important.
* [`Tables.blocks` and `Tables.numbers`](DFA/OrderLists.lean#L73-L93) project the common data to [`Coverage`](DFA/Families.lean#L80-L84) and [`OrderCoverage`](DFA/OrderCodes.lean#L15-L19). The former only uses the order data needed by the permutation degree argument. The latter includes the classical and Suzuki orders to count inverse candidates. The project derives the count. It does not take a bound on the number of orders as an additional hypothesis.

Sources and conventions for these data are as follows.

* R. A. Wilson, [*The Finite Simple Groups*](https://doi.org/10.1007/978-1-84800-988-2), 2009, and Kleidman and Liebeck, *The Subgroup Structure of the Finite Classical Groups*, 1990, Chapters 2 and 5, cover the classification, small isomorphisms and classical realizations.
* Conway et al., *Atlas of Finite Groups*, 1985, Tables 5 and 6, the [ATLAS of Finite Group Representations](https://brauer.maths.qmul.ac.uk/Atlas/v3/) and [Garge, p. 415](https://doi.org/10.1007/BF02829803) give order data.
* [Steinberg, Sections 3.2–3.6](https://doi.org/10.4153/CJM-1960-054-6) and [Broto, Møller and Oliver](https://doi.org/10.1090/memo/1267), Definition 3.3 and Theorem 3.4, give the automorphism factors. For the root subgroup realization see the latter's Notation 2.2(B), proof of Proposition 2.5 and Definition 3.1.
* [Wilson, 2013](https://doi.org/10.1112/plms/pds091), Sections 4.2, 6.1, 8.1, 9.3 and 9.4, supplies Suzuki matrices and the indicated Ree subgroups.
* The [earlier note on the group inputs](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/a2a3159e07bc4cfbc7406ddc702e83097f39ac72/verification/group_inputs.tex) discusses the conventions in Sections 2 and 6 and Appendix A. The present proof also needs the full order formulas for the enumeration step.

A [numerical comparison with GAP](../verification/README.md#comparison-with-gap) checks all 32 finite rows and 49 examples from the other families. It checks 81 group orders and 73 outer indices. For the other eight outer indices the program compares Lean with a separate evaluation of the formulas in the group note. The calculation does not address existence of the models or completeness of the classification.

From these data the proof derives the degree estimate and Kohl's inequality $2^{|\mathrm{Out}(T)|}<|T|$. See [`Coverage.standard`](DFA/Families.lean), [the degree argument](DFA/Catalogue.lean) and [the conversion to an outer bound](DFA/OuterReference.lean). The proof of [the alternating quotient estimate](DFA/RankQuotient.lean) includes [the imprimitive reduction](DFA/QuotientBlocks.lean), [the affine order calculation](DFA/AffineSize.lean) and [the case with trivial solvable radical](DFA/ReducedQuotient.lean). Babai's sharper quotient estimate is mentioned for context in the paper. This Lean derivation uses only the weaker statement proved here.

## Two inputs removed from the main proof

The [older interface](DFA/CubicPaper.lean#L20-L23) accepts `Tables` and two further hypotheses. Both predicates remain available for the [earlier cube-root manuscript](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex). The new proof of the logarithmic improvement uses the following replacements.

* **Conjugacy classes.** [Guralnick and Malle, Theorem 1.4](https://arxiv.org/abs/1005.3756v3) supplies [`TwoClasses`](DFA/LinearSignal.lean#L17-L24). The revision 2 proof derives a different [simultaneous test](DFA/WalkGate.lean#L45) by averaging iterated commutators. The [bias estimate](DFA/StableBias.lean) controls its cost under composition. The earlier [gate](DFA/LinearGate.lean) is still checked wherever it is stated with that hypothesis.
* **Primitive groups.** [Glasby, Praeger, Rosa and Verret, Theorem 1.3](https://arxiv.org/abs/1712.05520v2) implies [`PrimitiveLength`](DFA/CubicLength.lean#L13-L17), a bound of $4(1+\lfloor\log_2 n\rfloor)$. The revision 2 proof establishes [`CoarseLength`](DFA/CubicLength.lean#L141) with $128\lfloor\log_2 n\rfloor$ from the outer automorphism bound. The proof treats the [affine case](DFA/LengthPrimitive.lean) using [irreducible linear groups](DFA/LengthLinear.lean) and the [other case](DFA/LengthReduced.lean) using the socle. See the [proof guide](PROOF.md) for the resulting numerical changes.

Neither stronger literature theorem is claimed as a conclusion of the project. In particular, changing the proof of the simultaneous test leaves the original class-product assertion open within Lean.

## How to audit the dependencies

The [build guide](README.md#reproduce-the-verification) explains how to run [`Audit.lean`](Audit.lean) and [`Replay.lean`](Replay.lean). The audit prints the classification predicates and the theorem statements. The replay checks all project declarations, even those unused by the main proof. It separately traverses the proof terms of the new conclusions.

1. The state theorem must reach `Tables`, the primitive series proof, the finite-average gate estimate, the classical registry, the shorter permutation identities and the finite transfer.
2. The revision 2 conclusions must avoid `Cubic.Inputs`, `TwoClasses`, the earlier `universal_gate` and `PrimitiveLength`.
3. The diameter theorems must reach `Coverage` without using the stronger `Tables` or `OrderCoverage`.
4. The finite rank and identity comparisons must avoid all the named classification and composition length inputs.

These checks identify dependencies in the compiled proof. They cannot establish the correspondence between a reference and its mathematical translation. The [GAP checks](../verification/README.md#comparison-with-gap) cover numerical examples only.
