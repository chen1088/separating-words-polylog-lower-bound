# What remains external to Lean

The main result is a Lean theorem with an explicit argument `h : DFA.Cubic.Inputs`. See [the statement](DFA/CubicPaper.lean) and [the audit transcript](verification.txt). The manuscript uses published theorems to supply those inputs. The formal project proves the implications and does not contain a construction of `h` from foundational axioms alone.

The kernel reports `propext`, `Classical.choice` and `Quot.sound`, the three standard Lean foundations used by this project. Hypotheses appear in the **type** of a theorem. The command `#print axioms` reports axioms used in its derivation. Check both the types and the axiom list when reviewing the formal result.

| Formal conclusion | External hypotheses in its statement |
| --- | --- |
| [Transfer between shortest identities](DFA/Transfer.lean#L314), [small images](DFA/SmallImage.lean), [prefix automaton](DFA/PrefixImages.lean) | None |
| [Logarithmic bound for an alternating quotient with transitive kernel](DFA/RankQuotient.lean) | Kohl's bound, derived from the group data in the main proof |
| [Cubic diameter estimate](DFA/CubicPaper.lean#L31-L46) | `Coverage` and `PrimitiveLength` |
| [List of possible simple orders](DFA/OrderLists.lean) | `OrderCoverage` |
| [Positive identities, separation](DFA/CubicPaper.lean) and [simultaneous short-word rank](DFA/Fractions.lean) | `Tables`, `TwoClasses` and `PrimitiveLength` |

## 1. Groups, orders and realizations

[`DFA.Verification.Tables`](DFA/OrderLists.lean#L67-L72) gives the following alternative for every nonabelian finite simple group $T$. Either $T$ is isomorphic to $A_m$ for some $m\ge 9$, or **a single family label** supplies both the [order and outer index](DFA/Families.lean#L31-L46) and the [realization](DFA/Families.lean#L63-L76). This is the full classification input used in the proof. A bare list of group names would be insufficient.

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

A [numerical comparison with GAP](../verification/README.md#comparison-with-gap) checks all 32 finite rows and 49 examples from the other families. It checks 81 group orders and 73 outer indices. The other eight outer indices are listed separately with the formulas used. The calculation does not address existence of the models or completeness of the classification.

From these data the proof derives the degree estimate and Kohl's inequality $2^{|\mathrm{Out}(T)|}<|T|$. See [`Coverage.standard`](DFA/Families.lean), [the degree argument](DFA/Catalogue.lean) and [the conversion to an outer bound](DFA/OuterReference.lean). The proof of [the alternating quotient estimate](DFA/RankQuotient.lean) includes [the imprimitive reduction](DFA/QuotientBlocks.lean), [the affine order calculation](DFA/AffineSize.lean) and [the case with trivial solvable radical](DFA/ReducedQuotient.lean). Babai's sharper quotient estimate is mentioned for context in the paper. This Lean derivation uses only the weaker statement proved here.

## 2. Products of conjugacy classes

[`DFA.Linear.TwoClasses`](DFA/LinearSignal.lean#L17-L24) asserts that there are two elements $z_1,z_2$ of any nonabelian finite simple group such that every $g\ne1$ is a product of a conjugate of $z_1$ and a conjugate of $z_2$, in that order. This is the first sentence of [Guralnick and Malle, Theorem 1.4](https://arxiv.org/abs/1005.3756v3). The exceptions about orders prime to 6 concern a subsequent assertion. The proof uses no condition on the orders of these two elements.

To pass from the published statement to the predicate, choose representatives of the two classes. A nonidentity element belongs to their setwise product. Writing the two factors as $x z_1 x^{-1}$ and $y z_2 y^{-1}$ gives the witnesses in `Covers`. The same representatives work for every target in that group.

The [gate construction](DFA/LinearSignal.lean), [Boolean operations](DFA/LinearCircuit.lean) and [simultaneous tests](DFA/LinearGate.lean) are proved inside the project. They supply the bounded-family comparisons.

## 3. Length of a primitive group

[`DFA.Descent.PrimitiveLength`](DFA/CubicLength.lean#L13-L17) asserts a composition length at most $4(1+\lfloor\log_2 d\rfloor)$ for a primitive permutation group of degree $d\ge2$. Here [`Factors`](DFA/Stages.lean#L344-L347) peels off one simple quotient at a time with the kernel as its next group. [Glasby, Praeger, Rosa and Verret, Theorem 1.3](https://arxiv.org/abs/1712.05520v2) give the stronger upper bound $(8/3)\log_2 d-4/3$. The definition of [primitivity](DFA/PrimitiveInput.lean#L309-L315) is transitivity together with absence of a nontrivial equivariant system of blocks.

A block system gives the map to the blocks in `HasBlocks`. Conversely, the fibers of such a map are a block system. For a composition series take the quotient by the first proper term and repeat on the kernel. Each quotient is simple, as required by `Factors.next`, and the trivial last term gives `Factors.trivial`. Finally, for $b=1+\lfloor\log_2 d\rfloor$ we have $\log_2 d<b$, so the published estimate is less than $4b$.

The project uses this length bound in [the cost of a simple series](DFA/CubicLength.lean) and [transitive diameter](DFA/CubicTransitive.lean). It does not assume a bound on any Cayley graph diameter or on separating words.

## Checking the boundary

Run the commands in the [build guide](README.md#reproduce-the-verification). [`Audit.lean`](Audit.lean) prints the definitions and all selected theorem statements, with their dependencies. [`Replay.lean`](Replay.lean) checks every project theorem and the dependencies of every logical declaration. It rejects project axioms and proofs using any axiom outside the three standard ones listed above. The proof checker cannot decide whether published group tables have been translated faithfully. That correspondence belongs in the mathematical review.
