# Human input on version 2

This log distinguishes the human requests that shaped the revision from the arguments developed by Codex. It records suggestions and decisions. A name here does not imply that the person has read, approved or verified the new proof.

## December 16–17, 2026

### H1. What carries over from version 1?

**Human input.** Chen Xu proposed looking for a simpler proof using state splitting and asked what the lower bound says for 0-pan automata. See the [version 1 log](../ver1/HUMAN_INPUT.md) for these requests.

**What carried over.** The pair-table proof in [Lemma 2.8](index.html#lem:pair-return) runs two copies in parallel. Projection recovers the original automaton. The construction still yields $h_T(k)\le k^{460\lceil\log_2 k\rceil+126} h_S(k)$. This multiplier contributes $O((\log k)^2)$ to the logarithm of the length.

For [Theorem 15.2](index.html#th:short-ranks), Codex adapted the short-image argument to the new bound. Under the convention that all 1-transitions of a 0-pan automaton end at tips, the number of tips alone has the cube-root lower bound for the constructed pair. The transfer and the observation about tips use different arguments.

### H2. Could the quantitative lower bound soon be superseded?

**Human input.** Chen Xu asked how likely it was that a subsequent result would supersede the earlier lower bound. The question raised the distinction between the first superpolylogarithmic result and its particular rate of growth.

**Mathematical work.** Codex developed the following changes during the investigation. The question itself supplied no claim about the cubic exponent or any of these lemmas.

* [Proposition E.1](index.html#ap:prop:descent) corrects the actions on separate kernel orbits and combines the lifts by commutators. [Theorem A.1](index.html#ap:th:diam) gives the transitive diameter bound.
* [Lemmas 8.3 and 8.4](index.html#lem:pair-gate) use two conjugacy classes for the bounded-family tests. [Lemma 8.8](index.html#lem:orders) counts possible orders.
* [Corollary 10.5](index.html#lem:aux-offset) supplies extra arithmetic progressions. [Lemma 13.3](index.html#lem:three-colors) reduces the inverse construction to three choices.
* [Theorem 1.2](index.html#th:bounds) combines these estimates. [Theorem 1.1](index.html#th:separation) gives the cube-root lower bound.

The [Lean proof](../../revision/lean/README.md), [group inputs](../../revision/lean/AXIOMS.md), [finite checks](../../revision/verification/) and the examples in this reader were developed by Codex. The new exponent is a research claim pending independent review. The original publication and contribution statements remain separate.

### H3. Separate the paper, the prover and the two reviews

**Human input.** Chen Xu asked for the new result and its Lean project in `revision/` at the repository root. He asked for separate humanization work under `humanization/ver1/` and `humanization/ver2/`.

**Implementation.** The [article at that stage](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex) and [Lean project](../../revision/lean/) share the new directory. This [review copy](superpolylogarithmic_lower_bound.tex) adds a worked example to the three-color lemma and explains why the orbit corrections use the same eight letters. Its proof graph and PDF come from this copy. The reader keeps its own comments, stars and checkmarks. The original root paper stays separate.

### H4. Name and publish the revision

**Human input, December 17.** Chen Xu asked to retain “superpolylogarithmic” for the state lower bound, announce the new estimate on the repository front page and make the revised PDF available at the root.

**Implementation.** The [front page](../../README.md) initially announced the cube-root estimate. The [earlier PDF](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/pdf/superpolylogarithmic_lower_bound.pdf) remains in Git history. The original preprint keeps its existing links.

### H5. Keep daily progress in revision 2

**Human input, December 17.** Chen Xu asked whether the lower bound could be strengthened, requested that daily updates stay within revision 2, and asked to publish the update and pause the investigation. He specified that each update should replace the previous revision 2 manuscript at the same paths.

**What changed.** The [revised manuscript](../../revision/superpolylogarithmic_lower_bound.tex) adds a factor of $(\log\log n)^{1/3}$ in the exponent. Codex developed the arguments using products of alternating quotients, period changes and positive mixed identities for classical groups. The [root PDF](../../superpolylogarithmic_lower_bound_revised.pdf) now points readers to this draft. At the time of that update the review copy and the Lean project still covered the earlier cube-root proof.

### H6. Update the Lean proof of revision 2

**Human input, December 17.** Chen Xu requested that the Lean project also be brought up to date with the stronger result in revision 2.

**Implementation.** Codex added [the stronger state and identity bounds](../../revision/lean/DFA/LogPaper.lean) under the explicit [finite simple group data](../../revision/lean/AXIOMS.md). The [finite rank comparisons](../../revision/lean/DFA/RankComparison.lean) require no such input. The formal argument proves a weaker primitive composition length estimate sufficient for these bounds and uses finite averages for the simultaneous tests. The [proof guide](../../revision/lean/PROOF.md) describes the differences from the paper.

The [revision 2 project](../../revision/lean/README.md) and its [verification transcript](../../revision/lean/verification.txt) remain at the same paths. The review copy and its annotations retain their earlier numbering. The new statements use the numbering of the [revised article](../../revision/pdf/superpolylogarithmic_lower_bound.pdf).

## Review status

The automated checks cover the formal implications, finite examples and source links. Independent human verification of the paper and its classification input remains open. The record above attributes the request for formalization to Chen Xu and the implementation to Codex.

## Adding a review entry

Record the date, contributor, statement or source line, what was suggested or checked, any resulting change and the verification still outstanding. Keep a suggested revision distinct from a proof check. If the entry concerns a particular copy, include the source hash from the reader's comment export.
