# Human input on version 1

This log records suggestions, decisions and checks that shaped the version under `humanization/ver1/`. It begins with the revision of December 16, 2026. For the development of the December 13 paper, see its [AI disclosure](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/a2a3159e07bc4cfbc7406ddc702e83097f39ac72/quasipolynomial_identities.tex#L5012-L5016). This log makes no retrospective allocation of that work.

## December 16, 2026

### H1. Can state splitting simplify the transfer?

**Human input.** Chen Xu suggested trying the state-splitting idea from his work on pan automata and keeping it if it made the proof easier to follow.

**Result.** The review proof follows a second run on the same input. Each state `p` has a copy `(p,q)` for every possible second state `q`. Forgetting the second coordinate recovers the original run. If both runs meet, they agree forever. A return path to the original pair can therefore exist only if the two starting states were equal.

**Where to read it.** [Definition D2.11](https://chen1088.github.io/separating-words/review/#def:pair-table), [Lemma 2.8 and its diagram](https://chen1088.github.io/separating-words/review/#lem:pair-return), [Theorem 2.1](https://chen1088.github.io/separating-words/review/#th:regularizer), [Lean proof](lean/DFA/Regularizer.lean#L60-L122).

**Scope.** Codex developed the pair-table argument and carried out the length calculation and formalization. This uses a projection from the square onto the original table. The proof does not require the pan simulation theorem.

### H2. What does the lower bound force in a pan automaton?

**Human input.** Chen Xu asked whether the lower bound for all DFAs carries over to 0-pan DFAs and whether the pan restriction gives more information.

**Result.** The original bound on total states transfers by inclusion. There is a further conclusion for a new pair. Every short input word must have a large image in every separator. Since every 1-transition of a 0-pan DFA ends at a tip, the tips alone must meet the lower bound. Their handles and rings can be arbitrarily long. The exponent for the original state-count bound is unchanged.

**Where to read it.** [Lemma 2.10](https://chen1088.github.io/separating-words/review/#lem:small-image), [Theorem 15.2](https://chen1088.github.io/separating-words/review/#th:short-ranks), [Proposition 15.3](https://chen1088.github.io/separating-words/review/#prop:rank-limit), [Lean proof](lean/DFA/SmallImage.lean), [formal statement](lean/DFA/Paper.lean#L92).

**Scope.** Codex developed the common-word substitution and the simultaneous rank argument. The [prefix automaton](lean/DFA/PrefixImages.lean) gives a matching limit on the leading constant in the logarithmic range. Lean proves the rank statement for finite DFAs. The observation about tips follows directly from the stated transition rule.

### H3. Keep a separate review version

**Human input.** Chen Xu requested a separate review manuscript and Lean project, an updated diagram in the reviewer and on his homepage, and an ongoing record of human contributions.

**Result.** The [review PDF](quasipolynomial_identities.pdf), [TeX](quasipolynomial_identities.tex), [independent Lean project](lean/), [proof explorer](index.html) and this log are together in this directory. The homepage serves a copy of the reader. The paper and Lean project at the repository root retain the original argument.

## Version history

Chen Xu asked to keep each review separate. This directory preserves the December 16 manuscript and proof. The [version 2 record](../ver2/HUMAN_INPUT.md) covers the subsequent work.

## Checking this revision

The [clean build and kernel replay](lean/verification.txt) check the Lean declarations. The finite pair and small-image arguments use only the standard Lean foundations. The asymptotic theorems also use the [declared finite simple group input](lean/AXIOMS.md). This is an automated check. No human sign-off on the new proofs is recorded here.

To compare with the [previous review copy](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/a2a3159e07bc4cfbc7406ddc702e83097f39ac72/humanization), use the TeX labels. The former Lemmas 2.8–2.11, Definitions D2.11–D2.12 and the passage “Returning to the original table” have been retired. Their numbers can now refer to different statements. The former Example 2.12 is Example 2.9. The former Section 15.2 is Section 15.4.

## Adding a record

Append a dated entry with a new H number. Identify the contributor as they wish to be credited. Summarize the question, correction, proof step or editorial decision. Give the stable TeX labels or Lean declarations, describe what changed and distinguish work done by a person from subsequent tool-assisted work. If a human checked a proof, record exactly which version and steps were checked, and any remaining concern.

Reader comments and verification marks stay in the reader's browser. **Export manuscript comments** creates a private Markdown file for editing. Only the entries deliberately added to this log become public.
