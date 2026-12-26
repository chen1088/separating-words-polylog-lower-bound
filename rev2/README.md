# A stronger superpolylogarithmic lower bound for the separating words problem

## Revision 2 · December 17, 2026

[**Read the revised paper**](A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.pdf) · [Standalone TeX](A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.tex) · [Lean proof](lean/README.md) · [Proof reader](humanization/README.md) · [All revisions](../README.md#versions) · [Commit history](https://github.com/chen1088/separating-words-polylog-lower-bound/commits/main/)

Theorem 1.1 in this 43-page draft gives a balanced pair at every sufficiently large length $n$ requiring at least

$$
\exp\!\left(c(\log n\,\log\log n)^{1/3}\right)
$$

states for some absolute $c>0$. Theorem 1.2 bounds the log length of positive identities in both the symmetric group and the full transformation monoid by $O((\log k)^3/\log\log k)$.

* **Appendices A–F** use products of alternating quotients in the transitive diameter proof.
* **Sections 4–5** construct positive identities with constants for classical groups by using matrices that change at most two dimensions.
* **Sections 7–10** allow a bounded number of changes to a divisor of the period. This lets one comparison handle several small actions together.
* **Sections 11–14** turn the group calculations into positive binary words, sum the costs and pass to arbitrary maps.
* **Section 15** compares the rank forced by every word of length at most $d$ with ordinary separation at lengths of order $n/2^d$.

**Proof status.** Codex developed the new arguments, wrote this research draft and formalized the main results in [Lean](lean/README.md). The [state lower bound](lean/DFA/LogPaper.lean#L50), the [asymptotic identities](lean/DFA/LogPaper.lean#L31), and the [uniform rank bound](lean/DFA/LogResults.lean#L38) take the classification data in [`DFA.Verification.Tables`](lean/AXIOMS.md) as an explicit hypothesis. The [diameter theorem](lean/DFA/LogDiameter.lean#L75) uses the weaker `Coverage` obtained from that hypothesis. The [finite rank comparison](lean/DFA/RankComparison.lean#L71) and the [finite transfer](lean/DFA/IdentityDegrees.lean#L66) need no group input. The mathematical argument and the translation of the group data still require independent review.

To compile the revised paper, run the following from this directory.

```sh
latexmk -pdf -halt-on-error "A stronger superpolylogarithmic lower bound for the separating words problem_v2.tex"
latexmk -c "A stronger superpolylogarithmic lower bound for the separating words problem_v2.tex"
```

## Verification scope

The [formal proof guide](lean/PROOF.md) connects the current statements to their Lean declarations and tracks the losses in the exponent. Several intermediate arguments differ. Lean proves a primitive group length estimate and constructs simultaneous tests by finite averaging, removing two inputs used in the earlier formalization.

From `rev2/`, run `python3 lean/verify.py` on Linux or WSL to check the [transcript](lean/verification.txt) against the sources. The saved digest uses case-sensitive filename order. The [build guide](lean/README.md#reproduce-the-verification) explains how to repeat the kernel replay. The [finite tests](lean/verification/README.md) include independent checks of the rank constructions and comparisons of group data with GAP.

The [annotated reader](humanization/README.md) keeps the numbering and comments for the [earlier cube-root paper](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex). Its [declaration index](lean/README.md#guide-to-the-proof) remains available.
