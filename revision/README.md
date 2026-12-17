# A stronger superpolylogarithmic lower bound for the separating words problem

## Revision 2 · December 17, 2026

[**Read the revised paper**](pdf/superpolylogarithmic_lower_bound.pdf) · [Standalone TeX](superpolylogarithmic_lower_bound.tex) · [Root PDF](../superpolylogarithmic_lower_bound_revised.pdf) · [Human input](../humanization/ver2/HUMAN_INPUT.md)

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

**Proof status.** Codex developed the new arguments and wrote this research draft. Independent review of the new proof and its use of the group theory inputs remains open. The Lean project and finite tests below apply to the earlier estimate. The logarithmic improvement and the two-sided rank comparison have no accompanying Lean verification yet.

To compile the revised paper, run the following from this directory.

```sh
latexmk -pdf -halt-on-error -outdir=pdf superpolylogarithmic_lower_bound.tex
```

## Verification scope

The [Lean project](lean/README.md), [transcript](lean/verification.txt), [finite tests](verification/README.md) and [annotated reader](../humanization/ver2/README.md) refer to the [earlier proof in Git history](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/f29c728083704e09fe9341cb9a03ec391f8c997c/revision/superpolylogarithmic_lower_bound.tex). Its formal statement takes [three group-theoretic results](lean/AXIOMS.md) as hypotheses.

Run `python3 lean/verify.py` to check that the transcript matches the proof sources. The [build guide](lean/README.md#reproduce-the-verification) explains how to repeat the kernel check.
