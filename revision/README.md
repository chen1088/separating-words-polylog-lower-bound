# A stronger superpolylogarithmic lower bound for the separating words problem

**Research revision · December 17, 2026**

[Read the revised paper](pdf/superpolylogarithmic_lower_bound.pdf) · [TeX](superpolylogarithmic_lower_bound.tex) · [Lean 4](lean/README.md) · [Group inputs](lean/AXIOMS.md) · [Review copy](../humanization/ver2/README.md)

For every sufficiently large $n$ there are two distinct binary words of length exactly $n$, with identical letter counts, such that every separating DFA has at least

$$
\exp\!\big(c(\log n)^{1/3}\big)
$$

states for some absolute $c>0$. The result applies to all complete deterministic finite automata. This improves the fourth-root exponent of the [December 13 preprint](https://arxiv.org/abs/2612.21244v1).

## What changed

* **Diameter.** Appendices A–F bound the logarithm of the diameter of every transitive permutation group of degree $k$ by $O((\log k)^3)$. Proposition E.1 corrects a lift separately on many kernel orbits. A common alternating group on eight letters lets the corrections be combined.
* **Positive words.** Lemmas 8.3–8.4 use two conjugacy classes to test equalities. Lemma 8.8 counts candidate orders. Corollary 10.5 and Lemma 13.3 use additional progressions and three colors. The comparison cost stays within the cubic budget after summing over all stages.
* **All DFAs.** Theorem 1.2 gives $\log h_T(k),\log h_S(k)=O((\log k)^3)$. The transfer costs a factor $k^{460\lceil\log_2 k\rceil+126}$, and balancing costs at most a factor of two. Inverting the length estimate gives Theorem 1.1.
* **Ranks.** For each fixed $0<\alpha<1$, Theorem 15.2 gives a pair forcing the same order of lower bound on the rank of every word through length $\alpha\log_2 n$, simultaneously in every separator. Proposition 15.3 explains the endpoint.

## Verification and review

[Lean's transcript](lean/verification.txt) covers the formal construction. The group data, the product-of-classes theorem and the primitive composition-length bound occur as explicit hypotheses. The [input guide](lean/AXIOMS.md) identifies the corresponding literature and the scope of the checks. The proof does not rely on an unproved conjecture. Independent review of the new arguments and the translation of the published inputs remains open.

The revision builds on the paper by Chen Xu and Kenneth Regan. Codex drafted the new estimates and adapted the formalization. See the [record of human input](../humanization/ver2/HUMAN_INPUT.md). This research draft is separate from the original arXiv submission.

## Reproduce the checks

From this directory, build with `latexmk -pdf -outdir=pdf superpolylogarithmic_lower_bound.tex`. The [root PDF](../superpolylogarithmic_lower_bound_revised.pdf) is a byte-for-byte copy of the revised article. The [review PDF](../humanization/ver2/superpolylogarithmic_lower_bound.pdf) adds worked explanations.

Run `python3 lean/verify.py` to check that the transcript matches the sources. See the [rebuild instructions](lean/README.md#reproduce-the-verification) to repeat the proof check. [Finite tests](verification/README.md) exercise the arithmetic and the group operations, including deliberate errors as negative controls.
