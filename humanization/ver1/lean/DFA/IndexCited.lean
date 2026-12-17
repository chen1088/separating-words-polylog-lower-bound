import DFA.IndexFormulas

/-!
# Sources for the independent primitive action comparison

This comparison uses the full order and automorphism formulas,
including the classical and Suzuki orders omitted by the main proof.
See the ATLAS (1985), Tables 5 and 6, Wilson, *The Finite Simple
Groups* (2009), and Steinberg (1960), §§3.2–3.6. The subgroup
degrees are those of Appendices A and B in the group note.

* Finite rows — ATLAS and GAP Character Table Library 1.3.10,
  https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/ .
  See R. A. Wilson, arXiv:1701.02095v2, for sporadic groups.
  For the Monster the degree of a nontrivial complex constituent
  of the permutation representation suffices after removing constants.
* Classical rows — Mazurov, DOI 10.1007/BF02261693, and Vasil'ev and
  Mazurov, DOI 10.1007/BF00756348.
* Exceptional rows — Vasil'ev, DOI 10.1007/BF02366397,
  10.1007/BF02671607 and 10.1007/BF02684081.
* For the list by family see Ballester-Bolinches, Esteban-Romero and
  Jiménez-Seral, proof of Theorem A, arXiv:2203.16976v2. Appendix B
  explains the even orthogonal exponent and the E₈ point factor.

The main module DFA.Paper does not import this file.
-/

namespace DFA.Cited

/-- A separate numerical classification table with subgroup degrees,
used only in the comparison with Maróti's Theorem 1.1. -/
axiom subgroupIndices : Verification.IndexCoverage

end DFA.Cited
