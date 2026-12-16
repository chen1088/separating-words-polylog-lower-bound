import DFA.IndexDerivation
import DFA.IndexCited

/-!
# Independent comparison using the subgroup degrees

The three reference statements are in the forms used in the paper.
This module is independent of the presentation-based input of DFA.Paper.
-/

namespace DFA

open Verification

/-- Lemma 3.1 of the group note. The exclusion names the large
alternating groups. No subgroup degree or order estimate is a premise. -/
theorem automorphism_index {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (ne : ∃ x y : T, x*y ≠ y*x)
    (outside : ¬ ∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m)))
    {B : Subgroup T} (proper : B ≠ ⊤) :
    Nat.card (MulAut T) < B.index^(Nat.log 2 B.index+1) ∨
    Nat.card (MulAut T) ≤ 2*B.index^6 := by
  have rows := (Cited.subgroupIndices.actions T ne).2.resolve_left outside
  exact (rows B proper).2.price

/-- Proposition 5.1 of the group note, prior to weakening the degree constant. -/
theorem index_estimates : Reference.Kohl ∧ DegreeBound 1 :=
  ⟨Cited.subgroupIndices.actions.tables.kohl,Cited.subgroupIndices.actions.tables.degree⟩

/-- The alternative from Maróti (2002), Theorem 1.1, in degree above
64, with the simpler numerical threshold used in this paper. -/
theorem maroti : Reference.Maroti :=
  Cited.subgroupIndices.actions.maroti

/-- The three cited results derived together from the numerical tables. -/
theorem comparison_results :
    Reference.Maroti ∧ Reference.Kohl ∧ Reference.HelfgottSeress :=
  Cited.subgroupIndices.references

/-- Independent proof of the same permutation estimate via the
primitive group theorem. -/
theorem comparison_bound : SharpInput 4 :=
  from_references comparison_results.1 comparison_results.2.1 comparison_results.2.2

end DFA
