import DFA.GroupInputs
import Mathlib.GroupTheory.Index

/-!
# The outer group and the quotient by conjugation
-/

/-! The outer-group order bound as stated by Kohl, with the base-two
logarithm removed by strict monotonicity. This file proves the conversion
to the assumption used in the argument. -/
namespace DFA.Reference
open Classical
noncomputable section

abbrev inner (T : Type) [Group T] : Subgroup (MulAut T) :=
  MulAut.conj.range

def Kohl : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) → 2^(inner T).index < Fintype.card T

theorem normal_inner (T : Type) [Group T] : (inner T).Normal := by
  constructor
  intro a ha g
  obtain ⟨x,rfl⟩ := ha
  refine ⟨g x,?_⟩
  apply MulEquiv.ext
  intro y
  simp only [MulAut.conj_apply,MulAut.mul_apply,map_mul,map_inv]
  rw [← MulAut.mul_apply,mul_inv_cancel]
  rfl

theorem outer_of_kohl (h : Kohl) : Assembly.OuterBound := by
  intro T _ _ _ nonab b small
  have lt : 2^(inner T).index < 2^b := by
    obtain ⟨x,y,ne⟩ := nonab
    exact (h T ⟨x,y,fun same => ne same⟩).trans_le small
  have bound : (inner T).index ≤ 2*b := by
    have h' : (inner T).index < b := by
      by_contra! bad
      exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) bad)
    omega
  letI : (inner T).Normal := normal_inner T
  letI : Fintype (MulAut T ⧸ inner T) := Fintype.ofFinite _
  refine ⟨MulAut T ⧸ inner T,inferInstance,inferInstance,?_,QuotientGroup.mk' (inner T),?_⟩
  · rw [←Nat.card_eq_fintype_card]
    exact bound
  · rw [QuotientGroup.ker_mk']

end
end DFA.Reference
