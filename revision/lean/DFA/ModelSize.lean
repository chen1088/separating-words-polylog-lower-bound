import DFA.ClassicalModels
import DFA.ClassicalOrders
import Mathlib.GroupTheory.PGroup

/-!
# Counting matrices in a projective group

A projective quotient identifies matrices differing by a scalar. On any
subset with a prescribed nonzero entry, the quotient is injective.
This lets us estimate orders without the classical group order formulas.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical Catalogue

variable {I J K G T : Type} [Fintype I] [DecidableEq I] [Field K] [Group G] [Group T]
  {q f n : ℕ}

/-- Nonabelian finite simple groups cannot have prime power order. -/
lemma strict_power [Fintype T] [IsSimpleGroup T] (pp : primePower q f)
    (ne : ∃ x y : T, x*y ≠ y*x) (low : q^n ≤ Fintype.card T) :
    q^n < Fintype.card T := by
  apply lt_of_le_of_ne low
  intro eq
  obtain ⟨_,p,prime,rfl⟩ := pp
  haveI : Fact p.Prime := ⟨prime⟩
  have card : Nat.card T = p^(f*n) := by rw [Nat.card_eq_fintype_card,pow_mul,eq]
  have pos := (IsPGroup.of_card card).bot_lt_center
  have full := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T)
    inferInstance).resolve_left pos.ne'
  obtain ⟨x,y,bad⟩ := ne
  exact bad (Subgroup.mem_center_iff.mp (show y ∈ Subgroup.center T by rw [full]; trivial) x)

omit [Field K] in
lemma matrix_card [Fintype J] [DecidableEq J] [Fintype K] :
    Fintype.card (Matrix I J K) = Fintype.card K ^ (Fintype.card J * Fintype.card I) := by
  rw [← Fintype.card_congr Matrix.of, Fintype.card_fun,Fintype.card_fun,pow_mul]

lemma Projective.upper [Fintype T] [Fintype K] (h : Projective G T)
    (ρ : G →* SL I K) (inj : Injective ρ) :
    Fintype.card T ≤ Fintype.card K ^ (Fintype.card I ^ 2) := by
  obtain ⟨p,sur,_⟩ := h
  haveI := Fintype.ofInjective (fun g => (ρ g).val) (Subtype.val_injective.comp inj)
  rw [sq,← matrix_card]
  exact (Fintype.card_le_of_surjective p sur).trans
    (Fintype.card_le_of_injective _ (Subtype.val_injective.comp inj))

/-- Equality in a projective quotient on a slice with fixed diagonal entry. -/
lemma fixed_diagonal (p : G →* T) (ρ : G →* SL I K)
    (z : ∀ a ∈ p.ker, ρ a ∈ Subgroup.center _) {a b : G} {i : I}
    (ha : (ρ a).val i i = 1) (hb : (ρ b).val i i = 1) (e : p a = p b) :
    (ρ a).val = (ρ b).val := by
  have ker : a*b⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨u,_,hu⟩ := SpecialLinearGroup.mem_center_iff.mp (z _ ker)
  have mat : scalar I u * (ρ b).val = (ρ a).val := by
    rw [hu,← SpecialLinearGroup.coe_mul,← map_mul,inv_mul_cancel_right]
  have one := congrArg (fun A => A i i) mat
  simp only [scalar_apply,diagonal_mul,hb,mul_one,ha] at one
  simpa [one] using mat.symm

end
end DFA.Verification.Models
