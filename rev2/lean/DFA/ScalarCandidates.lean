import DFA.ObserveMatrix

/-!
# A list of scalar candidates for the unknown matrix

Fix a row t of the inverse. For each possible column j, the
j-th columns of the conjugated matrix units have the same
unknown scalar. At least one of those scalars is nonzero. Running
all columns and all field multipliers in parallel avoids a
preliminary test of group membership.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit
variable {F I K T X : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] {ρ : K →* Square I F} {s : T → K}
    {A : Input T} {d : ℕ}

lemma unit_entry (ρ : K →* Square I F) (s : T → K) (i t j r : I) (y : T) :
    viewed ρ s (unitMatrix F i t) y r j =
      ρ (s y)⁻¹ t j * ρ (s y) r i := by
  have h := congrFun (mulVec_single_one (viewed ρ s (unitMatrix F i t) y) j) r
  rw [transpose_apply] at h
  rw [← h,viewed,← mulVec_mulVec,← mulVec_mulVec,unit_eval,mulVec_smul,
    mulVec_single_one,mulVec_single_one,Pi.smul_apply,smul_eq_mul,transpose_apply,transpose_apply]

def candidate (ρ : K →* Square I F) (s : T → K) (t : I) (u : I × F) (y : T) : Square I F :=
  Matrix.of fun r i => u.2 * viewed ρ s (unitMatrix F i t) y r u.1

lemma actual (ρ : K →* Square I F) (s : T → K) (t : I) (u : I × F) (y : T) :
    candidate ρ s t u y=(u.2*ρ (s y)⁻¹ t u.1) • ρ (s y) := by
  ext r i
  rw [candidate,Matrix.of_apply,unit_entry,Matrix.smul_apply,smul_eq_mul,mul_assoc]

lemma some_actual (ρ : K →* Square I F) (s : T → K) (t : I) (y : T) :
    ∃ u, candidate ρ s t u y=ρ (s y) := by
  have hit : ∃ j, ρ (s y)⁻¹ t j ≠ 0 := by
    by_contra! bad
    have e : (ρ (s y)⁻¹*ρ (s y)) t t = 1 := by
      rw [← map_mul,inv_mul_cancel,map_one,Matrix.one_apply_eq]
    simp [Matrix.mul_apply,bad] at e
  obtain ⟨j,h⟩ := hit
  exact ⟨(j,(ρ (s y)⁻¹ t j)⁻¹),(actual _ _ _ _ _).trans (by rw [inv_mul_cancel₀ h,one_smul])⟩

variable [Fintype F]

lemma unit_view [Fintype K] (abs : Absolute ρ) (pos : 1≤d)
    (all : ∀ z, Entries A d (viewed ρ s (ρ z))) (i t : I) :
    Entries A (d+2*bits I*(bits F+3)) (viewed ρ s (unitMatrix F i t)) := by
  obtain ⟨X,_,f,c,size,eq⟩ := abs.express i t
  have small : Finset.univ.card (α:=X) ≤ 2^(2*bits I) := by
    rw [Finset.card_univ,two_mul,pow_add]
    exact size.trans (Nat.mul_le_mul (bits_cap I) (bits_cap I))
  have h (k : X) : Entries A d (viewed ρ s (c k • ρ (f k))) :=
    seen_scale (c k) (all _)
  rw [← eq]
  exact (Entries.add_on (u:=fun k => viewed ρ s (c k • ρ (f k))) pos Finset.univ small
    (fun k _ => h k)).transport (viewed_sum _ _ _)

lemma candidate_depth [Fintype K] (abs : Absolute ρ) (pos : 1≤d)
    (all : ∀ z, Entries A d (viewed ρ s (ρ z))) (t : I) (u : I × F) :
    Entries A (d+2*pace I F) (candidate ρ s t u) := by
  intro r i
  have h := unit_view abs pos all i t r u.1
  exact (h.map (u.2*·)).more (by unfold pace; rw [add_mul,one_mul]; nlinarith)

end
end DFA.Revision.MatrixGroup
