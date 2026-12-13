import DFA.IndexFormulas

/-!
# Comparing the classical subgroup degrees with powers of the field size

The rank-two group at q = 3 and the exceptional index 50 for PSU₃(5)
are kept separate. The even orthogonal point count has second
exponent t−1, as in Appendix B.
-/

namespace DFA.Verification.Indices
open Catalogue

variable {q f t d i : ℕ}

theorem points_lower (base : 2≤q) (pos : 1≤d) :
    q^(d-1) ≤ points q d := by
  apply (Nat.le_div_iff_mul_le (show 0<q-1 by omega)).mpr
  have nz : 0 < q^(d-1) := by positivity
  rw [Nat.mul_sub_left_distrib,mul_one,← pow_succ,Nat.sub_add_cancel pos]
  omega

private lemma factor_lo (q d : ℕ) : q^d-1 ≤ linearFactor q true d := by
  unfold linearFactor
  split <;> omega

lemma unitary_points (base : 2≤q) (rank : 5≤d) :
    q^d ≤ linearFactor q true d * linearFactor q true (d-1)/(q^2-1) := by
  have q2 : 4 ≤ q^2 := Nat.pow_le_pow_left base 2
  have a := power_two base (show 1≤d by omega)
  have r : 2*q^2 ≤ q^(d-1) := by
    apply (Nat.mul_le_mul_right _ base).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (show 0<q^2-1 by omega)).mpr
  have lo : q^d ≤ (q^d-1)*2 := by omega
  have hi : 2*(q^2-1) ≤ q^(d-1)-1 := by omega
  apply (Nat.mul_le_mul_right _ lo).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (factor_lo _ _) (hi.trans (factor_lo _ _))

lemma binary_unitary (rank : 5≤d) : 2^d ≤ 2^(d-1)*(2^d-1)/3 := by
  have p : 32 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) rank
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  have e : 2^(d-1)*2=2^d := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  calc
    _ = 2^(d-1)*6 := by rw [show 6=2*3 by decide,← Nat.mul_assoc,e]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem unitary_lower (base : 2≤q) (rank : 3≤d)
    (usual : ¬(d=3 ∧ q=5)) : q^d ≤ unitary q d := by
  unfold unitary
  split
  · rename_i hd
    subst d
    rw [if_neg (show q≠5 by omega)]
    exact Nat.le_succ _
  split
  · rename_i hd
    subst d
    rw [show (4:ℕ)=3+1 by decide, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  split
  · rename_i h
    obtain ⟨rfl,_⟩ := h
    exact binary_unitary (by omega)
  exact unitary_points base (by omega)

lemma binary_symp (rank : 2≤t) : 2^(2*t-2) ≤ 2^(t-1)*(2^t-1) := by
  have e : 2^(t-1)*2=2^t := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have p := Nat.two_pow_pos (t-1)
  rw [show 2*t-2=t-1+(t-1) by omega,pow_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma ternary_odd (rank : 2≤t) : 3^(2*t-1) ≤ 3^t*(3^t-1)/2 := by
  have e : 3^(t-1)*3=3^t := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have p : 0 < 3^(t-1) := by positivity
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  rw [show 2*t-1=t+(t-1) by omega,pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem symplectic_lower (base : 3≤q) (rank : 2≤t) (odd : Bool) :
    q^(2*t-1) ≤ symplectic q t odd := by
  unfold symplectic
  rw [if_neg (show q≠2 by omega)]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    decide
  split
  · rename_i h
    obtain ⟨rfl,_⟩ := h
    exact ternary_odd rank
  exact points_lower (by omega) (by omega)

lemma orth_pair (base : 2≤q) {A : ℕ} (big : q ≤ A) :
    A^2 ≤ (q*A+1)*(A-1)/(q-1) ∧ A^2 ≤ (q*A-1)*(A+1)/(q-1) := by
  have pos : 0<q-1 := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one,mul_one]
    have aux : A^2*q+(q*A+1) ≤ (q*A+1)*A+A^2 := by
      nlinarith [Nat.mul_le_mul_right A big]
    omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_sub_left_distrib,Nat.sub_mul,mul_one,one_mul]
  have aux : A^2*q+(A+1) ≤ q*A*(A+1)+A^2 := by nlinarith
  omega

theorem orthogonal_lower (base : 2≤q) (rank : 4≤t) (minus : Bool) :
    q^(2*t-2) ≤ orthogonal q t minus := by
  have large : q ≤ q^(t-1) := Nat.le_self_pow (by omega) _
  have h := orth_pair base large
  rw [← pow_succ',Nat.sub_add_cancel (by omega)] at h
  rw [show 2*t-2=(t-1)*2 by omega,pow_mul]
  unfold orthogonal
  split
  · exact h.1
  split
  · rw [pow_two]
    exact Nat.mul_le_mul_left _ (points_lower base (by omega))
  exact h.2

end DFA.Verification.Indices
