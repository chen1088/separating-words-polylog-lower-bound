import DFA.BiasPowers

/-!
# Point probabilities and the quadratic estimate
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

open Entropy

lemma atom_flat (x : H) : atom (flat H) x=(Fintype.card H:ℚ)⁻¹ := by
  simp [atom,flat,Law.uniform,bit]

lemma spike (x : H) (f : H → ℚ) :
    dot (fun t => bit (t=x)) f=f x / Fintype.card H := by
  simp [dot,flat,Law.uniform,bit]

lemma atom_gap (h : Sym L) (k : Bias L b) (x : H) :
    |atom L x-(Fintype.card H:ℚ)⁻¹|≤b := by
  have p : (0:ℚ)<Fintype.card H := by positivity
  have e := cross_bound h k (fun t => bit (t=1)) (fun t => bit (t=x))
  have d : diff L (fun t => bit (t=x)) 1=atom L x-(Fintype.card H:ℚ)⁻¹ := by
    rw [← atom_flat x]
    simp only [diff,feed,mul_one,atom]
  rw [spike,mass,mass,spike,spike,d,abs_div,abs_of_pos p,bit_true rfl,bit_true rfl] at e
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right p] at e
  linarith

lemma bias_atoms {c : ℚ} (h : ∀ x, |atom L x-(Fintype.card H:ℚ)⁻¹|≤c) :
    Bias L (Fintype.card H*c) := by
  intro f
  rw [average,← by_atoms,← by_atoms (flat H),← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : H, mass f*c := by
      apply sum_le_sum
      intro x _
      rw [atom_flat,← mul_sub,abs_mul]
      exact mul_le_mul (corr_bound _ _) (h x) (abs_nonneg _) (mass_nn _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

lemma bias_mono (h : Bias L b) {c : ℚ} (e : b≤c) : Bias L c :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right e (mass_nn _))

theorem hit {r : ℕ} (h : Sym L) (k : Bias L (1/64)) (size : Fintype.card H≤2^r) (x : H) :
    (1:ℚ)/(2*2^r) ≤ atom (repeated L (2^r)) x := by
  have p := (power_bias h r (by norm_num : (0:ℚ)<1/64)).mpr k
  have e := (abs_le.mp (atom_gap (sym_power h r) p x)).1
  have low : (1:ℚ)/2^r ≤ (Fintype.card H:ℚ)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast size)
  have sm : ((1:ℚ)/64)^(2^r) ≤ 1/(2*2^r) := by
    rw [one_div,inv_pow,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← pow_succ']
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
      (show r+1≤2^r from Nat.lt_two_pow_self)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have eq : 2*((1:ℚ)/(2*2^r))=1/2^r := by field_simp
  linarith

end
end DFA.Averaging
