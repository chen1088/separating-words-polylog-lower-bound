import DFA.LogEstimates
import DFA.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The fourth root and all real powers of the logarithm
-/

/-! The same exponent with natural logarithms and the divergence
of every quotient by a fixed real power of the natural logarithm. -/
namespace DFA
noncomputable section
open Real Filter LogEstimates

lemma SuperPolylog.tendsto {f : ℕ → ℕ} (h : SuperPolylog f) (a : ℝ) :
    Tendsto (fun n : ℕ => (f n:ℝ) / (log n)^a) atTop atTop := by
  obtain ⟨p,hp⟩ := exists_nat_gt a
  apply tendsto_atTop.2
  intro b
  obtain ⟨M,hM⟩ := exists_nat_gt b
  obtain ⟨N,all⟩ := h p M
  refine eventually_atTop.2 ⟨N+256,?_⟩
  intro n hn
  obtain ⟨l,_⟩ := large (by omega : 256 ≤ n)
  have pn : 0 < n := by omega
  have r := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ log n by linarith) hp.le
  rw [Real.rpow_natCast] at r
  have pl : 0 < log n := by linarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos pl a)).mpr
  have up := r.trans (pow_le_pow_left₀ pl.le (round_down pn) p)
  apply (mul_le_mul hM.le up (Real.rpow_nonneg pl.le a) (Nat.cast_nonneg M)).trans
  exact_mod_cast (all n (by omega)).le

lemma real_fourth_power {n s c : ℕ} (hn : 256 ≤ n)
    (h : Nat.log 2 n < c * (Nat.log 2 s)^4 * (Nat.log 2 (Nat.log 2 n) + 1)) :
    log n ≤ (80*((c:ℝ)+1))*log s^4 * log (log n) := by
  have le : (Nat.log 2 n:ℝ)+1 ≤
      (c:ℝ)*(Nat.log 2 s:ℝ)^4*((Nat.log 2 (Nat.log 2 n):ℝ)+1) := by
    exact_mod_cast Nat.succ_le_of_lt h
  apply (le_trans (round_down (by omega : 0<n)) le).trans
  have inner := pow_le_pow_left₀ (Nat.cast_nonneg _) (lower s) 4
  have left := mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) :
    (c:ℝ) ≤ (c:ℝ)+1) inner (by positivity) (by positivity)
  apply (mul_le_mul left (upper_second hn) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem real_lower_bound {f : ℕ → ℕ}
    (h : ∃ c N : ℕ, ∀ n ≥ N, Nat.log 2 n <
      c * (Nat.log 2 (f n))^4 * (Nat.log 2 (Nat.log 2 n) + 1)) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (a * (log n / log (log n))^(1/4:ℝ)) ≤ (f n : ℝ) := by
  obtain ⟨c,N,all⟩ := h
  let C := 80*((c:ℝ)+1)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹ ^ (1/4:ℝ),by positivity,N+256,?_⟩
  intro n hn
  have big : 256 ≤ n := by omega
  obtain ⟨l,ll⟩ := large big
  have pl : 0 < log n := by linarith
  have pll : 0 < log (log n) := by linarith
  have h' := all n (by omega)
  have pos : 0 < f n := by
    by_contra! bad
    simp [show f n=0 by omega] at h'
  apply (le_log_iff_exp_le (by positivity)).mp
  have est : C⁻¹ * (log n / log (log n)) ≤ log (f n)^4 := by
    rw [inv_mul_le_iff₀ cp, div_le_iff₀ pll]
    exact real_fourth_power big h'
  rw [← Real.mul_rpow (inv_nonneg.mpr cp.le) (div_nonneg pl.le pll.le)]
  apply (Real.rpow_le_rpow (by positivity) est (by norm_num : (0:ℝ)≤1/4)).trans_eq
  simpa using Real.pow_rpow_inv_natCast (log_natCast_nonneg (f n)) (by decide : 4 ≠ (0:ℕ))

end
end DFA
