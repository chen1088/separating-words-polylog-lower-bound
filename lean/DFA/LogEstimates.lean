import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Binary and natural logarithms
-/

/-! Uniform comparisons between the two choices of logarithm.
The large-length estimates start at 256 for convenience. -/
namespace DFA.LogEstimates
noncomputable section
open Real
variable {n j : ℕ}

lemma half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

lemma unit : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma real_le (p : 0<n) (le : n ≤ 2^j) : log n ≤ (j:ℝ)*log 2 := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast le)

lemma upper (p : 0<n) : log n ≤ ((Nat.log 2 n : ℝ)+1)*log 2 := by
  simpa using real_le p (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le

lemma round_down (p : 0<n) : log n ≤ (Nat.log 2 n : ℝ)+1 :=
  (upper p).trans ((mul_le_mul_of_nonneg_left unit (by positivity)).trans_eq (mul_one _))

lemma lower (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2*log n := by
  by_cases z : n=0
  · simp [z]
  have p : (0:ℝ) < 2^(Nat.log 2 n) := by positivity
  have h := log_le_log p (show (2:ℝ)^(Nat.log 2 n) ≤ n by
    exact_mod_cast Nat.pow_log_le_self 2 z)
  rw [log_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

lemma large (hn : 256 ≤ n) : 4 ≤ log n ∧ 1 ≤ log (log n) := by
  have a : log ((2:ℝ)^8) ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have b : 4 ≤ log n := by rw [log_pow] at a; norm_num at a; linarith [half]
  have c := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ log n by linarith)
  rw [log_pow] at c
  norm_num at c
  exact ⟨b,by linarith [half]⟩

lemma upper_second (hn : 256 ≤ n) :
    (Nat.log 2 (Nat.log 2 n):ℝ)+1 ≤ 5*log (log n) := by
  have pn : 0 < n := by omega
  obtain ⟨l,ll⟩ := large hn
  have pos : 0 < (Nat.log 2 n:ℝ) := by linarith [round_down pn]
  have h := log_le_log pos (lower n)
  rw [log_mul (by norm_num) (by linarith)] at h
  linarith [lower (Nat.log 2 n),unit]

lemma ceil_le (hn : 256 ≤ n) :
    (Nat.clog 2 n:ℝ)+1 ≤ 3*log n ∧
    (Nat.log 2 (Nat.clog 2 n+1):ℝ)+1 ≤ 7*log (log n) := by
  have h := Nat.clog_mono_right 2 (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  rw [Nat.clog_pow _ _ (by decide)] at h
  obtain ⟨l,ll⟩ := large hn
  have r : (Nat.clog 2 n:ℝ) ≤ (Nat.log 2 n:ℝ)+1 := by exact_mod_cast h
  have a : (Nat.clog 2 n:ℝ)+1 ≤ 3*log n := by linarith [lower n]
  have s := log_le_log (by positivity : (0:ℝ) < (Nat.clog 2 n:ℝ)+1) a
  rw [log_mul (by norm_num) (by linarith)] at s
  have u := lower (Nat.clog 2 n+1)
  push_cast at u
  exact ⟨a,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]⟩

end
end DFA.LogEstimates
