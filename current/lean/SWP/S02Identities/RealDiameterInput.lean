import SWP.S02Identities.AllTables
import SWP.S02Identities.RealEndpoint

/-! # Corollary 2.6 before using the diameter theorem

The real maximum is the least nonnegative upper bound over exactly the
alternating degrees 10 through k. It is zero for an empty range. -/
namespace SWP.AllTables
open SWP.PositiveWalk SWP.CosetWords SWP.DyadicCalendar SWP.Growth

private theorem nat_log_nonneg (m : Nat) : 0 ≤ Real.log m := by
  cases m with
  | zero => simp
  | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)

private theorem log_cap (m : Nat) :
    Real.log (↑(max 2 m) : ℝ) ≤ 1 + Real.log m := by
  rcases le_total 2 m with h | h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h, Nat.cast_ofNat]
  have two := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith [nat_log_nonneg m]

/-- Translate the product bound without a hidden dependence on k or on
the diameter. The extra 1 from the cap is absorbed at k = 2 already. -/
theorem price_real {m k C p : Nat} (hk : 2 ≤ k) (hm : 0 < m)
    (le : m ≤ QuasiBound C (ceilLog k) * (max 2 p)^C) :
    Real.log m ≤ 5 * (C : ℝ) * ((Real.logb 2 k)^2 + Real.log p) := by
  have two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have small : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have one : 1 ≤ Real.logb 2 k :=
    (one_le_div two).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have sq : 1 ≤ (Real.logb 2 k)^2 := one_le_pow₀ one
  have rounded : (ceilLog k : ℝ) ≤ 2 * Real.logb 2 k := by
    rw [Real.logb, ← mul_div_assoc]
    exact (le_div_iff₀ two).mpr (log_mul_ceilLog_le_two hk)
  have left : (ceilLog k : ℝ)^2 * Real.log 2 ≤ 4 * (Real.logb 2 k)^2 := by
    calc
      _ ≤ (ceilLog k : ℝ)^2 := mul_le_of_le_one_right (sq_nonneg _) small
      _ ≤ (2 * Real.logb 2 k)^2 := pow_le_pow_left₀ (by positivity) rounded 2
      _ = _ := by ring
  have bound : (m : ℝ) ≤ (2 : ℝ)^(C*(ceilLog k * ceilLog k)) * (↑(max 2 p) : ℝ)^C := by
    unfold QuasiBound at le
    exact_mod_cast le
  have pos : 0 < (↑(max 2 p) : ℝ) := by
    exact_mod_cast (show 0 < max 2 p by omega)
  have h := Real.log_le_log (by exact_mod_cast hm : (0 : ℝ) < m) bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast only [Nat.cast_mul] at h
  refine h.trans ?_
  have sum : (ceilLog k : ℝ)^2 * Real.log 2 + Real.log (↑(max 2 p) : ℝ) ≤
      5 * ((Real.logb 2 k)^2 + Real.log p) := by
    linarith [log_cap p, nat_log_nonneg p]
  convert mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg C : (0 : ℝ) ≤ C) using 1 <;> ring

def LogUpper (k : Nat) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ {n d} {T : FinGroup n} (A : Support.Action T d), 10 ≤ d → d ≤ k →
    Pure.Alternating A → Real.log (diam T) ≤ L

def LogMaximum (k : Nat) (L : ℝ) : Prop :=
  LogUpper k L ∧ ∀ M, LogUpper k M → L ≤ M

theorem peak_log {k : Nat} {δ : Nat → Nat} (table : Diameters k δ) :
    LogMaximum k (Real.log (peak δ k)) := by
  refine ⟨⟨nat_log_nonneg _, ?_⟩, ?_⟩
  · intro n d T A low le alt
    rw [table d low le A alt]
    by_cases hd : δ d = 0
    · simpa [hd] using nat_log_nonneg (peak δ k)
    exact Real.log_le_log (by positivity) (by exact_mod_cast entry δ low le)
  intro M upper
  rcases lt_or_ge k 10 with small | big
  · simpa [empty δ small] using upper.1
  obtain ⟨d, low, le, eq⟩ := attained δ big
  obtain ⟨T, A, alt⟩ := Gain.alternating (show 2 ≤ d by omega)
  rw [eq, ← table d low le A alt]
  exact upper.2 A low le alt

/-- Corollary 2.6 uses one constant for all k, before applying A.17.
The maximum is zero if no degree lies in the specified range. -/
theorem diameter_input_real {C : Nat} (input : Series.ProductInput) (p : Uniform C) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k → ∃ L : ℝ, LogMaximum k L ∧
      Real.log (hS k) ≤ M * ((Real.logb 2 k)^2 + L) := by
  refine ⟨5 * ((90 + C : Nat) : ℝ), by positivity, ?_⟩
  intro k big
  obtain ⟨δ, table⟩ := diameters k
  have h := shortest big (ceilLog_spec _).1 table input (p k big)
  exact ⟨_, peak_log table, price_real big h.1 h.2⟩

end SWP.AllTables
