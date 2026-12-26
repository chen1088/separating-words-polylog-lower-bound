import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S02Identities.QuantitativeTransfer
import SWP.Foundations.Mathlib.RealNumbers

/-! # Ordinary logarithmic forms of the integer transfer estimate

The fixed dyadic scale is `ceilLog q`.  The integer-dyadic rounding is
bounded by the ordinary real logarithm using `ceilLog_upper`; no numerical
approximation of a logarithm is involved.
-/

namespace SWP

noncomputable section

/-- A shortest transformation identity has nonzero length. -/
theorem hT_pos (q : Nat) : 1 ≤ hT q := by
  obtain ⟨u,v,h,hu,hv⟩ := (hT_spec q).1
  rw [← hu] at hv ⊢
  cases u with
  | cons a u => exact Nat.zero_lt_succ _
  | nil =>
    cases v with
    | nil => exact (h.1 rfl).elim
    | cons b v => cases hv

/-- On a one-point set, every unary map is constant between every two words.
The distinct letters therefore give a length-one transformation identity. -/
theorem hT_one : hT 1 = 1 := by
  apply Nat.le_antisymm
  · exact (hT_spec 1).2 [Letter.x] [Letter.y]
      ⟨by decide,fun _ _ => Subsingleton.elim _ _⟩ (by decide)
  exact hT_pos 1

/-- The ordinary logarithm dominates binary dyadic rounding up to a factor
of two at every `q ≥ 2`. -/
theorem log_mul_ceilLog_le_two {q : Nat} (hq : 2 ≤ q) :
    (DyadicCalendar.ceilLog q : ℝ) * Real.log 2 ≤ 2 * Real.log q := by
  have qpos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  let r := DyadicCalendar.ceilLog q
  have cover : q ≤ 2^r := (DyadicCalendar.ceilLog_spec q).1
  have coverR : (q : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast cover
  have left := Real.log_le_log (by exact_mod_cast qpos : (0 : ℝ) < q) coverR
  rw [Real.log_pow] at left
  have upper : 2^r ≤ 2*q := DyadicCalendar.ceilLog_upper qpos
  have square : 2^r ≤ q*q := Nat.le_trans upper (by
    calc
      2*q = q*2 := Nat.mul_comm 2 q
      _ ≤ q*q := Nat.mul_le_mul_left q hq)
  have squareR : (2 : ℝ)^r ≤ (q : ℝ)*(q : ℝ) := by exact_mod_cast square
  have right := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^r) squareR
  rw [Real.log_pow,Real.log_mul (by positivity : (q : ℝ) ≠ 0)
    (by positivity : (q : ℝ) ≠ 0)] at right
  dsimp only [r] at left right
  nlinarith

/-- The natural transfer coefficient, measured by real rather than dyadic
logarithms.  This is a strict consequence, not a weakened restatement. -/
theorem quantitative_transfer_log : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Nat, 2 ≤ q →
    Real.log (hT q) ≤ Real.log (hS q) + C * (Real.log q)^2 := by
  obtain ⟨C,estimate⟩ := quantitative_transfer
  refine ⟨4*(C : ℝ)/Real.log 2,by positivity,?_⟩
  intro q hq
  let r := DyadicCalendar.ceilLog q
  have qpos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  have rounded : 1 ≤ r := DyadicCalendar.ceilLog_positive hq
  have cover : q ≤ 2^r := (DyadicCalendar.ceilLog_spec q).1
  have integer := estimate q r (by omega) rounded cover
  have realIneq : (hT q : ℝ) ≤ ((2^(C*(r*r))*hS q : Nat) : ℝ) := by
    exact_mod_cast integer
  have hposT : (0 : ℝ) < hT q := by exact_mod_cast hT_pos q
  have hlog := Real.log_le_log hposT realIneq
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hlog
  rw [Real.log_mul (by positivity : ((2 : ℝ)^(C*(r*r))) ≠ 0)
    (by exact_mod_cast (Nat.ne_of_gt (hS_pos q)) : (hS q : ℝ) ≠ 0),
    Real.log_pow] at hlog
  have factor : (C : ℝ)*(r : ℝ)^2*Real.log 2 ≤
      (4*(C : ℝ)/Real.log 2)*(Real.log q)^2 := by
    have positiveTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have roundedReal := log_mul_ceilLog_le_two hq
    have logq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Nat.succ_le_of_lt qpos) : (1 : ℝ) ≤ (q : ℝ))
    have square : ((r : ℝ)*Real.log 2)^2 ≤ (2*Real.log q)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left roundedReal
          (mul_nonneg (Nat.cast_nonneg r) positiveTwo.le),
        mul_le_mul_of_nonneg_right roundedReal
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) logq)]
    have scaled := mul_le_mul_of_nonneg_left square (Nat.cast_nonneg C :
      (0 : ℝ) ≤ (C : ℝ))
    calc
      (C : ℝ)*(r : ℝ)^2*Real.log 2 =
          ((C : ℝ)*((r : ℝ)*Real.log 2)^2)/Real.log 2 := by
        field_simp
      _ ≤ ((C : ℝ)*(2*Real.log q)^2)/Real.log 2 :=
        div_le_div_of_nonneg_right scaled positiveTwo.le
      _ = (4*(C : ℝ)/Real.log 2)*(Real.log q)^2 := by
        field_simp
        ring
  change Real.log (hT q) ≤ Real.log (hS q) +
    (4*(C : ℝ)/Real.log 2)*(Real.log q)^2
  dsimp only [r] at hlog factor
  rw [show ((C*(r*r) : Nat) : ℝ) = (C : ℝ)*(r : ℝ)^2 by
    push_cast
    ring] at hlog
  nlinarith

/-- The paper's multiplicative exponential form of Lemma 2.2, uniformly
for all `q ≥ 2`, with one absolute real constant. -/
theorem quantitative_transfer_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Nat, 2 ≤ q →
    (hT q : ℝ) ≤ Real.exp (C*(Real.log q)^2)*(hS q : ℝ) := by
  obtain ⟨C,positive,estimate⟩ := quantitative_transfer_log
  refine ⟨C,positive,?_⟩
  intro q hq
  have hposT : (0 : ℝ) < hT q := by exact_mod_cast hT_pos q
  have result := (Real.log_le_iff_le_exp hposT).mp (estimate q hq)
  rw [Real.exp_add,Real.exp_log (by exact_mod_cast hS_pos q :
    (0 : ℝ) < hS q)] at result
  rw [mul_comm]
  exact result

/-- The same real-logarithmic estimate is also valid at `q = 1`. -/
theorem quantitative_transfer_log_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Nat, 1 ≤ q →
    Real.log (hT q) ≤ Real.log (hS q) + C * (Real.log q)^2 := by
  obtain ⟨C,positive,estimate⟩ := quantitative_transfer_log
  refine ⟨C,positive,?_⟩
  intro q hq
  by_cases large : 2 ≤ q
  · exact estimate q large
  have eq : q = 1 := by omega
  subst q
  have hposT : (0 : ℝ) < hT 1 := by exact_mod_cast hT_pos 1
  have hs : hT 1 ≤ hS 1 := by rw [hT_one]; exact hS_pos 1
  have hsR : (hT 1 : ℝ) ≤ (hS 1 : ℝ) := by exact_mod_cast hs
  have result := Real.log_le_log hposT hsR
  simpa using result

/-- Lemma 2.2 in its ordinary multiplicative notation, for every positive
number of states, including the one-state endpoint. -/
theorem quantitative_transfer_exp_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Nat, 1 ≤ q →
    (hT q : ℝ) ≤ Real.exp (C*(Real.log q)^2)*(hS q : ℝ) := by
  obtain ⟨C,positive,estimate⟩ := quantitative_transfer_exp
  refine ⟨C,positive,?_⟩
  intro q hq
  by_cases large : 2 ≤ q
  · exact estimate q large
  have eq : q = 1 := by omega
  subst q
  have hs : hT 1 ≤ hS 1 := by rw [hT_one]; exact hS_pos 1
  have hsR : (hT 1 : ℝ) ≤ (hS 1 : ℝ) := by exact_mod_cast hs
  simpa using hsR

end

end SWP
