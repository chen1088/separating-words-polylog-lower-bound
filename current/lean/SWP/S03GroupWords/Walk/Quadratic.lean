import SWP.S03GroupWords.Walk.PositiveAverage
import SWP.Foundations.Mathlib.Algebra

/-! # Cauchy–Schwarz for the positive walk in Lemma 3.1 -/
namespace SWP
open SWP.Probability SWP.PositiveWalk

theorem two_mul_mul_le (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  simpa only [pow_two, mul_assoc] using two_mul_le_add_sq a b

/-- Apply Cauchy–Schwarz to the coordinate bounds after scaling once more by D. -/
theorem sum_square_of_pointwise {n D : Nat} (x w g : Fin n → Nat)
    (h : ∀ i, D * (x i * x i) ≤ w i * g i) :
    D * (sumFin n x * sumFin n x) ≤ sumFin n w * sumFin n g := by
  by_cases hd : D = 0
  · simp [hd]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => D * x i) (f := fun i => D * w i) (g := g)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun i _ => by
      rw [mul_pow]
      simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_left D (h i))
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, pow_two, pow_two, mul_assoc, mul_assoc] at cs
  simpa only [sumFin_eq] using Nat.le_of_mul_le_mul_left cs (Nat.pos_of_ne_zero hd)

/-- The common denominator is obtained by scaling the variation at each time. -/
theorem timeScale_sum_sq_le_card {a N : Nat} (x : Fin N → Nat) :
    (sumFin N (fun t => timeScale a t * x t)) *
        (sumFin N (fun t => timeScale a t * x t)) ≤
      N * sumFin N (fun t =>
        (timeScale a t * x t) * (timeScale a t * x t)) := by
  simpa [sumFin_eq, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ => (1 : Nat)) (fun t => timeScale a t * x t)

end SWP
