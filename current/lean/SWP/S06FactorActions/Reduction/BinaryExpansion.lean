import SWP.S08OrbitComparisons.Root.WordsTree

/-! # One binary expansion of the identity request and the model-list interface -/
namespace SWP.RootWords
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step)
open SWP.AltInvert (Dictionary Small expand)
open SWP.DyadicCalendar (ceilLog)
variable {a b l p K : Nat} {steps : List Step} {R : Dictionary 2 b} {V : PositiveWord b}
variable {Δ : Nat}

theorem steps_le (rounds : steps.length = 3*DyadicCalendar.rounds K) : steps.length ≤ 30*ceilLog K := by
  rw [rounds]
  have p := Nat.mul_le_mul_left 3 (DyadicCalendar.rounds_bound K)
  rw [← Nat.mul_assoc] at p
  exact p

theorem binary_cost (δ : 0 < Δ) (l : V.length ≤ limit K a)
    (spell : Small R (Reduce.bound p (ceilLog K) Δ)) :
    (expand R V).length ≤ Reduce.bound (a+p) (ceilLog K) Δ := by
  apply Nat.le_trans (AltInvert.expand_length spell _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ l)
  rw [Reduce.bound,Reduce.bound,← Nat.mul_assoc]
  change limit K a * limit K p * Δ^p ≤ limit K (a+p) * Δ^(a+p)
  rw [limit_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right δ (Nat.le_add_left _ _))

end SWP.RootWords
