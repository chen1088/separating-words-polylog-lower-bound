import SWP.S04Periods.AbelianAction
import SWP.S02Identities.GrowthStage

/-! # Return times and powers of a permutation -/

namespace SWP.OrbitCycles

open SWP.Abelian

variable {k : Nat} {f : Fin k → Fin k}

theorem cycleLen_le_of_walk (_hf : ∀ a b, f a = f b → a = b)
    {a : Fin k} {m : Nat} (hm : 1 ≤ m) (hfix : walk f a m = a) :
    cycleLen f a ≤ m := by
  rw [walk_eq_iterate] at hfix
  exact Function.IsPeriodicPt.minimalPeriod_le hm hfix

theorem cycleLen_dvd_walk (_hf : ∀ a b, f a = f b → a = b)
    {a : Fin k} {m : Nat} (hfix : walk f a m = a) :
    ∃ q, m = cycleLen f a * q := by
  rw [walk_eq_iterate] at hfix
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hfix

def stepPow (f : Fin k → Fin k) (s : Nat) : Fin k → Fin k :=
  fun x => walk f x s

theorem stepPow_injective (hf : ∀ a b, f a = f b → a = b) (s : Nat) :
    ∀ a b, stepPow f s a = stepPow f s b → a = b :=
  fun _ _ => walk_injective hf s

theorem stepPow_eq (f : Fin k → Fin k) (s : Nat) : stepPow f s = f^[s] :=
  funext fun a => walk_eq_iterate f a s

theorem walk_stepPow (a : Fin k) (s t : Nat) :
    walk (stepPow f s) a t = walk f a (s * t) := by
  rw [walk_eq_iterate, walk_eq_iterate, stepPow_eq, Function.iterate_mul]

theorem cycleLen_stepPow_of_eq_mul (hf : ∀ a b, f a = f b → a = b)
    {a : Fin k} {p s : Nat} (_hp : 1 ≤ p) (hs : 1 ≤ s)
    (hl : cycleLen f a = p * s) : cycleLen (stepPow f s) a = p := by
  rw [stepPow_eq, cycleLen, Function.minimalPeriod_iterate_eq_div_gcd'
    (periodic_of_injective hf a), ← cycleLen, hl, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hs]

theorem simultaneous_return (hf : ∀ a b, f a = f b → a = b)
    (a b : Fin k) :
    walk f a (cycleLen f a * cycleLen f b) = a ∧
    walk f b (cycleLen f a * cycleLen f b) = b := by
  constructor
  · exact walk_mul_cycle (cycleLen_fix hf a) _
  · rw [Nat.mul_comm]
    exact walk_mul_cycle (cycleLen_fix hf b) _

theorem simultaneous_return_le (hf : ∀ a b, f a = f b → a = b)
    (a b : Fin k) :
    cycleLen f a * cycleLen f b ≤ k * k :=
  Nat.mul_le_mul (cycleLen_le hf a) (cycleLen_le hf b)

end SWP.OrbitCycles
