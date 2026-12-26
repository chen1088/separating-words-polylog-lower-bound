import SWP.Foundations.Iteration

/-! # Orders of alternating groups and bounds for factorials -/

namespace SWP.Label

section

variable {a b d k : Nat}

/-- The alternating order is d!/2 from degree two on. -/
def order : Nat → Nat
  | 0 => 1
  | d+1 => if d+1 ≤ 2 then 1 else order d * (d+1)

theorem order_step (h : 2 ≤ d) : order (d+1) = order d * (d+1) := by
  rw [order,ite_eq_right (Nat.not_le_of_gt (Nat.succ_le_succ h))]

theorem order_factorial (h : 2 ≤ d) : 2 * order d = period d := by
  induction h with
  | refl => rfl
  | @step d h ih => rw [order_step h, ← Nat.mul_assoc,ih,period]

theorem order_le_factorial (d : Nat) : order d ≤ period d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · cases d with
    | zero => exact Nat.le_refl _
    | succ d =>
      have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))
      rw [hz]; exact Nat.le_refl _
  · rw [← order_factorial h,Nat.two_mul]; exact Nat.le_add_right _ _

theorem factorial_bound (le : d ≤ k) : period d ≤ k^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [period,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le le)) le

theorem swap (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [← Nat.mul_assoc, Nat.mul_right_comm a b c, Nat.mul_assoc]

end

section

variable {k d : Nat}

def product (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | d::ds => f d * product f ds

end

end SWP.Label

namespace SWP.Extract

variable {s t : Nat}

theorem period_mono (le : s ≤ t) : period s ≤ period t := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step t h ih =>
    rw [period,Nat.mul_succ]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

end SWP.Extract
