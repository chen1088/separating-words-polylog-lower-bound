import SWP.S07OrbitRouting.Presentations.AdjacentRelations

/-! # The involutive and reversal algebra for the alternating presentation

This is the abstract algebra used before the cost/order bound.  All relations
are actual equations between elements of the given finite group, rather than
an assertion that a presentation quotient is already the alternating group.
-/

namespace SWP.AdjacentInvolutions

open SWP.PositiveWalk SWP.AdjacentRelations

variable {n : Nat} {G : FinGroup n}

/-! ## Descending suffix products

The product `b_hi ... b_lo`; if `lo > hi`, it is empty. -/
def suffix (G : FinGroup n) (b : Nat → Fin n) (lo hi : Nat) : Fin n :=
  match hi with
  | 0 => if lo = 0 then b 0 else G.one
  | hi + 1 =>
      if lo < hi + 1 then G.mul (b (hi + 1)) (suffix G b lo hi)
      else if lo = hi + 1 then b (hi + 1)
      else G.one

theorem suffix_nil {b : Nat → Fin n} (lo hi : Nat) (h : hi < lo) :
    suffix G b lo hi = G.one := by
  cases hi with
  | zero => exact ite_eq_right (Nat.ne_of_gt h)
  | succ hi =>
      unfold suffix
      have hn : ¬ lo < hi + 1 := Nat.not_lt_of_ge (Nat.le_of_lt h)
      have he : ¬ lo = hi + 1 := by
        intro he
        rw [← he] at h
        exact (Nat.lt_irrefl _ h).elim
      rw [ite_eq_right hn, ite_eq_right he]

theorem suffix_single {b : Nat → Fin n} (lo : Nat) :
    suffix G b lo lo = b lo := by
  cases lo with
  | zero => rfl
  | succ lo =>
      unfold suffix
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

theorem suffix_step {b : Nat → Fin n} {lo hi : Nat} (h : lo < hi) :
    suffix G b lo hi = G.mul (b hi) (suffix G b lo (hi - 1)) := by
  cases hi with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ hi =>
      unfold suffix
      rw [ite_eq_left h, Nat.succ_sub_one]
      cases hi with
      | zero =>
        have hz : lo = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
        subst lo
        rfl
      | succ k => rfl

/-! ## Commuting a later letter through a suffix -/

/-! ## Adjacent collapse at the top of a suffix -/

/-! ## Transport one involutive letter through a descending suffix -/

/-! ## Transport one involutive letter through a descending suffix -/

end SWP.AdjacentInvolutions
