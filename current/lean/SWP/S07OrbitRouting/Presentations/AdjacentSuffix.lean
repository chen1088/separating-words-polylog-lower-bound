import SWP.S07OrbitRouting.Presentations.AdjacentInvolutions

/-! # Complete short suffix transport for the presentation in 7.12

Indices here start at zero: `suffix G b lo hi` is `b_hi ... b_lo`.
These are ordinary equations in a group with involutive Coxeter relations,
not assumptions about a quotient or its order.
-/

namespace SWP.AdjacentSuffix

open SWP.PositiveWalk SWP.AdjacentInvolutions

variable {n : Nat} {G : FinGroup n}

/-- Multiplying by the immediately preceding letter lengthens the suffix
from below.  This is the other short-form rule, with the singleton case
treated separately. -/
theorem suffix_prepend_bottom {b : Nat → Fin n} :
    ∀ lo hi : Nat, lo ≤ hi →
      G.mul (suffix G b (lo+1) hi) (b lo) = suffix G b lo hi := by
  intro lo hi hlo
  induction hi generalizing lo with
  | zero =>
      have hl : lo = 0 := Nat.eq_zero_of_le_zero hlo
      subst lo
      rw [suffix_nil 1 0 (Nat.lt_succ_self 0), G.one_mul, suffix_single]
  | succ hi ih =>
      cases Nat.eq_or_lt_of_le hlo with
      | inl he =>
          subst lo
          rw [suffix_nil (hi+2) (hi+1) (Nat.lt_succ_self (hi+1)), G.one_mul,
            suffix_single]
      | inr hlt =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
          | inl he =>
              subst lo
              rw [suffix_single, suffix_step (Nat.lt_succ_self hi),
                Nat.succ_sub_one, suffix_single]
          | inr hlt' =>
              rw [suffix_step (G := G) (b := b) (Nat.succ_lt_succ hlt'),
                Nat.succ_sub_one, G.mul_assoc,
                ih lo (Nat.le_of_lt_succ hlt)]
              exact (suffix_step (G := G) (b := b) hlt).symm

end SWP.AdjacentSuffix
