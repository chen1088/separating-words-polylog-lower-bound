import SWP.S04Periods.DivisorSquares
import SWP.S02Identities.GrowthStage
import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Matching one destination on an orbit (7.37) -/

namespace SWP.OrbitDestination
open SWP.Periods

/-- Take a positive inverse modulo the orbit period, treating the fixed point separately. -/
theorem mod_inverse_exists (p l : Nat) (hp : 0 < p) (hl : 0 < l)
    (hco : Coprime p l) :
    ∃ j q : Nat, 1 ≤ j ∧ j ≤ l ∧ p * j = l * q + 1 := by
  rcases Nat.eq_or_lt_of_le hl with h | h
  · subst l
    exact ⟨1, p - 1, le_rfl, le_rfl, by simp [Nat.sub_add_cancel hp]⟩
  obtain ⟨j, hj, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco.toNat h
  refine ⟨j, p*j/l, Nat.pos_of_ne_zero ?_, hj.le, ?_⟩
  · rintro rfl
    simp at he
  · rw [← he, Nat.div_add_mod]

/-- `m`-fold iterate of a map on `Fin n`. -/
def iter (f : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, x => x
  | m + 1, x => f (iter f m x)

theorem iter_succ (f : Fin n → Fin n) (m : Nat) (x : Fin n) :
    iter f (m + 1) x = f (iter f m x) := rfl

theorem iter_add (f : Fin n → Fin n) :
    ∀ (a b : Nat) (x : Fin n),
      iter f (a + b) x = iter f a (iter f b x)
  | 0, b, x => by
      rw [Nat.zero_add]
      rfl
  | a + 1, b, x => by
      rw [Nat.succ_add]
      exact congrArg f (iter_add f a b x)

/-- If `l` is a return period of `u`, then so is every multiple `l * m`. -/
theorem iter_mul_period (f : Fin n → Fin n) (u : Fin n) (l : Nat)
    (hfix : iter f l u = u) :
    ∀ m : Nat, iter f (l * m) u = u
  | 0 => by rw [Nat.mul_zero]; rfl
  | m + 1 => by
      rw [Nat.mul_add l m 1, Nat.mul_one]
      rw [iter_add f (l * m) l u, hfix, iter_mul_period f u l hfix m]

/-- The core of Corollary 7.37 (`cor:orbit-destination`): if `p` is
coprime to a return period `l` of `u`, some exponent `1 ≤ j ≤ l` gives
`K^{p j} u = K u`. -/
theorem cycle_destination_power (K : Fin n → Fin n) (u : Fin n)
    (l p : Nat) (hp : 0 < p) (hl : 0 < l) (hco : Coprime p l)
    (hperiod : iter K l u = u) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ l ∧ iter K (p * j) u = K u := by
  obtain ⟨j, q, hj1, hjl, hpq⟩ := mod_inverse_exists p l hp hl hco
  refine ⟨j, hj1, hjl, ?_⟩
  have hper : iter K (l * q) u = u := iter_mul_period K u l hperiod q
  have hsum : p * j = 1 + l * q := by
    rw [hpq, Nat.add_comm]
  rw [hsum, iter_add K 1 (l * q) u, hper]
  rfl

end SWP.OrbitDestination
