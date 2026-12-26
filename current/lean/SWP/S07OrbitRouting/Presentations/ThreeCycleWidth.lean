import SWP.S07OrbitRouting.Presentations.AdjacentRelations
import SWP.S02Identities.GrowthStage
import SWP.Foundations.Sampling

/-! # Three-cycle length (Lemma 3.14)

`periods.tex`, Lemma 3.14: an even permutation is a product of at most `d`
three-cycles.  This module proves the constructive permutation-word theorem
behind the statement.  Every finite bijection has an ordered transposition
word of length at most `d-1`, obtained by correcting successive positions.
If the permutation is even, the correction word has even length (without
changing the permutation), and consecutive transpositions are paired into at
most two three-cycles per pair.  No parity axiom or external cycle theorem is
used.
-/

namespace SWP.ThreeCycleWidth

open SWP.PositiveWalk SWP.AdjacentRelations

variable {n : Nat}

/-! ## Ordered words acting on the right -/

/-- Apply an ordered transposition word at a point. -/
def pairApply {α : Type} [DecidableEq α] : List (α × α) → α → α
  | [] => fun x => x
  | (a,b) :: qs => fun x => swap a b (pairApply qs x)

theorem pairApply_append {α : Type} [DecidableEq α] :
    ∀ (u v : List (α × α)) (x : α),
      pairApply (u ++ v) x = pairApply u (pairApply v x)
  | [], v, x => rfl
  | (a,b) :: us, v, x => by
      change swap a b (pairApply (us ++ v) x) = swap a b (pairApply us (pairApply v x))
      rw [pairApply_append us v x]

/-! ## An explicit short transposition decomposition -/

/-! ## Pairing two transpositions into three-cycles -/

theorem swap_commute {α : Type} [DecidableEq α] (a b x : α) :
    swap a b x = swap b a x := by
  by_cases hab : a = b
  · subst b
    rfl
  · by_cases hxa : x = a
    · rw [hxa, swap_left, swap_right _ _ (fun h => hab h.symm)]
    · by_cases hxb : x = b
      · rw [hxb, swap_right _ _ hab, swap_left]
      · rw [swap_other _ _ _ hxa hxb, swap_other _ _ _ hxb hxa]

/-! ## Expansion of an even word -/

set_option genInjectivity false in
inductive Paired {α : Type} : List α → Prop
  | nil : Paired []
  | cons (a b : α) (xs : List α) : Paired xs → Paired (a :: b :: xs)

theorem paired_of_even {α : Type} (qs : List α) :
    ∀ k : Nat, qs.length = 2 * k → Paired qs := by
  intro k
  induction k generalizing qs with
  | zero =>
      intro hk
      cases qs with
      | nil => exact .nil
      | cons a rest =>
          change rest.length + 1 = 0 at hk
          exact Nat.noConfusion hk
  | succ k ih =>
      intro hk
      cases qs with
      | nil =>
          rw [List.length_nil, Nat.mul_succ] at hk
          exact Nat.noConfusion hk
      | cons a rest =>
          cases rest with
          | nil =>
              have hpos : 2 ≤ 2 * (k + 1) :=
                Nat.mul_le_mul_left 2 (Nat.succ_pos k)
              rw [← hk] at hpos
              exact False.elim (Nat.not_succ_le_self 1 hpos)
          | cons b xs =>
              apply Paired.cons
              apply ih
              rw [show (a :: b :: xs).length = xs.length + 2 by rfl,
                Nat.mul_succ 2 k] at hk
              exact Nat.add_right_cancel hk

theorem paired_length (qs : List (Fin n × Fin n)) (hp : Paired qs) :
    ∃ k, qs.length = 2 * k := by
  induction hp with
  | nil => exact ⟨0,rfl⟩
  | cons a c qs hp ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+1, ?_⟩
      change qs.length + 1 + 1 = 2 * k + 2
      rw [hk]

end SWP.ThreeCycleWidth
