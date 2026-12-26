import Std

/-! # Simultaneous cycle acceptance (8.9)

This file proves `lem:orbit-accept` (`orbit-merge.tex`, 8.9) in the finite
permutation form used by the paper.  For functions `Q` and `K` on a finite
set, with `K` injective, a point `i` passes the acceptance test for a
proposed `p`-cycle containing `u` exactly when:

* `i` has least `K`-period `p` and its `K`-cycle contains `u`;
* the `K`-cycle of `i` is fixed pointwise by `Q`.

The acceptance test compares `(QK)^j i` with `K^j i` for all `1 ≤ j ≤ p`;
`QK` is composed in right-action order `x^{QK} = K(Q(x))`.
-/
namespace SWP.OrbitAcceptance

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

def rightMul {α : Type} (Q K : α → α) (x : α) : α :=
  K (Q x)

/-- The acceptance test: least `K`-period `p`, the point `u` lies on that
cycle, and `(QK)^j i = K^j i` at every boundary `1 ≤ j ≤ p`. -/
def Passes {α : Type} (Q K : α → α) (p : Nat) (i u : α) : Prop :=
  0 < p ∧
  iter K p i = i ∧
  (∀ j, 0 < j → j < p → iter K j i ≠ i) ∧
  (∃ j, j < p ∧ iter K j i = u) ∧
  (∀ j, 1 ≤ j → j ≤ p →
    iter (rightMul Q K) j i = iter K j i)

/-- The cycle of `i` has length `p`, contains `u`, and is fixed pointwise by
`Q`. -/
def CycleFixed {α : Type} (Q K : α → α) (p : Nat) (i u : α) : Prop :=
  0 < p ∧
  iter K p i = i ∧
  (∀ j, 0 < j → j < p → iter K j i ≠ i) ∧
  (∃ j, j < p ∧ iter K j i = u) ∧
  (∀ j, j < p → Q (iter K j i) = iter K j i)

/-- A nonzero boundary match at `j = 1` already forces `Q i = i`; subsequent
matches force `Q` to fix the whole `K`-cycle. -/
theorem accept_fixes_cycle {α : Type} (Q K : α → α)
    (hK : ∀ x y : α, K x = K y → x = y)
    (p : Nat) (_hp : 0 < p) (i : α)
    (hmatch : ∀ j, 1 ≤ j → j ≤ p →
      iter (rightMul Q K) j i = iter K j i) :
    ∀ j, j < p → Q (iter K j i) = iter K j i := by
  intro j hj
  have hbase : iter (rightMul Q K) j i = iter K j i := by
    cases j with
    | zero => rfl
    | succ j' =>
        apply hmatch (j' + 1)
        · exact Nat.succ_le_succ (Nat.zero_le j')
        · exact Nat.le_of_lt hj
  have hnext := hmatch (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    (Nat.succ_le_of_lt hj)
  rw [iter_succ, hbase] at hnext
  rw [iter_succ] at hnext
  exact hK (Q (iter K j i)) (iter K j i) hnext

theorem cycle_fixed_matches {α : Type} (Q K : α → α)
    (p : Nat) (hp : 0 < p) (i : α)
    (hfix : ∀ j, j < p → Q (iter K j i) = iter K j i) :
    ∀ j, 1 ≤ j → j ≤ p →
      iter (rightMul Q K) j i = iter K j i := by
  intro j
  induction j with
  | zero =>
      intro h; exact False.elim (Nat.not_succ_le_zero 0 h)
  | succ j ih =>
      intro _ hjle
      cases j with
      | zero =>
          change K (Q i) = K i
          have h0 : Q (iter K 0 i) = iter K 0 i := hfix 0 hp
          change Q i = i at h0
          rw [h0]
      | succ j' =>
          have hprev := ih (Nat.succ_le_succ (Nat.zero_le j'))
            (Nat.le_of_succ_le hjle)
          have hfixk : Q (iter K (j' + 1) i) = iter K (j' + 1) i :=
            hfix (j' + 1) (Nat.lt_of_succ_le hjle)
          calc
            iter (rightMul Q K) (j' + 2) i =
                rightMul Q K (iter (rightMul Q K) (j' + 1) i) := by
                  rw [iter_succ]
            _ = K (Q (iter K (j' + 1) i)) := by rw [hprev]; rfl
            _ = K (iter K (j' + 1) i) := by rw [hfixk]
            _ = iter K (j' + 2) i := by rw [iter_succ, iter_succ, iter_succ]

theorem accept_iff_cycle_fixed {α : Type} (Q K : α → α)
    (hK : ∀ x y : α, K x = K y → x = y)
    (p : Nat) (hp : 0 < p) (i u : α) :
    Passes Q K p i u ↔ CycleFixed Q K p i u := by
  constructor
  · intro h
    obtain ⟨hp', hper, hmin, hu, hmatch⟩ := h
    exact ⟨hp', hper, hmin, hu,
      accept_fixes_cycle Q K hK p hp i hmatch⟩
  · intro h
    obtain ⟨hp', hper, hmin, hu, hfix⟩ := h
    exact ⟨hp', hper, hmin, hu,
      cycle_fixed_matches Q K p hp i hfix⟩

end SWP.OrbitAcceptance
