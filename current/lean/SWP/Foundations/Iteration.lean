import SWP.Foundations.WordLemmas
import SWP.Foundations.Mathlib.FiniteSets

namespace SWP

/-- Among the first `k + 1` observations of `k` states, one state repeats. -/
theorem repetition (k : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ k → f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  let g (i : Fin (k+1)) : Fin k := ⟨f i, hf i (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨i, j, ne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have eq : f i = f j := congrArg Fin.val he
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i, j, h, Nat.le_of_lt_succ j.isLt, eq⟩
  · exact ⟨j, i, h, Nat.le_of_lt_succ i.isLt, eq.symm⟩

def walk {Q : Type} (f : Q → Q) (p : Q) : Nat → Q
  | 0 => p
  | n+1 => f (walk f p n)

theorem walk_add {Q : Type} (f : Q → Q) (p : Q) (m n : Nat) :
    walk f p (m+n) = walk f (walk f p m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- Right-recursive form used by the products of group orders. -/
def period : Nat → Nat
  | 0 => 1
  | k+1 => period k * (k+1)

theorem period_eq_factorial (k : Nat) : period k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [period, Nat.factorial_succ, ih, Nat.mul_comm]

theorem period_pos (k : Nat) : 0 < period k :=
  period_eq_factorial k ▸ Nat.factorial_pos k

theorem divides_period {k r : Nat} (hr : 0 < r) (le : r ≤ k) : r ∣ period k := by
  rw [period_eq_factorial]
  exact Nat.dvd_factorial hr le

theorem walk_mul_cycle {Q : Type} {f : Q → Q} {p : Q} {d : Nat}
    (h : walk f p d = p) (n : Nat) : walk f p (d*n) = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, walk_add, ih, h]

theorem gap {i j : Nat} (h : i ≤ j) : ∃ d, i + d = j :=
  ⟨j-i, Nat.add_sub_of_le h⟩

/-- A uniform eventual period for all transformations of k points. -/
theorem periodic {k : Nat} (f : Fin k → Fin k) (p : Fin k) :
    walk f p (k + period k) = walk f p k := by
  obtain ⟨i, j, hij, hj, he⟩ := repetition k (fun i => (walk f p i).val)
    (fun i _ => (walk f p i).isLt)
  have loop : walk f (walk f p i) (j-i) = walk f p i := by
    rw [← walk_add, Nat.add_sub_of_le hij.le]
    exact Fin.ext he.symm
  obtain ⟨q, eq⟩ := divides_period (Nat.sub_pos_of_lt hij) ((Nat.sub_le j i).trans hj)
  have h : walk f p (i + period k) = walk f p i := by
    rw [walk_add, eq, walk_mul_cycle loop]
  obtain ⟨r, hr⟩ := gap (hij.le.trans hj)
  have e : walk f p (i + r + period k) = walk f p (i + r) := by
    rw [Nat.add_right_comm, walk_add f p (i + period k), h, ← walk_add]
  rwa [hr] at e

end SWP
