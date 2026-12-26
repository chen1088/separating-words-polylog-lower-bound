import SWP.S03GroupWords.Walk.PositiveAverage

/-! # Integer horizon for a short positive walk -/

namespace SWP

private theorem first_multiple {m d : Nat} (hm : 0 < m)
    (cutoff : Nat) (h : m ≤ cutoff*d) :
    ∃ N : Nat, 0 < N ∧ m ≤ N*d ∧ (N-1)*d < m := by
  induction cutoff with
  | zero =>
    rw [Nat.zero_mul] at h
    exact (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hm h)).elim
  | succ k ih =>
    cases Nat.lt_or_ge (k*d) m with
    | inl hl => exact ⟨k+1, Nat.succ_pos k, h, hl⟩
    | inr hg => exact ih hg

/-- For tolerance `u/v`, choose the first sufficient horizon. The strict
bound on `N-1` controls the length of every word in the uniform-time law. -/
theorem exists_walk_horizon {u v : Nat} (a B : Nat) (hu : 0 < u) (hv : 0 < v) :
    ∃ N : Nat, 0 < N ∧ 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u) ∧
      (N-1) * (u*u) < 2 * (a+1) * (B+1) * (v*v) := by
  have hm := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos a))
    (Nat.succ_pos B)) (Nat.mul_pos hv hv)
  refine first_multiple hm (2 * (a+1) * (B+1) * (v*v)) ?_
  have h := Nat.mul_le_mul_left (2 * (a+1) * (B+1) * (v*v))
    (show 1 ≤ u*u from Nat.mul_pos hu hu)
  rw [Nat.mul_one] at h
  exact h

end SWP
