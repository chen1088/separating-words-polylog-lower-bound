import SWP.S02Identities.PairEncoding

/-! # The exact number of sweep updates in Lemma 2.9

For positive q the ceiling of 2 log₂ q is the least j with q² ≤ 2^j.
Rounding after squaring can save one update at nondyadic degrees.
-/
namespace SWP
namespace Exact
variable {n q j : Nat}

def binaryCeiling : Nat → Nat
  | 0 => 0
  | n+1 => let i := binaryCeiling n
           if n+1 ≤ 2^i then i else i+1

theorem ceiling_spec (n : Nat) :
    n ≤ 2^(binaryCeiling n) ∧ ∀ j, n ≤ 2^j → binaryCeiling n ≤ j := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [binaryCeiling]
    dsimp only
    by_cases h : n+1 ≤ 2^(binaryCeiling n)
    · rw [ite_eq_left h]
      exact ⟨h,fun j hj => ih.2 j (Nat.le_of_succ_le hj)⟩
    · rw [ite_eq_right h]
      constructor
      · rw [Nat.pow_succ,Nat.mul_comm,Nat.two_mul]
        exact Nat.add_le_add ih.1 (Nat.pow_pos (by decide))
      · intro j hj
        rcases Nat.eq_or_lt_of_le (ih.2 j (Nat.le_of_succ_le hj)) with e | lt
        · rw [e] at h; exact (h hj).elim
        · exact lt

def updates (q : Nat) := binaryCeiling (q*q)

theorem updates_le : updates q ≤ j ↔ q*q ≤ 2^j :=
  ⟨fun le => Nat.le_trans (ceiling_spec _).1 (Nat.pow_le_pow_right (by decide) le),
    (ceiling_spec _).2 _⟩

theorem exact_updates (q : Nat) :
    q*q ≤ 2^(updates q) ∧ ∀ j, j < updates q → 2^j < q*q :=
  ⟨(ceiling_spec _).1,fun _ lt => Nat.lt_of_not_ge fun le =>
    Nat.not_lt_of_ge (updates_le.mpr le) lt⟩

theorem enough (q : Nat) : q*q < Width.twos (updates q) 2 := by
  rw [twos_eq_power,Nat.two_mul]
  exact Nat.lt_of_le_of_lt (exact_updates q).1 (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))

end Exact
end SWP
