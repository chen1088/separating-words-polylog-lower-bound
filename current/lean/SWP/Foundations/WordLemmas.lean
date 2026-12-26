import SWP.Foundations.Words
namespace SWP

theorem len_append (u v : Word) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a u ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem cancel_nat {m n z : Nat} (h : m + z = n + z) : m = n := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (congrArg Nat.pred h)

theorem count_append (a : Letter) (u v : Word) :
    occurrences a (u ++ v) = occurrences a u + occurrences a v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    change occurrences a (b :: (u ++ v)) = _
    rw [occurrences, occurrences, ih, Nat.add_assoc, Nat.add_comm (occurrences a v),
        ← Nat.add_assoc]

theorem prefix_eq {u v z t : Word} (hl : u.length = v.length) (e : u ++ z = v ++ t) :
    u = v := by
  have h := congrArg (List.take u.length) e
  rw [List.take_left, hl, List.take_left] at h
  exact h

theorem strip_left (w : Word) {u v : Word} (e : w ++ u = w ++ v) : u = v := by
  induction w with
  | nil => exact e
  | cons a w ih => exact ih (List.cons.inj e).2

theorem suffix_length {m n : Nat} (h : m ≤ n) : ∃ z : Word, m + z.length = n := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | step _ ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨Letter.x :: z, congrArg Nat.succ hz⟩

end SWP
