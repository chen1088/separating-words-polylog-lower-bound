import SWP.S03GroupWords.SimpleGroups.SupportSize

/-! # Counting distinct entries in a list of points -/

namespace SWP.Down

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Extract (Cell)
variable {d i e t P : Nat} {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W] {h : W}

section

variable {xs : List (Fin d)}

def listed (i : Fin d) : (xs : List (Fin d)) → Decidable (i ∈ xs)
  | [] => .isFalse (fun h => nomatch h)
  | x::xs =>
    if e : i = x then .isTrue (e.symm ▸ List.Mem.head _) else
    match listed i xs with
    | .isTrue h => .isTrue (.tail _ h)
    | .isFalse h => .isFalse (by
        intro h'
        cases h' with
        | head => exact e rfl
        | tail _ t => exact h t)

def used (xs : List (Fin d)) : Cell d := ⟨fun x => x ∈ xs,fun i => listed i xs⟩

theorem count (xs : List (Fin d)) : (used xs).size ≤ xs.length := by
  induction xs with
  | nil =>
    exact Nat.le_of_eq (card_zero (P:=(used ([] : List (Fin d))).has) (fun i h => nomatch h))
  | cons x xs ih =>
    have add := card_split (P:=(used (x::xs)).has) (Q:=(used xs).has) (fun _ h => .tail _ h)
    have le : coreCard (fun i => (used (x::xs)).has i ∧ ¬(used xs).has i) ≤
        coreCard (fun i => i = x) := by
      apply card_mono
      rintro i ⟨h,e⟩
      cases h with
      | head => rfl
      | tail _ t => exact (e t).elim
    rw [card_single x (fun _ => Iff.rfl)] at le
    unfold Cell.size
    rw [← add]
    exact Nat.add_le_add ih le

end

end SWP.Down

namespace SWP.Tuple

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Extract (Cell)
variable {m : Nat}

theorem outside {X : Cell m} (lt : X.size < m) : ∃ i, ¬X.has i := by
  rcases casesOf (fun i => ¬X.has i) with h|h
  · exact h
  have e := card_full (P:=X.has) (fun i => Decidable.byContradiction (h i))
  exact (Nat.ne_of_lt lt e).elim

end SWP.Tuple
