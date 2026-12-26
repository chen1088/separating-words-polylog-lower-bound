import SWP.Foundations.WordLemmas
namespace SWP
variable {k : Nat} {u v : Word}

theorem TIdentity.pad (h : TIdentity k u v) (z : Word) :
    TIdentity k (u ++ z) (v ++ z) := by
  constructor
  · intro e
    have he := congrArg List.length e
    rw [len_append, len_append] at he
    exact h.1 (prefix_eq (cancel_nat he) e)
  · intro t p
    rw [run_append, run_append, h.2 t p]

theorem exchange (h : TIdentity k u v) (hl : u.length = v.length) (z : Word) :
    TIdentity k (u ++ v ++ z) (v ++ u ++ z) ∧ Balanced (u ++ v ++ z) (v ++ u ++ z) := by
  constructor
  · apply TIdentity.pad
    constructor
    · exact fun e => h.1 (prefix_eq hl e)
    · intro t p
      rw [run_append, run_append, h.2 t p, h.2 t (run t p v)]
  · intro a
    rw [count_append, count_append, count_append, count_append, Nat.add_comm (occurrences a u)]
end SWP
