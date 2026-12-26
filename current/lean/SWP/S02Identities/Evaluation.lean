import SWP.Foundations.Words

namespace SWP
variable {j k : Nat} {u v : Word}

private def embed (h : j ≤ k) (p : Fin j) : Fin k :=
  ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩

private def extend (h : j ≤ k) (t : Table (Fin j)) : Table (Fin k) :=
  fun p a => if hp : p.val < j then embed h (t ⟨p.val, hp⟩ a) else p

private theorem run_extend (h : j ≤ k) (t : Table (Fin j)) (p : Fin j) (w : Word) :
    run (extend h t) (embed h p) w = embed h (run t p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have step : extend h t (embed h p) a = embed h (t p a) := by
      unfold extend
      rw [dite_eq_left (show (embed h p).val < j from p.isLt)]
      rfl
    rw [run, step, ih, run]

theorem Agrees.restrict (e : Agrees k u v) (h : j ≤ k) : Agrees j u v := by
  intro t p
  have eq := e (extend h t) (embed h p)
  rw [run_extend, run_extend] at eq
  exact Fin.ext (congrArg (fun q : Fin k => q.val) eq)

/-- `lem:separator-test`: singleton accepting sets detect unequal endpoints. -/
theorem evaluation_test (hne : u ≠ v) : TIdentity k u v ↔ Hard k u v := by
  constructor
  · intro hid j hj M
    unfold DFA.accepts
    rw [hid.2.restrict hj M.step M.start]
  · intro hh
    refine ⟨hne, ?_⟩
    intro t p
    let M : DFA k := ⟨t, p, fun q => run t p u = q⟩
    exact (hh k (Nat.le_refl k) M).mp rfl

end SWP
