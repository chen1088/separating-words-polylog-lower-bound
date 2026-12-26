import SWP.Foundations.WordLemmas

namespace SWP

/-- Insert W at all boundaries, including the two ends (also for []). -/
def code (W : Word) : Word → Word
  | [] => W
  | a :: u => W ++ (a :: code W u)

theorem code_length (W u : Word) :
    (code W u).length = W.length + u.length * (W.length + 1) := by
  induction u with
  | nil => change W.length = W.length + 0 * (W.length + 1); rw [Nat.zero_mul]; rfl
  | cons a u ih =>
    rw [code, len_append, List.length_cons, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm W.length (u.length * (W.length + 1)), Nat.add_assoc (u.length * (W.length + 1))]

private theorem longer (W : Word) (a : Letter) (u : Word) : W ≠ W ++ (a :: u) := by
  intro e
  have he := congrArg List.length e
  rw [len_append, List.length_cons] at he
  exact Nat.not_succ_le_self W.length (Nat.le_trans
    (Nat.succ_le_succ (Nat.le_add_right W.length u.length)) (Nat.le_of_eq he.symm))

theorem code_injective (W : Word) {u v : Word} (e : code W u = code W v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => exact (longer W b (code W v) e).elim
  | cons a u ih =>
    cases v with
    | nil => exact (longer W a (code W u) e.symm).elim
    | cons b v =>
      have he : a :: code W u = b :: code W v := strip_left W e
      obtain ⟨rfl, h⟩ := List.cons.inj he
      rw [ih h]

/-- A table s simulating aW on the image of W suffices. -/
theorem run_code {Q : Type} {t s : Table Q} {W : Word}
    (hs : ∀ (p : Q) (a : Letter), s (run t p W) a = run t (t (run t p W) a) W)
    (p : Q) (u : Word) : run t p (code W u) = run s (run t p W) u := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [code, run_append, run, ih, run, hs]

end SWP
