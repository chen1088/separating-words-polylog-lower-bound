import SWP.Foundations.Mathlib.FiniteSets
import SWP.S02Identities.Evaluation

/-! # The minimum size of a separating DFA

For two different words the minimum exists. The prefix automaton for the
first word has one state per prefix and one rejecting sink. -/
namespace SWP

private def prefixStep (u : Word) : Table (Fin (u.length + 2)) := fun i a =>
  if h : i.val < u.length then
    if a = u[i.val] then ⟨i.val + 1, by omega⟩ else ⟨u.length + 1, by omega⟩
  else ⟨u.length + 1, by omega⟩

private theorem prefix_run (u w : Word) (i : Fin (u.length + 2)) :
    (run (prefixStep u) i w).val = u.length ↔ i.val ≤ u.length ∧ u.drop i.val = w := by
  induction w generalizing i with
  | nil =>
    rw [run, List.drop_eq_nil_iff]
    exact le_antisymm_iff
  | cons a w ih =>
    rw [run, ih]
    by_cases h : i.val < u.length
    · rw [List.drop_eq_getElem_cons h]
      by_cases ha : a = u[i.val]
      · simp only [prefixStep, dite_eq_left h, ha, ite_true, Nat.le_of_lt h,
          Nat.succ_le_of_lt h, List.cons.injEq, true_and]
      · simp only [prefixStep, dite_eq_left h, ite_eq_right ha, Nat.not_succ_le_self,
          List.cons.injEq, Ne.symm ha, false_and, and_false]
    · simp [prefixStep, h, List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

def DFA.separates {j : Nat} (M : DFA j) (u v : Word) : Prop :=
  ¬ (M.accepts u ↔ M.accepts v)

theorem prefix_separator {u v : Word} (hne : u ≠ v) :
    ∃ M : DFA (u.length + 2), M.separates u v := by
  let M : DFA (u.length + 2) := ⟨prefixStep u, ⟨0, by omega⟩, fun i => i.val = u.length⟩
  have correct (w : Word) : M.accepts w ↔ u = w := by
    simp [M, DFA.accepts, prefix_run]
  exact ⟨M, fun h => hne ((correct v).mp (h.mp ((correct u).mpr rfl)))⟩

private theorem separator_exists {u v : Word} (hne : u ≠ v) :
    ∃ j, ∃ M : DFA j, M.separates u v :=
  ⟨_, prefix_separator hne⟩

open Classical in
/-- Least state count, with value zero on equal words. -/
noncomputable def sep (u v : Word) : Nat :=
  if h : u ≠ v then Nat.find (separator_exists h) else 0

theorem sep_spec {u v : Word} (hne : u ≠ v) :
    (∃ M : DFA (sep u v), M.separates u v) ∧
      ∀ {j}, ∀ M : DFA j, M.separates u v → sep u v ≤ j := by
  classical
  rw [sep, dite_eq_left hne]
  exact ⟨Nat.find_spec (separator_exists hne),
    fun M h => Nat.find_min' (separator_exists hne) ⟨M, h⟩⟩

theorem hard_iff_lt_sep {u v : Word} {k : Nat} (hne : u ≠ v) :
    Hard k u v ↔ k < sep u v := by
  constructor
  · intro h
    obtain ⟨M, hm⟩ := (sep_spec hne).1
    exact lt_of_not_ge fun le => hm (h _ le M)
  · intro lt j le M
    exact Classical.byContradiction fun hs =>
      (not_le_of_gt lt) (Nat.le_trans ((sep_spec hne).2 M hs) le)

end SWP
