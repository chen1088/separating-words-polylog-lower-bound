import DFA.PrefixImages
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Joining cycles by exchanging successors

Maximize the size of the cycle of a distinguished point among
allowed permutations. If exchanging two successors is allowed,
the exchange cannot join that cycle to another one.
-/
namespace DFA.Revision.Tour
noncomputable section
open Classical Equiv Equiv.Perm Finset
variable {V : Type} [Fintype V] [DecidableEq V] {g : Perm V} {x y z : V}

lemma crossed (diff : ¬g.SameCycle x y) (right : g.SameCycle y z) :
    (g * swap x y).SameCycle x z := by
  let h := g * swap x y
  have first : h.SameCycle x (g y) := by
    have p := (SameCycle.refl h x).apply_right
    rwa [show h x=g y by simp [h]] at p
  obtain ⟨i,rfl⟩ := right.apply_left.exists_nat_pow_eq
  clear right
  induction i with
  | zero => exact first
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply]
    by_cases e : (g^i) (g y)=y
    · rw [e]; exact first
    have n : (g^i) (g y)≠x := by
      intro eq
      apply diff
      rw [← eq]
      exact ((SameCycle.refl g y).apply_right.pow_right).symm
    have p := ih.apply_right
    rwa [Perm.mul_apply,swap_apply_of_ne_of_ne n e] at p

def loop (g : Perm V) (x : V) : Finset V := univ.filter (g.SameCycle x)

omit [DecidableEq V] in
lemma at_loop : z∈loop g x ↔ g.SameCycle x z := by simp [loop]

lemma grows {o : V} (hx : g.SameCycle o x) (hy : ¬g.SameCycle o y) :
    (loop g o).card < (loop (g * swap x y) o).card := by
  have d : ¬g.SameCycle x y := fun e => hy (hx.trans e)
  have visit (t) (h : g.SameCycle o t) : (g * swap x y).SameCycle y t := by
    rw [swap_comm]
    exact crossed (fun e => d e.symm) (hx.symm.trans h)
  have sub : loop g o ⊆ loop (g * swap x y) o :=
    fun t ht => at_loop.mpr ((visit o .rfl).symm.trans (visit t (at_loop.mp ht)))
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨y,at_loop.mpr (visit o .rfl).symm,fun h => hy (at_loop.mp h)⟩)

theorem maximal (A : Perm V → Prop) (h : ∃ g, A g) (o : V) :
    ∃ g, A g ∧ ∀ x y, g.SameCycle o x → A (g * swap x y) → g.SameCycle o y := by
  obtain ⟨f,hf⟩ := h
  let s := univ.filter A
  have in_s (v) : v∈s ↔ A v := by simp [s]
  obtain ⟨g,hg,best⟩ := exists_max_image s (fun v => (loop v o).card) ⟨f,(in_s _).mpr hf⟩
  refine ⟨g,(in_s _).mp hg,?_⟩
  intro x y hx ok
  exact of_not_not (fun hy => not_lt_of_ge (best _ ((in_s _).mpr ok)) (grows hx hy))

lemma time (all : ∀ t, g.SameCycle x t) (v : V) :
    ∃ i<Fintype.card V, (g^i) x=v := by
  by_cases fix : g x=x
  · exact ⟨0,Fintype.card_pos_iff.mpr ⟨v⟩,(all v).eq_of_left fix⟩
  have cycle : g.IsCycle := ⟨x,fix,fun _ _ => all _⟩
  obtain ⟨i,hi,e⟩ := (all v).exists_pow_eq'
  exact ⟨i,hi.trans_le (cycle.orderOf.le.trans (card_le_univ _)),e⟩

end
end DFA.Revision.Tour
