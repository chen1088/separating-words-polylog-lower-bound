import DFA.SecondColumn

/-!
# Reducing the full isometry group

Fix the chosen hyperbolic pairs in order. At each pair the
previously fixed coordinates are orthogonal to all the remaining
ones. At most two basis vectors are left for the remainder.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Group G]
  {τ : G →* Square I F} {H : Geometry I F} {k : ℕ}

structure Hyperbolic (H : Geometry I F) (k : ℕ) where
  order : Order I (2*k)
  pairs : ∀ n<k, H.Pair (order.name (2*n)) (order.name (2*n+1))

namespace Hyperbolic
variable (D : Hyperbolic H k) {n : ℕ}

omit [Fintype I] in
lemma partners (hn : n<k) :
    H.Partners (earlier D.order.name (2*n)) (D.order.name (2*n)) (D.order.name (2*n+1)) := by
  refine ⟨D.pairs n hn,D.order.fresh _ (by omega),?_⟩
  rintro ⟨i,hi,e⟩
  exact D.order.fresh (2*n+1) (by omega) ⟨i,by omega,e⟩

omit [Fintype I] in
lemma clean (hn : n<k) : H.Split (earlier D.order.name (2*n)) := by
  rintro _ ⟨i,hi,rfl⟩ t ht
  let m := i/2
  have before : m<n := by unfold m; omega
  have fst : t≠D.order.name (2*m) := fun e => ht ⟨_,by omega,e.symm⟩
  have snd : t≠D.order.name (2*m+1) := fun e => ht ⟨_,by omega,e.symm⟩
  have zero := (D.pairs m (before.trans hn)).side _ fst snd
  rcases (show i=2*m ∨ i=2*m+1 by unfold m; omega) with h|h
  · rw [h]; exact zero.1
  rw [h]; exact zero.2

theorem reduce [Fintype F] (D : Hyperbolic H k) (full : H.Full τ) :
    Nonempty (Reduction τ (2*k) (64*pace I F)) := by
  apply D.order.reduce
  intro i hi
  let n := i/2
  have before : n<k := by unfold n; omega
  rcases (show i=2*n ∨ i=2*n+1 by unfold n; omega) with h|h
  · rw [h]
    exact (D.partners before).first_trials full (D.clean before)
  rw [h,earlier_succ]
  exact (D.partners before).second_trials full

end Hyperbolic

/-- Natural coordinates for a general linear group or a full
classical isometry group. -/
def Ambient (τ : G →* Square I F) :=
  FullLinear τ ∨ ∃ (H : Geometry I F) (k : ℕ),
    2*k≤Fintype.card I ∧ Nonempty (Hyperbolic H k) ∧ H.Full τ

theorem Ambient.reduce [Fintype F] (h : Ambient τ) (pos : 0<Fintype.card I) :
    ∃ l≤Fintype.card I, Nonempty (Reduction τ l (64*pace I F)) := by
  rcases h with linear|⟨_,k,le,⟨D⟩,full⟩
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
    exact ⟨_,le_rfl,Pivot.reduce linear i⟩
  exact ⟨_,le,D.reduce full⟩

end
end DFA.Revision.MatrixGroup
