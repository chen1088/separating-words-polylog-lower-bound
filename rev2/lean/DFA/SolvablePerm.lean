import DFA.LayerChain

/-!
# Solvable actions of small degree

The simultaneous descent chain on a solvable group is just the
derived series. Apply the permutation calculation already used
for the action on simple factors. Its only input here is the
composition length bound for primitive permutation groups.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Descent Series Equiv

variable {G X : Type} [Group G] {i j n : ℕ}

attribute [local instance] derivedSeries_normal

lemma dec (h : i≤j) : derivedSeries G j≤derivedSeries G i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [derivedSeries_succ]
    exact (Subgroup.commutator_le_left _ _).trans ih

lemma twice (G : Type) [Group G] (i j : ℕ) :
    (derivedSeries (derivedSeries G i) j).map (derivedSeries G i).subtype=
      derivedSeries G (i+j) := by
  induction j with
  | zero =>
    rw [derivedSeries_zero,← MonoidHom.range_eq_map,Subgroup.range_subtype,Nat.add_zero]
  | succ j ih =>
    rw [derivedSeries_succ,Subgroup.map_commutator,ih,← Nat.add_assoc,derivedSeries_succ]

variable [IsSolvable G]

lemma rest_all (A : Subgroup G) : rest A=A := by
  apply le_antisymm (rest_le _)
  intro x hx
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  intro T _ _ _ na p onto
  obtain ⟨u,v,ne⟩ := na
  exact False.elim (ne (IsSimpleGroup.comm_iff_isSolvable.mpr (solvable_of_surjective onto) u v))

theorem chain : Rapid (derivedSeries G) := by
  have same : stage G=derivedSeries G := by
    funext j
    induction j with
    | zero => rfl
    | succ j ih => rw [stage,Series.next,rest_all,ih,derivedSeries_succ]
  rw [← same]
  exact rapid G

theorem permutation [Fintype X] (length : CoarseLength) (p : G →* Perm X)
    (small : Fintype.card X≤2^n) {g : G} (h : g∈derivedSeries G (128*n)) : p g=1 := by
  let e := Fintype.equivFin X
  let f : G →* Perm (Fin (Fintype.card X)) :=
    ⟨⟨fun x => e.permCongr (p x),by ext; simp [permCongr]⟩,
      fun x y => by ext; simp [permCongr]⟩
  have le : longTime 7 (Fintype.card X)≤128*n := by
    have a := Nat.log_mono_right (b:=2) small
    rw [Nat.log_pow (by decide : 1<2)] at a
    unfold longTime timeFor
    omega
  have eq := chain.permutations length _ 0 (f.comp (derivedSeries G 0).subtype)
    ⟨g,Subgroup.mem_top _⟩ (dec (by omega) h)
  apply e.permCongr.injective
  change f g=_
  change f g=1 at eq
  rw [eq]
  ext
  simp [permCongr]

end
end DFA.Revision.Solvable
