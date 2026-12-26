import DFA.CentralLayer

/-!
# Choosing the normal subgroup for the linear induction
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Socle Subgroup
variable {G : Type} [Group G] {A : Subgroup G}
attribute [local instance] finite_subgroups

structure Base (A : Subgroup G) : Prop where
  norm : A.Normal
  ab : A ≤ centralizer (A : Set G)
  largest : ∀ D : Subgroup G, D.Normal → D ≤ centralizer (D : Set G) → A≤D → A=D

lemma maximal_base (G : Type) [Group G] [Finite G] : ∃ A : Subgroup G, Base A := by
  let S := {A : Subgroup G | A.Normal ∧ A≤centralizer (A : Set G)}
  have ne : S.Nonempty := ⟨⊥,inferInstance,bot_le⟩
  obtain ⟨A,⟨n,h⟩,max⟩ := Set.Finite.exists_maximal_wrt id S (Set.toFinite _) ne
  exact ⟨A,n,h,fun B m u le => max B ⟨m,u⟩ le⟩

lemma Base.self_center (a : Base A) {N : Subgroup G} [N.Normal]
    (lo : A≤N) (hi : N≤centralizer (A : Set G)) :
    A = N⊓centralizer (N : Set G) := by
  haveI := action_norm N
  apply a.largest
  · infer_instance
  · exact (show N⊓centralizer (N : Set G)≤centralizer (N : Set G) from inf_le_right).trans
      (centralizer_le (show N⊓centralizer (N : Set G) ≤ N from inf_le_left))
  exact le_inf lo (le_centralizer_iff.mp hi)

theorem Base.layer [Finite G] (a : Base A) (ne : ¬centralizer (A : Set G)≤A) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : G →* Q) (B : Subgroup Q) (N : Subgroup G),
      q.ker=A ∧ N.Normal ∧ Layer q B N := by
  letI := a.norm
  let C := centralizer (A : Set G)
  let q := QuotientGroup.mk' A
  have ker : q.ker=A := QuotientGroup.ker_mk' _
  have c : q.ker≤C := ker.le.trans a.ab
  have live : C.map q≠⊥ := fun e => ne (((Subgroup.map_eq_bot_iff _).mp e).trans ker.le)
  have norm := (action_norm A).map q (QuotientGroup.mk'_surjective _)
  obtain ⟨B,sub,h⟩ := has_atom le_top (normalizer_eq_top_iff.mpr norm).ge live
  letI := h.normal
  let N := B.comap q
  have lo : A≤N := ker.ge.trans (ker_le_comap _ _)
  have hi : N≤C := (comap_mono sub).trans (comap_map_eq_self c).le
  refine ⟨G ⧸ A,inferInstance,inferInstance,q,B,N,ker,inferInstance,
    QuotientGroup.mk'_surjective _,rfl,ker.trans (a.self_center lo hi),?_,h⟩
  intro comm
  have eq := a.largest N inferInstance comm lo
  have z : N.map q=⊥ := (Subgroup.map_eq_bot_iff N).mpr (eq.ge.trans ker.ge)
  rw [show N=B.comap q from rfl,map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective A)] at z
  exact h.ne z

end
end DFA.Revision.Composition
