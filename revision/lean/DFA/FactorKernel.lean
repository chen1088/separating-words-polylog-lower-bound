import DFA.CubicLift

/-!
# Detecting a nonabelian simple quotient on one factor

If an intersection of normal subgroups is trivial, a nonabelian simple
quotient factors through at least one of the corresponding quotients.
-/
namespace DFA.DiameterProof.Cubic.Factors
noncomputable section
open Classical Function Subgroup Sampling
variable {G A B : Type} [Group G] [Group A] [Group B] {p : G →* A}

lemma factors {f : G →* B} (s : Surjective p) (le : f.ker ≤ p.ker) :
    ∃ v : f.range →* A, Surjective v ∧ ∀ g, v (f.rangeRestrict g)=p g := by
  have inc : f.rangeRestrict.ker ≤ p.ker := by
    intro g hg
    exact le (show f g=1 from congrArg Subtype.val (show f.rangeRestrict g=1 from hg))
  have t := f.rangeRestrict_surjective
  let v := f.rangeRestrict.liftOfRightInverseAux (surjInv t) (rightInverse_surjInv t) p inc
  have eq (g) : v (f.rangeRestrict g)=p g := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  refine ⟨v,?_,eq⟩
  intro a
  obtain ⟨g,rfl⟩ := s a
  exact ⟨_,eq g⟩

lemma size [Finite B] {f : G →* B} (s : Surjective p) (le : f.ker ≤ p.ker) :
    Nat.card A ≤ Nat.card B := by
  obtain ⟨v,sv,_⟩ := factors s le
  exact (Nat.card_le_card_of_surjective v sv).trans
    (Nat.card_le_card_of_injective _ f.range.subtype_injective)

variable [IsSimpleGroup A]

lemma either (s : Surjective p) (M : Subgroup G) [M.Normal] :
    M ≤ p.ker ∨ Surjective (p.comp M.subtype) := by
  rcases (Subgroup.Normal.map (inferInstance : M.Normal) p s).eq_bot_or_eq_top with e|e
  · left
    intro g hg
    have h : p g ∈ M.map p := ⟨g,hg,rfl⟩
    exact mem_bot.mp (e ▸ h)
  right
  intro a
  obtain ⟨g,hg,u⟩ := show a∈M.map p from e.ge (mem_top _)
  exact ⟨⟨g,hg⟩,u⟩

lemma meet (s : Surjective p) (na : Nonabelian A) {M N : Subgroup G} [M.Normal] [N.Normal]
    (a : Surjective (p.comp M.subtype)) (b : Surjective (p.comp N.subtype)) :
    Surjective (p.comp (M⊓N).subtype) := by
  refine (either s (M⊓N)).resolve_left ?_
  intro le
  obtain ⟨x,y,diff⟩ := na
  obtain ⟨g,eg⟩ := a x
  obtain ⟨h,eh⟩ := b y
  have c := commutator_mem_commutator g.property h.property
  have e := MonoidHom.mem_ker.mp (le ⟨commutator_le_left M N c,commutator_le_right M N c⟩)
  rw [map_commutatorElement,show p g.val=x from eg,show p h.val=y from eh] at e
  exact diff (commutatorElement_eq_one_iff_mul_comm.mp e)

lemma one_factor {I : Type} [Fintype I] (s : Surjective p) (na : Nonabelian A)
    (M : I → Subgroup G) (norm : ∀ i, (M i).Normal)
    (joint : ∀ g, (∀ i, g∈M i) → g=1) : ∃ i, M i ≤ p.ker := by
  by_contra! bad
  have all (u : Finset I) : ∃ L : Subgroup G, L.Normal ∧ Surjective (p.comp L.subtype) ∧
      ∀ i∈u, L ≤ M i := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨⊤,inferInstance,?_,by simp⟩
      intro a
      obtain ⟨g,rfl⟩ := s a
      exact ⟨⟨g,mem_top _⟩,rfl⟩
    | @insert i u _ ih =>
      obtain ⟨L,hL,v,le⟩ := ih
      haveI := norm i
      refine ⟨M i ⊓ L,inferInstance,meet s na ((either s (M i)).resolve_left (bad i)) v,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inf_le_left
      exact inf_le_right.trans (le j hj)
  obtain ⟨L,_,v,le⟩ := all Finset.univ
  obtain ⟨x,nx⟩ := exists_ne (1 : A)
  obtain ⟨g,hg⟩ := v x
  have e := joint g.val (fun i => le i (Finset.mem_univ _) g.property)
  exact nx (hg.symm.trans ((congrArg p e).trans (map_one p)))

end
end DFA.DiameterProof.Cubic.Factors
