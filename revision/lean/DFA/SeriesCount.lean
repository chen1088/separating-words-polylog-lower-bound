import DFA.FirstVisits

/-!
# Two consequences of a composition series

Subnormal subgroups have no greater length. A family of pairwise
commuting, subnormal nonabelian groups has size at most the length,
since at most one can be visible in each simple quotient.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Descent Sampling Socle Finset

variable {G S A I : Type} [Group G] [Group S] [Group A] {c : ℕ}

theorem sub_series (series : Factors G c) (f : A →* G)
    (inj : Injective f) (sub : Below ⊤ f.range) : ∃ d ≤ c, Factors A d := by
  induction series generalizing A with
  | trivial G =>
    haveI : Subsingleton A := ⟨fun x y => inj (Subsingleton.elim _ _)⟩
    exact ⟨0,le_rfl,.trivial A⟩
  | @next G T _ _ _ _ π onto c _ ih =>
    let q := π.comp f
    let i := (f.comp q.ker.subtype).codRestrict π.ker (fun x => x.property)
    have one : Injective i := fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
    have ran : i.range=f.range.comap π.ker.subtype := by
      apply Subgroup.ext
      intro z
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,rfl⟩
      rintro ⟨x,h⟩
      have e : f x=z.val := h
      have m : x∈q.ker := by
        change f x∈π.ker
        rw [e]
        exact z.property
      exact ⟨⟨x,m⟩,Subtype.ext e⟩
    have h := sub.pull π.ker.subtype
    rw [Subgroup.comap_top,← ran] at h
    obtain ⟨d,le,rest⟩ := ih i one h
    rcases (sub.project π onto).dichotomy with zero|full
    · have sur : Surjective q.ker.subtype := fun x => ⟨⟨x,zero x⟩,rfl⟩
      obtain ⟨n,small,s⟩ := rest.image _ sur
      exact ⟨n,small.trans (le.trans (Nat.le_succ _)),s⟩
    exact ⟨d+1,Nat.succ_le_succ le,.next q full rest⟩

variable {V : I → Type} [∀ i, Group (V i)] {s : Finset I}

structure Family (p : ∀ i, V i →* G) (s : Finset I) : Prop where
  inj : ∀ i∈s, Injective (p i)
  sub : ∀ i∈s, Below ⊤ (p i).range
  comm : ∀ i∈s, ∀ j∈s, i≠j → ∀ x y, Commute (p i x) (p j y)

theorem family_size (series : Factors G c) (p : ∀ i, V i →* G)
    (na : ∀ i, Nonabelian (V i)) (simple : ∀ i, IsSimpleGroup (V i)) (h : Family p s) : s.card≤c := by
  induction series generalizing s with
  | trivial G =>
    by_contra! ne
    obtain ⟨i,hi⟩ := card_pos.mp ne
    obtain ⟨x,y,e⟩ := na i
    exact e (h.inj i hi (Subsingleton.elim _ _))
  | @next G T _ _ _ _ π onto c _ ih =>
    let u := s.filter fun i => ∀ x, π (p i x)=1
    have us : u ⊆ s := filter_subset _ _
    have sur (i) (hi : i∈s \ u) : Surjective (π.comp (p i)) := by
      obtain ⟨hi,n⟩ := mem_sdiff.mp hi
      exact ((h.sub i hi).project π onto).dichotomy.resolve_left
        (fun z => n (mem_filter.mpr ⟨hi,z⟩))
    have one : (s \ u).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra ne
      obtain ⟨a,ha⟩ := mem_sdiff.mp hi
      obtain ⟨b,_⟩ := mem_sdiff.mp hj
      have all (x y : T) : x*y=y*x := by
        obtain ⟨z,rfl⟩ := sur i hi x
        obtain ⟨w,rfl⟩ := sur j hj y
        exact ((h.comm i a j b ne z w).map π).eq
      haveI : IsSimpleGroup (V i) := simple i
      have inj : Injective (π.comp (p i)) := by
        apply (MonoidHom.ker_eq_bot_iff _).mp
        apply ((π.comp (p i)).normal_ker.eq_bot_or_eq_top).resolve_right
        intro top
        exact ha (mem_filter.mpr ⟨a,fun x => MonoidHom.mem_ker.mp (top.ge (Subgroup.mem_top x))⟩)
      obtain ⟨x,y,xy⟩ := na i
      apply xy
      apply inj
      rw [map_mul,map_mul,all]
    have restrict (i : I) : ∃ f : V i →* π.ker, i∈u →
        ∀ x, (f x).val=p i x := by
      by_cases a : i∈u
      · exact ⟨(p i).codRestrict _ (mem_filter.mp a).2,fun _ _ => rfl⟩
      exact ⟨1,fun b => (a b).elim⟩
    choose f eq using restrict
    have good : Family f u := by
      refine ⟨?_,?_,?_⟩
      · intro i a x y e
        apply h.inj _ (us a)
        rw [← eq i a,← eq i a,e]
      · intro i a
        have lift : f i = (p i).codRestrict π.ker (mem_filter.mp a).2 :=
          MonoidHom.ext fun x => Subtype.ext (eq i a x)
        rw [lift]
        exact (h.sub _ (us a)).inside _
      intro i a j b ne x y
      apply (show Injective π.ker.subtype from π.ker.subtype_injective)
      rw [map_mul,map_mul]
      change (f i x).val * (f j y).val = (f j y).val * (f i x).val
      rw [eq _ a,eq _ b]
      exact (h.comm i (us a) j (us b) ne x y).eq
    have few := ih f good
    have count := card_sdiff_add_card_eq_card us
    omega

end
end DFA.Revision


namespace DFA.Revision
noncomputable section
open Classical Function Descent Socle

theorem components_le {G : Type} [Group G] [Fintype G] {c : ℕ}
    (red : Reduced G) (series : Factors G c) : Fintype.card (Pieces G) ≤ c := by
  let V := fun a : Pieces G => ↥a.val
  let p := fun a : Pieces G => a.val.subtype
  have fam : Family (V:=V) p Finset.univ := by
    refine ⟨fun i _ => i.val.subtype_injective,?_,?_⟩
    · intro i _
      obtain ⟨N,n,b⟩ := i.property
      rw [show p i=i.val.subtype from rfl,Subgroup.range_subtype]
      exact .step (.step .same n.sub n.norm) b.sub b.norm
    intro i _ j _ ne x y
    have m := i.property.comm j.property (fun e => ne (Subtype.ext e)) x.property
    exact (show Commute y.val x.val from (Subgroup.mem_centralizer_iff.mp m y.val y.property)).symm
  exact Finset.card_univ.symm.le.trans (family_size series p
    (fun i => i.property.nonabelian red) (fun i => i.property.simple) fam)

end
end DFA.Revision
