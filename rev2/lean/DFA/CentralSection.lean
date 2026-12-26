import DFA.NaturalRows

/-!
# Passing a simple central quotient to a second derived group

A nonabelian image of a central extension of a simple group still
has that simple central quotient. This permits the removal of the
radical of the polar form before the reader is constructed.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
variable {H G J K T U : Type} [Group H] [Group G] [Group J] [Group K]
  [Group T] [Group U] [IsSimpleGroup T]

lemma center_kernel {p : H →* T} (onto : Surjective p) (nt : Nonabelian T) :
    Subgroup.center H ≤ p.ker := by
  intro x hx
  have h : p x∈Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z,rfl⟩ := onto y
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx z]
  rcases (show (Subgroup.center T).Normal from inferInstance).eq_bot_or_eq_top with bot|top
  · rwa [bot,Subgroup.mem_bot] at h
  obtain ⟨a,b,w⟩ := nt
  exact (w (Subgroup.mem_center_iff.mp (top.symm ▸ Subgroup.mem_top b) a)).elim

lemma project (c : Projective H T) (f : H →* G) (onto : Surjective f)
    (na : Nonabelian G) : Projective G T := by
  obtain ⟨p,sur,z⟩ := c
  have le : f.ker ≤ p.ker := by
    rcases (f.normal_ker.map p sur).eq_bot_or_eq_top with bot|top
    · exact (f.ker.map_eq_bot_iff).mp bot
    obtain ⟨a,b,w⟩ := na
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    obtain ⟨u,hu,h⟩ := show p y∈f.ker.map p from top.symm ▸ Subgroup.mem_top _
    have central : y*u⁻¹∈Subgroup.center H := z (by rw [MonoidHom.mem_ker,map_mul,map_inv,h,
      mul_inv_cancel])
    have e := congrArg f (Subgroup.mem_center_iff.mp central x)
    simp only [map_mul,map_inv,MonoidHom.mem_ker.mp hu,inv_one,mul_one] at e
    exact (w e).elim
  let q := f.liftOfRightInverseAux (surjInv onto) (rightInverse_surjInv onto) p le
  have key (x) : q (f x)=p x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  refine ⟨q,?_,?_⟩
  · intro t
    obtain ⟨x,rfl⟩ := sur t
    exact ⟨_,key x⟩
  intro y hy
  obtain ⟨x,rfl⟩ := onto y
  rw [MonoidHom.mem_ker,key] at hy
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨u,rfl⟩ := onto g
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp (z hy) u]

lemma unique [IsSimpleGroup U] (c : Projective H T) (d : Projective K U)
    (e : H ≃* K) (na : Nonabelian U) : Nonempty (T ≃* U) := by
  obtain ⟨q,hq,_⟩ := d
  obtain ⟨p,hp,_⟩ := project c (q.comp e.toMonoidHom) (hq.comp e.surjective) na
  exact ⟨(MulEquiv.ofBijective p ⟨simple_injective p hp,hp⟩).symm⟩

lemma restrict_second (c : Projective H T) (nt : Nonabelian T)
    (j : H →* J) : Projective ((derivedSeries J 2).comap j) T := by
  obtain ⟨p,sur,k⟩ := c
  let S := (derivedSeries J 2).comap j
  have l : derivedSeries H 2 ≤ S := Subgroup.map_le_iff_le_comap.mp
    (map_derivedSeries_le_derivedSeries j 2)
  have h : (derivedSeries H 2).map p=⊤ := by
    rw [map_derivedSeries_eq sur,IsSimpleGroup.derivedSeries_succ,Series.perfect nt]
  refine ⟨p.comp S.subtype,?_,restrict_kernel p k _ S.subtype_injective⟩
  intro x
  obtain ⟨y,hy,e⟩ := show x∈(derivedSeries H 2).map p from h.symm ▸ Subgroup.mem_top _
  exact ⟨⟨y,l hy⟩,e⟩

lemma descend (c : Projective H T) (nt : Nonabelian T)
    (j : H →* J) (le : derivedSeries J 2≤j.range)
    (f : J →* G) (onto : Surjective f) (na : Nonabelian (derivedSeries G 2)) :
    Projective (derivedSeries G 2) T := by
  let S := (derivedSeries J 2).comap j
  let q := ((f.comp j).comp S.subtype).codRestrict (derivedSeries G 2) (fun x =>
    map_derivedSeries_le_derivedSeries f 2 ⟨j x.val,x.property,rfl⟩)
  apply project (restrict_second c nt j) q _ na
  intro z
  obtain ⟨x,hx,e⟩ := show z.val∈(derivedSeries J 2).map f from
    (map_derivedSeries_eq onto 2).symm ▸ z.property
  obtain ⟨y,rfl⟩ := le hx
  exact ⟨⟨y,hx⟩,Subtype.ext e⟩

omit [IsSimpleGroup T] in
lemma reaches {A : Type} [CommGroup A] (i : K →* J) (d : J →* A)
    (h : d.ker ≤ i.range) :
    derivedSeries J 2 ≤ (i.comp (commutator K).subtype).range := by
  have a : commutator J ≤ i.range := (Abelianization.commutator_subset_ker d).trans h
  rw [MonoidHom.range_comp,Subgroup.range_subtype,commutator_def,Subgroup.map_commutator,
    ← MonoidHom.range_eq_map]
  exact Subgroup.commutator_mono a a

end
end DFA.Revision.ClassicalData
