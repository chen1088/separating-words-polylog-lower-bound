import DFA.Epochs

/-!
# Subgroups at the next index threshold

Choose the last subgroup of small index and take one maximal
subgroup inside it. This implements the grouping of consecutive
small refinements, without choosing a chain of partitions.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Equiv Descent MulAction Subgroup
attribute [local instance] Socle.finite_subgroups
variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {n t : ℕ}

lemma index_pos (K : Subgroup G) : 0<K.index := by
  rw [index_eq_card]
  exact Nat.card_pos

lemma coset (K : Subgroup G) :
    ∃ q : G →* Sym K.index, ∃ x,
      (∀ y, ∃ g, q g x=y) ∧ (∀ g, q g x=x ↔ g∈K) := by
  letI := Fintype.ofFinite (G ⧸ K)
  let e : (G ⧸ K) ≃ Fin K.index :=
    Fintype.equivFinOfCardEq (by rw [index_eq_card,Nat.card_eq_fintype_card])
  let q := (Descent.rename e).toMonoidHom.comp (toPermHom G (G ⧸ K))
  let x := e (↑(1:G) : G ⧸ K)
  have h (g) : q g x=e (g : G ⧸ K) := by
    change e (g • e.symm (e (↑(1:G) : G ⧸ K)))=_
    rw [e.symm_apply_apply]
    change e (↑(g*1) : G ⧸ K)=_
    rw [mul_one]
  refine ⟨q,x,?_,?_⟩
  · intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨g,h g⟩
  intro g
  rw [h,show x=e _ from rfl,e.injective.eq_iff,eq_comm,QuotientGroup.eq,inv_one,one_mul]

omit [Finite G] in
lemma coset_primitive (maximal : IsCoatom K) {q : G →* Sym n} {x : Fin n}
    (tr : ∀ y, ∃ g, q g x=y) (fix : ∀ g, q g x=x ↔ g∈K) :
    Primitive q.range.subtype := by
  constructor
  · intro a b
    obtain ⟨g,rfl⟩ := tr a
    obtain ⟨f,rfl⟩ := tr b
    refine ⟨q.rangeRestrict (f*g⁻¹),?_⟩
    change q (f*g⁻¹) (q g x)=q f x
    rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_apply_self]
  rintro ⟨d,lo,hi,p,b,onto,eq⟩
  let f := p.comp q.rangeRestrict
  have moves (g : G) (a : Fin n) : b (q g a)=f g (b a) := eq (q.rangeRestrict g) a
  let L := (stabilizer (Sym d) (b x)).comap f
  have sub : K≤L := by
    intro g hg
    change f g (b x)=b x
    rw [← moves,(fix g).mpr hg]
  rcases sub.eq_or_lt with same|strict
  · have inj : Injective b := by
      intro a y e
      obtain ⟨g,rfl⟩ := tr a
      obtain ⟨z,rfl⟩ := tr y
      have m : g⁻¹*z∈L := by
        change f (g⁻¹*z) (b x)=b x
        rw [map_mul,map_inv,Perm.mul_apply,← moves,← e,moves,Perm.inv_apply_self]
      have r := (fix _).mpr (same.ge m)
      rw [map_mul,map_inv,Perm.mul_apply] at r
      have m := congrArg (q g) r
      rw [Perm.apply_inv_self] at m
      exact m.symm
    have u := Fintype.card_le_of_injective b inj
    rw [Fintype.card_fin,Fintype.card_fin] at u
    omega
  have top := maximal.2 _ strict
  have single (y : Fin d) : y=b x := by
    obtain ⟨a,rfl⟩ := onto y
    obtain ⟨g,rfl⟩ := tr a
    rw [moves]
    exact (show g∈L from top.ge (mem_top _))
  haveI : Subsingleton (Fin d) := ⟨fun y z => (single y).trans (single z).symm⟩
  have h := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin d))
  rw [Fintype.card_fin] at h
  omega

lemma last_small (K : Subgroup G) (p : 0<t) :
    ∃ B : Subgroup G, K≤B ∧ B.index<2^t ∧
      ∀ J : Subgroup B, K.subgroupOf B≤J → J≠⊤ → 2^t ≤ J.index*B.index := by
  let s := {B : Subgroup G | K≤B ∧ B.index<2^t}
  have ex : s.Nonempty := ⟨⊤,le_top,by rw [index_top]; exact Nat.one_lt_two_pow p.ne'⟩
  obtain ⟨B,⟨l,small⟩,min⟩ := Set.Finite.exists_minimal_wrt id s (Set.toFinite _) ex
  refine ⟨B,l,small,?_⟩
  intro J h ne
  by_contra! low
  have m : J.map B.subtype∈s := by
    refine ⟨?_,by rwa [index_map_subtype]⟩
    exact (map_subgroupOf_eq_of_le l).symm.le.trans (map_mono h)
  have e : B=J.map B.subtype := min _ m (map_subtype_le _)
  exact ne (map_injective B.subtype_injective (e.symm.trans
    (by rw [← MonoidHom.range_eq_map,range_subtype])))

lemma next_maximal (K : Subgroup G) (ne : K≠⊤) :
    ∃ J, K≤J ∧ IsCoatom J := by
  let s := {J : Subgroup G | K≤J ∧ J≠⊤}
  obtain ⟨J,⟨sub,proper⟩,h⟩ := Set.Finite.exists_maximal_wrt id s (Set.toFinite _)
    ⟨_,le_rfl,ne⟩
  refine ⟨J,sub,proper,fun V l => ?_⟩
  exact of_not_not fun c => l.ne (h _ ⟨sub.trans l.le,c⟩ l.le)

end
end DFA.Revision
