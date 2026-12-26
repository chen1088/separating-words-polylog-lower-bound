import DFA.SeriesCount
import DFA.QuotientBlocks

/-!
# Composition length under maps

Use the least length of a series with simple successive quotients.
Only upper bounds are needed, so uniqueness of composition length
is unnecessary.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent
variable {G H T : Type} [Group G] [Group H] [Group T] {c : ℕ}

theorem exists_series (G : Type) [Group G] [Finite G] : ∃ c, Factors G c := by
  letI := Fintype.ofFinite G
  obtain ⟨n,_,h⟩ := finite_factors G Nat.lt_two_pow_self.le
  exact ⟨n,h⟩

def len (G : Type) [Group G] [Finite G] := Nat.find (exists_series G)

lemma series (G : Type) [Group G] [Finite G] : Factors G (len G) :=
  Nat.find_spec (exists_series G)

lemma minimal [Finite G] (h : Factors G c) : len G ≤ c := Nat.find_min' (exists_series G) h

lemma small [Finite G] [Subsingleton G] : len G=0 := Nat.eq_zero_of_le_zero (minimal (.trivial _))

lemma simple [Finite G] [IsSimpleGroup G] : len G ≤ 1 := by
  letI := Fintype.ofFinite G
  haveI : Subsingleton (MonoidHom.id G).ker := ⟨fun x y =>
    Subtype.ext ((show x.val=1 from x.property).trans (show y.val=1 from y.property).symm)⟩
  exact minimal (.next (MonoidHom.id G) surjective_id (.trivial _))

lemma size_of_series [fin : Finite G] (h : Factors G c) : 2^c ≤ Nat.card G := by
  revert fin
  induction h with
  | trivial G =>
    intro _
    rw [pow_zero]
    exact Nat.card_pos
  | @next G S _ _ _ _ f onto c _ ih =>
    intro _
    letI := Fintype.ofFinite G
    have a := ih
    rw [Nat.card_eq_fintype_card] at a
    rw [Nat.card_eq_fintype_card,factor_size f onto,pow_succ']
    exact Nat.mul_le_mul Fintype.one_lt_card a

lemma by_order (G : Type) [Group G] [Finite G] : len G ≤ Nat.log 2 (Nat.card G) :=
  Nat.le_log_of_pow_le (by decide) (size_of_series (series G))

lemma by_size [Finite G] (le : Nat.card G ≤ 2^c) : len G ≤ c :=
  (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((size_of_series (series G)).trans le)

lemma quotient [Finite G] [Finite H] (f : G →* H) (onto : Surjective f) : len H ≤ len G := by
  obtain ⟨c,le,h⟩ := (series G).image f onto
  exact (minimal h).trans le

lemma subnormal [Finite G] [Finite H] (f : G →* H) (inj : Injective f)
    (h : Below ⊤ f.range) : len G ≤ len H := by
  obtain ⟨c,le,r⟩ := sub_series (series H) f inj h
  exact (minimal r).trans le

lemma normal [Finite G] (N : Subgroup G) [N.Normal] : len N ≤ len G :=
  subnormal _ N.subtype_injective (by
    rw [Subgroup.range_subtype]
    exact .step .same le_top Subgroup.le_normalizer_of_normal)

lemma same [Finite G] [Finite H] (e : G ≃* H) : len G=len H :=
  le_antisymm (quotient e.symm.toMonoidHom e.symm.surjective) (quotient e.toMonoidHom e.surjective)

lemma via_series [Finite G] (s : Factors H c) (f : G →* H) (onto : Surjective f) :
    len G ≤ c + len f.ker := by
  induction s generalizing G with
  | trivial H =>
    rw [zero_add]
    exact quotient f.ker.subtype (fun x => ⟨⟨x,Subsingleton.elim _ _⟩,rfl⟩)
  | @next H T _ _ _ _ π sur n _ ih =>
    let h := π.comp f
    let i := (f.comp h.ker.subtype).codRestrict π.ker (fun x => x.property)
    have oi : Surjective i := by
      intro y
      obtain ⟨x,e⟩ := onto y.val
      have hx : x ∈ h.ker := by
        change π (f x)=1
        rw [e]
        exact y.property
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩
    let k := (h.ker.subtype.comp i.ker.subtype).codRestrict f.ker
      (fun x => MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)))
    have bk : Bijective k := by
      refine ⟨fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) e)),?_⟩
      intro x
      have hx : x.val ∈ h.ker := by
        change π (f x.val)=1
        rw [MonoidHom.mem_ker.mp x.property,map_one]
      exact ⟨⟨⟨x.val,hx⟩,Subtype.ext (MonoidHom.mem_ker.mp x.property)⟩,rfl⟩
    have a := ih i oi
    rw [same (MulEquiv.ofBijective k bk)] at a
    have b := minimal (Factors.next h (sur.comp onto) (series h.ker))
    omega

lemma extension [Finite G] [Finite H] (f : G →* H) (onto : Surjective f) :
    len G ≤ len H + len f.ker := via_series (series H) f onto

scoped instance range_finite [Finite G] (f : G →* H) : Finite f.range :=
  Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective

def price [Finite G] (f : G →* H) := len f.range

lemma split [Finite G] (f : G →* H) : len G ≤ price f + len f.ker := by
  have a := extension _ f.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict] at a
  exact a

lemma through [Finite G] {f : G →* H} {g : G →* T} (h : f.ker ≤ g.ker) :
    price g ≤ price f := by
  obtain ⟨p,hp,_⟩ := DiameterProof.Cubic.Factors.factors (f:=f) g.rangeRestrict_surjective
    (by rw [MonoidHom.ker_rangeRestrict]; exact h)
  exact quotient p hp

lemma within [Finite G] (f : G →* H) : price f ≤ len G := quotient _ f.rangeRestrict_surjective

lemma restrict [Finite G] (f : G →* H) (N : Subgroup G) [N.Normal] :
    price (f.comp N.subtype) ≤ price f := by
  let g := f.rangeRestrict.comp N.subtype
  have a : g.range.Normal := by
    rw [show g=f.rangeRestrict.comp N.subtype from rfl,MonoidHom.range_comp,
      Subgroup.range_subtype]
    exact Subgroup.Normal.map inferInstance _ f.rangeRestrict_surjective
  exact (through (f:=g) (g:=f.comp N.subtype)
    (fun _ hx => MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))).trans
    (normal g.range)

end
end DFA.Revision.Composition
