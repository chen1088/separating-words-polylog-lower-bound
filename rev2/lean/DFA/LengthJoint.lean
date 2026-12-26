import DFA.LengthRules

/-!
# Simultaneous homomorphisms and their kernels
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent Finset
variable {G H T I : Type} [Group G] [Group H] [Group T] [Finite G]
  {V : I → Type} [∀ i, Group (V i)]

lemma zero_price (f : G →* H) (one : ∀ x, f x=1) : price f=0 := by
  have b : Subsingleton f.range := ⟨by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    exact Subtype.ext ((one x).trans (one y).symm)⟩
  exact small

lemma full_price (f : G →* H) (inj : Injective f) : price f=len G := by
  exact same (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ e => inj (congrArg Subtype.val e),f.rangeRestrict_surjective⟩).symm

lemma on_top [Finite H] (f : G →* H) (onto : Surjective f) : price f=len H := by
  have e := MonoidHom.range_eq_top.mpr onto
  exact same (MulEquiv.ofBijective f.range.subtype ⟨f.range.subtype_injective,
    fun x => ⟨⟨x,e.ge (Subgroup.mem_top x)⟩,rfl⟩⟩)

lemma after (f : G →* H) (g : G →* T) :
    price g ≤ price f + price (g.comp f.ker.subtype) := by
  let N := f.ker.map g.rangeRestrict
  letI : N.Normal := f.normal_ker.map _ g.rangeRestrict_surjective
  let p := QuotientGroup.mk' N
  have a := extension p (QuotientGroup.mk'_surjective N)
  rw [show p.ker=N from QuotientGroup.ker_mk' _] at a
  apply a.trans
  apply Nat.add_le_add
  · let u := p.comp g.rangeRestrict
    have onto : Surjective u := (QuotientGroup.mk'_surjective N).comp g.rangeRestrict_surjective
    rw [←on_top u onto]
    apply through
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr (show g.rangeRestrict x∈N from ⟨x,hx,rfl⟩)
  · let v := g.rangeRestrict.comp f.ker.subtype
    have e : v.range=N := by
      rw [show v=g.rangeRestrict.comp f.ker.subtype from rfl,MonoidHom.range_comp,
        Subgroup.range_subtype]
    rw [←e]
    apply through (g:=v)
    intro x hx
    exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))

lemma two (f : G →* H) (g : G →* T) :
    price g ≤ price f + len f.ker :=
  (after f g).trans (Nat.add_le_add_left (within _) _)

theorem joint (s : Finset I) (p : ∀ i, G →* V i) (g : G →* H)
    (h : ∀ x, (∀ i∈s, p i x=1) → g x=1) :
    price g ≤ ∑ i∈s, price (p i) := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    rw [zero_price _ (fun x => h x (by simp)),sum_empty]
  | @insert i s ne ih =>
    rw [sum_insert ne]
    apply (after (p i) g).trans
    apply Nat.add_le_add_left
    let k := (p i).ker
    have a := ih (fun j => (p j).comp k.subtype) (g.comp k.subtype)
      (fun x hx => h x.val (fun j hj => by
        rcases mem_insert.mp hj with rfl|h
        · exact x.property
        exact hx j h))
    exact a.trans (sum_le_sum (fun _ _ => restrict _ _))

theorem subdirect (s : Finset I) (p : ∀ i, G →* V i)
    (h : ∀ x, (∀ i∈s, p i x=1) → x=1) :
    len G ≤ ∑ i∈s, price (p i) := by
  rw [←full_price (MonoidHom.id G) injective_id]
  exact joint s p _ h

theorem kernel_control (f : G →* H) (g : G →* T) (h : g.ker ≤ f.ker) :
    len G ≤ price g + len f.ker := (split f).trans (Nat.add_le_add_right (through h) _)

end
end DFA.Revision.Composition
