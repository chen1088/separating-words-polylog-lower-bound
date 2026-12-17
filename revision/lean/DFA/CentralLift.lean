import DFA.AbelianCost

/-!
# Lifting through a central subgroup

Modulo [H,M] the subgroup M is central. Thus one may replace each
entry in a commutator by any short representative modulo M. Only
the correction from [H,M] to [M,M] uses the orders of changes.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Sampling DiameterProof

variable {H : Type} [Group H] {S : Set H} {M : Subgroup H} [M.Normal]
  {Y : Set M} {m n r E a : ℕ}

lemma drop_factor (x y z : H) (h : Commute z y) : ⁅x*z,y⁆=⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,h.right_comm,
    ← mul_assoc,mul_inv_cancel_right]

lemma central_replace (f : H →* H ⧸ ⁅(⊤ : Subgroup H),M⁆)
    (ker : f.ker=⁅(⊤ : Subgroup H),M⁆) (x y u : H) (h : u⁻¹*x∈M) :
    ⁅f x,f y⁆ = ⁅f u,f y⁆ := by
  have e : Commute (f (u⁻¹*x)) (f y) := by
    apply Commute.symm
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement,
      ← MonoidHom.mem_ker,ker]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) h
  simpa only [map_mul,map_inv,mul_inv_cancel_left] using drop_factor (f u) (f y) _ e

lemma central_short (rep : ∀ g, ∃ u, Sampling.Cost S m u ∧ u⁻¹*g∈M)
    (wide : Diameter (commutatorSet H) a) (x : H) :
    ∃ y, Sampling.Cost S (a*(4*m)) y ∧ y⁻¹*x∈⁅(⊤ : Subgroup H),M⁆ := by
  let f := QuotientGroup.mk' ⁅(⊤ : Subgroup H),M⁆
  have ok := central_replace f (QuotientGroup.ker_mk' _)
  have each (z : H) (hz : z∈commutatorSet H) :
      ∃ y ∈ (⊤ : Subgroup H), Sampling.Cost S (4*m) y ∧ f y=f z := by
    obtain ⟨u,v,rfl⟩ := mem_commutatorSet_iff.mp hz
    obtain ⟨b,cb,hb⟩ := rep u
    obtain ⟨c,cc,hc⟩ := rep v
    refine ⟨⁅b,c⁆,Subgroup.mem_top _,((cb.conjugate cc).mul cc.inv).weaken (by omega),?_⟩
    rw [map_commutatorElement,map_commutatorElement,ok u _ b hb]
    apply inv_injective
    rw [commutatorElement_inv,commutatorElement_inv,ok v _ c hc]
  obtain ⟨y,_,cy,eq⟩ := lift_cost (Sampling.Cost.project (wide x) f) f ⊤
    (d:=4*m) (by rintro _ ⟨z,hz,rfl⟩; exact each z hz)
  exact ⟨y,cy,QuotientGroup.eq.mp eq⟩

lemma changes_cover (gen : Subgroup.closure S=⊤) (sub : Subgroup.closure Y=⊤) :
    ⁅(⊤ : Subgroup H),M⁆ ≤
      ((Subgroup.closure (Abelianization.of '' changes S Y)).comap
        (Abelianization.of : M →* Abelianization M)).map M.subtype := by
  let V := Subgroup.closure (Abelianization.of '' changes S Y)
  let f := (QuotientGroup.mk' V).comp (Abelianization.of : M →* Abelianization M)
  have zero : ∀ z ∈ changes S Y, f z=1 := fun z hz =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨z,hz,rfl⟩)
  apply Subgroup.commutator_le.mpr
  intro g _ x hx
  let y : M := ⟨x,hx⟩
  have h : f (delta g y)=1 := by
    rw [delta,map_mul,map_inv,fixed_all gen sub f zero,mul_inv_cancel]
  exact ⟨delta g y,(QuotientGroup.eq_one_iff (N:=V) (Abelianization.of (delta g y))).mp h,rfl⟩

variable [Fintype H]

theorem change_short (gen : Subgroup.closure S=⊤)
    (sub : Subgroup.closure (schreier S M m)=⊤)
    (cap : Fintype.card H≤2^r) (ord : ∀ s∈S, ∀ x : H, orderOf ⁅s,x⁆≤E)
    {z : H} (h : z∈⁅(⊤ : Subgroup H),M⁆) :
    ∃ y, Sampling.Cost S (r*E*(4*(2*m+1))) y ∧ y⁻¹*z∈⁅M,M⁆ := by
  let Y := changes S (schreier S M m)
  let f : M →* Abelianization M := Abelianization.of
  have size : Fintype.card (Abelianization M) ≤ 2^r := by
    have sur : Surjective f := QuotientGroup.mk'_surjective _
    exact (Fintype.card_le_of_surjective _ sur).trans
      ((Fintype.card_le_of_injective _ M.subtype_injective).trans cap)
  have ex : ∀ x∈f '' Y, orderOf x≤E := by
    rintro _ ⟨u,hu,rfl⟩
    apply (Nat.le_of_dvd (orderOf_pos u) (orderOf_map_dvd f u)).trans
    rw [← Subgroup.orderOf_coe]
    obtain ⟨s,hs,x,_,rfl⟩ := hu
    exact ord s hs _
  obtain ⟨x,hx,rfl⟩ := changes_cover gen sub h
  have e : f x ∈ Subgroup.closure (f '' Y) := hx
  obtain ⟨y,cy,eq⟩ := lift_one f (abelian_cost size ex e)
  have mem : y⁻¹*x∈commutator M := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv]
    exact inv_mul_eq_one.mpr eq
  rw [← Subgroup.map_subtype_commutator]
  refine ⟨y.val,(cy.project M.subtype).bind ?_,⟨_,mem,rfl⟩⟩
  rintro _ ⟨u,hu,rfl⟩
  exact change_cost hu

def abPrice (r E a : ℕ) := 1+8*a+8*r*E

theorem abelian_step (gen : Subgroup.closure S=⊤) (cap : Fintype.card H≤2^r)
    (wide : Diameter (commutatorSet H) a) (ord : ∀ s∈S, ∀ x : H, orderOf ⁅s,x⁆≤E)
    (h : Covers S M n) : Covers S ⁅M,M⁆ (n*abPrice r E a) := by
  obtain ⟨m,b,rep⟩ := h
  refine ⟨a*(4*m)+r*E*(4*(2*m+1)),?_,fun x => ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ b)
    unfold abPrice
    nlinarith only [Nat.zero_le m,Nat.zero_le a,Nat.zero_le (a*m)]
  obtain ⟨u,cu,e⟩ := central_short rep wide x
  obtain ⟨v,cv,d⟩ := change_short gen (schreier_generates gen rep) cap ord e
  exact ⟨u*v,cu.mul cv,by rw [mul_inv_rev,mul_assoc]; exact d⟩

end
end DFA.Revision.Series
