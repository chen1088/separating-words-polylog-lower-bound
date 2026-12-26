import DFA.ProductStation
import DFA.CubicMerge

/-!
# Pointwise lifts on kernel orbits

A loss of at most two bits per logarithmic unit occurs when fixing one
point. At most 128 more occur in restricting to the kernel orbit.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Function Subgroup Equiv Sampling Descent Cubic.Factors Finset
variable {I G T E : Type} [Group G] [Group T] {p : G →* (I → T)} {f : G →* Perm E}
   {x y : E} {i : I}

abbrev Domain (p : G →* (I → T)) (f : G →* Perm E) (x : E) :=
  {y : E // ∃ g : G, p g=1 ∧ f g x=y}

def keeper (p : G →* (I → T)) (f : G →* Perm E) (x : E) : Subgroup G :=
  (((MulAction.stabilizer (Perm E) x).comap f).map p).comap p

lemma preserves {g : G} (hg : g ∈ keeper p f x) (y : E) :
    (∃ a, p a=1 ∧ f a x=y) ↔ ∃ a, p a=1 ∧ f a x=f g y := by
  obtain ⟨b,hb,e⟩ := show p g ∈ ((MulAction.stabilizer (Perm E) x).comap f).map p from hg
  have fix : f b x=x := hb
  constructor
  · rintro ⟨a,h,rfl⟩
    refine ⟨g*a*b⁻¹,by simp [h,e],?_⟩
    have inv : (f b)⁻¹ x=x := (f b).injective (by rw [Perm.apply_inv_self,fix])
    simp [inv]
  rintro ⟨a,h,t⟩
  exact ⟨g⁻¹*a*b,by simp [h,e],by simp [fix,t]⟩

def localAction (p : G →* (I → T)) (f : G →* Perm E) (x : E) :
    keeper p f x →* Perm (Domain p f x) where
  toFun g := (f g.val).subtypePerm (preserves g.property)
  map_one' := by
    apply Perm.ext
    intro y
    apply Subtype.ext
    change f 1 y.val=y.val
    rw [map_one]; rfl
  map_mul' := by
    intro a b
    apply Perm.ext
    intro y
    apply Subtype.ext
    change f (a.val*b.val) y.val=f a.val (f b.val y.val)
    rw [map_mul]; rfl

lemma local_trans (p : G →* (I → T)) (f : G →* Perm E) (x : E)
    (y z : Domain p f x) : ∃ g, localAction p f x g y=z := by
  obtain ⟨a,t,u⟩ := y.property
  obtain ⟨b,v,w⟩ := z.property
  have m : b*a⁻¹ ∈ keeper p f x := ⟨1,Subgroup.one_mem _,by simp [t,v]⟩
  exact ⟨⟨_,m⟩,Subtype.ext (show f (b*a⁻¹) y.val=z.val by simp [←u,w])⟩

def localCoord (p : G →* (I → T)) (f : G →* Perm E) (x : E) (i : I) :
    keeper p f x →* T := (coord p i).comp (keeper p f x).subtype

lemma Single.localLift (h : Single p f x i) (a : T) :
    ∃ g : keeper p f x, g.val ∈ axis p i ∧ localCoord p f x i g=a := by
  obtain ⟨g,m,s,e⟩ := h a
  exact ⟨⟨g,⟨g,s,rfl⟩⟩,m,e⟩

lemma Single.surj (h : Single p f x i) : Surjective (localCoord p f x i) := by
  intro a
  obtain ⟨g,_,e⟩ := h.localLift a
  exact ⟨g,e⟩

def FixesBlock (p : G →* (I → T)) (f : G →* Perm E) (x : E) (i : I) :=
  ∀ a : T, ∃ g ∈ axis p i, p g i=a ∧ ∀ u : G, p u=1 → f g (f u x)=f u x

lemma local_sep [Nontrivial T] {s : Finset I} (ok : ∀ i ∈ s, Single p f x i) :
    Separate (localCoord p f x) s := by
  refine ⟨fun _ a => (ok _ a).surj,?_⟩
  intro i _ j hj ne le
  obtain ⟨z,nz⟩ := exists_ne (1 : T)
  obtain ⟨g,a,e⟩ := (ok j hj).localLift z
  exact nz (e.symm.trans (MonoidHom.mem_ker.mp (le (show g ∈ (localCoord p f x i).ker
    from a i ne))))

variable [IsSimpleGroup T]

lemma fail_local (na : Nonabelian T) (h : Single p f x i) (bad : ¬ FixesBlock p f x i) :
    (localAction p f x).ker ≤ (localCoord p f x i).ker := by
  by_contra no
  let q := localCoord p f x i
  let N := (axis p i).comap (keeper p f x).subtype
  haveI : N.Normal := (normal_axis _ _).comap _
  have full : Surjective (q.comp N.subtype) := by
    intro z
    obtain ⟨g,m,e⟩ := h.localLift z
    exact ⟨⟨g,m⟩,e⟩
  have both := meet h.surj na full ((either h.surj (localAction p f x).ker).resolve_left no)
  apply bad
  intro z
  obtain ⟨g,e⟩ := both z
  refine ⟨g.val.val,g.property.1,e,?_⟩
  intro u a
  have t : localAction p f x g.val=1 := g.property.2
  exact congrArg Subtype.val (DFunLike.congr_fun t (⟨_,u,a,rfl⟩ : Domain p f x))

variable [Fintype I] [Fintype E]

lemma exceptional (len : CoarseLength) (na : Nonabelian T) (s : Surjective p)
    (f : G →* Perm E) (x : E) :
    (univ.filter fun i => ¬ FixesBlock p f x i).card ≤ 130 * Nat.log 2 (Fintype.card E) := by
  let B := univ.filter fun i => Single p f x i ∧ ¬ FixesBlock p f x i
  have sep := local_sep (s:=B) (f:=f) (p:=p) (x:=x) (fun _ hi => (mem_filter.mp hi).2.1)
  letI : Fintype (Domain p f x) := Fintype.ofFinite _
  obtain ⟨q,h⟩ := sep.pass (number (localAction p f x)) (by
    intro i e g hg
    obtain ⟨t,u⟩ := (mem_filter.mp e).2
    exact fail_local na t u ((number_one _ _).mp hg))
  have n := count len na (range_trans (numbered_trans (local_trans p f x))) h
  have small : Fintype.card (Domain p f x) ≤ Fintype.card E :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  have z := n.trans (Nat.mul_le_mul_left 128 (Nat.log_mono_right small))
  rw [show (130:ℕ)=2+128 by decide,add_mul]
  apply le_trans _ (Nat.add_le_add (losses na s f x) z)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [B,mem_filter,mem_univ,true_and,mem_union] at hi ⊢
  by_cases l : Single p f x i
  · exact .inr ⟨l,hi⟩
  exact .inl l

theorem one_good (len : CoarseLength) (na : Nonabelian T) (s : Surjective p)
    (f : G →* Perm E) (pos : 0<Fintype.card E) (width : 1000*bits (Fintype.card E) ≤ Fintype.card I) :
    ∃ (i : I) (U : Finset E), 50*Uᶜ.card ≤ 8*Fintype.card E ∧
      ∀ x ∈ U, FixesBlock p f x i := by
  let A (x : E) := univ.filter fun i => FixesBlock p f x i
  -- A single index suffices. Average its missed points directly.
  have h (x : E) : 50*((A x)ᶜ).card ≤ 7*Fintype.card I := by
    have y := exceptional len na s f x
    have e : (univ.filter fun i => ¬ FixesBlock p f x i) = (A x)ᶜ := by ext; simp [A]
    rw [e] at y
    unfold bits at width
    omega
  have ok : ∃ i : I, 50*(Cubic.miss A i).card ≤ 8*Fintype.card E := by
    by_contra! bad
    have b : Fintype.card I*(8*Fintype.card E) ≤ Fintype.card E*(7*Fintype.card I) := by
      calc
        _ = ∑ _ : I, 8*Fintype.card E := by simp
        _ ≤ ∑ i : I, 50*(Cubic.miss A i).card := sum_le_sum fun i _ => (bad i).le
        _ = ∑ x : E, 50*((A x)ᶜ).card := by rw [←mul_sum,Cubic.count_misses,mul_sum]
        _ ≤ ∑ _ : E, 7*Fintype.card I := sum_le_sum fun x _ => h x
        _ = _ := by simp
    have ip : 0<Fintype.card I := by have := bits_pos (Fintype.card E); omega
    nlinarith [Nat.mul_pos pos ip]
  obtain ⟨i,le⟩ := ok
  refine ⟨i,(Cubic.miss A i)ᶜ,by rwa [compl_compl],?_⟩
  intro x hx
  by_contra no
  exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,fun e => no (mem_filter.mp e).2⟩)

end
end DFA.DiameterProof.Packing
