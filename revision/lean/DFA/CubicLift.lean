import DFA.CubicIndex

/-!
# Lifts fixing a whole orbit

We use a deliberately weak corollary of Babai, Graph isomorphism in
quasipolynomial time, arXiv:1512.03547v2, Lemma 8.3.1. The proof in
DFA.RankQuotient derives the needed estimate from the outer automorphism
bound, so the paper uses no separate hypothesis about the quotient.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling

/-- If the kernel is transitive, every point stabilizer still surjects.
Babai's bound in this case is a ≤ max(8, 2 + log₂ r). -/
def AlternatingQuotients : Prop :=
  ∀ (X F : Type) [Fintype X] [Fintype F] [DecidableEq F] [Nonempty X]
    (U : Subgroup (Perm X)) (p : U →* alternatingGroup F),
    Function.Surjective p → (∀ x y : X, ∃ g : U, p g=1 ∧ g.val x=y) →
    Fintype.card F ≤ 16*bits (Fintype.card X)

variable {G X F : Type} [Group G] [Fintype X] [Nonempty X] [Fintype F] [DecidableEq F]
  {r : G →* Perm X} {p : G →* alternatingGroup F}

lemma factor_quotient (surj : Function.Surjective p)
    (trans : ∀ x y : X, ∃ g : G, p g=1 ∧ r g x=y)
    (le : r.ker ≤ p.ker) (babai : AlternatingQuotients) :
    Fintype.card F ≤ 16*bits (Fintype.card X) := by
  let u := r.rangeRestrict
  have s := r.rangeRestrict_surjective
  have inc : u.ker ≤ p.ker := by
    intro g hg
    exact le (show r g=1 from congrArg Subtype.val (show u g=1 from hg))
  let f := u.liftOfRightInverseAux (Function.surjInv s) (Function.rightInverse_surjInv s) p inc
  have eq (g) : f (u g) = p g := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  apply babai X F r.range f
  · intro a
    obtain ⟨g,rfl⟩ := surj a
    exact ⟨u g,eq g⟩
  intro x y
  obtain ⟨g,h,k⟩ := trans x y
  exact ⟨u g,(eq g).trans h,k⟩

lemma full_kernel_image (surj : Function.Surjective p)
    (trans : ∀ x y : X, ∃ g : G, p g=1 ∧ r g x=y)
    (big : 16*bits (Fintype.card X) < Fintype.card F) (babai : AlternatingQuotients)
    (v : alternatingGroup F) : ∃ g : G, p g=v ∧ r g=1 := by
  have := bits_pos (Fintype.card X)
  letI := Alt.alt_simple (E:=F) (by omega)
  have normal := r.normal_ker.map p surj
  rcases normal.eq_bot_or_eq_top with bot | top
  · have inc : r.ker ≤ p.ker := by
      intro g hg
      have h : p g ∈ r.ker.map p := ⟨g,hg,rfl⟩
      rw [bot,Subgroup.mem_bot] at h
      exact h
    exact (not_le_of_gt big (factor_quotient surj trans inc babai)).elim
  obtain ⟨g,h,e⟩ := show v ∈ r.ker.map p from top.symm ▸ Subgroup.mem_top _
  exact ⟨g,e,h⟩

end
end DFA.DiameterProof.Cubic

namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {H : Subgroup (Perm E)} {π : H →* alternatingGroup F} {x y z : E}

def orbit (π : H →* alternatingGroup F) (x : E) : Finset E :=
  univ.filter fun y => ∃ a : H, π a=1 ∧ a.val x=y

lemma mem_orbit : y ∈ orbit π x ↔ ∃ a : H, π a=1 ∧ a.val x=y := by simp [orbit]

lemma self_orbit (π : H →* alternatingGroup F) (x : E) : x ∈ orbit π x :=
  mem_orbit.mpr ⟨1,map_one π,rfl⟩

lemma same_orbit (hy : y ∈ orbit π x) (hz : z ∈ orbit π x) :
    ∃ a : H, π a=1 ∧ a.val y=z := by
  obtain ⟨a,ha,rfl⟩ := mem_orbit.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_orbit.mp hz
  exact ⟨b*a⁻¹,by simp [ha,hb],by simp⟩

lemma equivalent_lift {a b : H} (same : π a = π b) (fix : b.val x=x) (hy : y ∈ orbit π x) :
    a.val y ∈ orbit π x := by
  obtain ⟨g,hg,rfl⟩ := mem_orbit.mp hy
  refine mem_orbit.mpr ⟨a*g*b⁻¹,by simp [same,hg],?_⟩
  have f : b.val⁻¹ x=x := b.val.injective (by rw [apply_inv_self,fix])
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,f,Perm.mul_apply]

lemma moves_within {a b : H} (same : π a = π b) (fix : b.val x=x) (y : E) :
    y ∈ orbit π x ↔ a.val y ∈ orbit π x := by
  refine ⟨equivalent_lift same fix,fun h => ?_⟩
  have e : π a⁻¹=π b⁻¹ := by rw [map_inv,map_inv,same]
  have f : (b⁻¹).val x=x := by
    apply b.val.injective
    rw [Subgroup.coe_inv,apply_inv_self,fix]
  simpa only [Subgroup.coe_inv,inv_apply_self] using equivalent_lift e f h


variable {D : Finset F}

/-- Keep a lift and its target together, to avoid choosing a section. -/
def above (π : H →* alternatingGroup F) (D : Finset F) :
    Subgroup (H × alternatingGroup (↥D)) where
  carrier := {v | π v.1 = incl D v.2}
  one_mem' := (map_one π).trans (map_one (incl D)).symm
  mul_mem' := by
    intro a b ha hb
    change π a.1 = incl D a.2 at ha
    change π b.1 = incl D b.2 at hb
    change π (a.1*b.1) = incl D (a.2*b.2)
    rw [map_mul,map_mul,ha,hb]
  inv_mem' := by
    intro a ha
    change π a.1 = incl D a.2 at ha
    change π a.1⁻¹ = incl D a.2⁻¹
    rw [map_inv,map_inv,ha]

def target (π : H →* alternatingGroup F) (D : Finset F) :
    above π D →* alternatingGroup (↥D) where
  toFun v := v.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every lift of these target elements preserves the orbit. -/
def Respects (π : H →* alternatingGroup F) (D : Finset F) (x : E) :=
  ∀ g : above π D, ∀ y, y ∈ orbit π x ↔ g.val.1.val y ∈ orbit π x

lemma respects_of_point (fix : ∀ v : alternatingGroup (↥D),
    ∃ g : H, π g = incl D v ∧ g.val x=x) : Respects π D x := by
  intro g
  obtain ⟨a,ha,fa⟩ := fix g.val.2
  exact moves_within ((show π g.val.1=incl D g.val.2 from g.property).trans ha.symm) fa

def restrictAbove (h : Respects π D x) : above π D →* Perm (↥(orbit π x)) where
  toFun g := g.val.1.val.subtypePerm (h g)
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

lemma kernel_transitive (h : Respects π D x) (y z : ↥(orbit π x)) :
    ∃ g : above π D, target π D g = 1 ∧ restrictAbove h g y=z := by
  obtain ⟨u,e,w⟩ := same_orbit y.property z.property
  exact ⟨⟨(u,1),e.trans (map_one (incl D)).symm⟩,rfl,Subtype.ext w⟩

def Correctable (π : H →* alternatingGroup F) (D : Finset F) (x : E) :=
  ∀ v : alternatingGroup (↥D), ∃ g : H, π g = incl D v ∧ Fixed (orbit π x) g.val

lemma orbit_lift (babai : AlternatingQuotients)
    (fix : ∀ v : alternatingGroup (↥D), ∃ g : H, π g = incl D v ∧ g.val x=x)
    (big : 16*bits (Fintype.card E) < D.card) : Correctable π D x := by
  have h := respects_of_point fix
  have s : Function.Surjective (target π D) := by
    intro v
    obtain ⟨g,e,_⟩ := fix v
    exact ⟨⟨(g,v),e⟩,rfl⟩
  letI : Nonempty (↥(orbit π x)) := ⟨⟨_,self_orbit π x⟩⟩
  have d : 16*bits (Fintype.card (↥(orbit π x))) < Fintype.card (↥D) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (bits_mono (card_le_univ _))) big
  intro v
  obtain ⟨a,ha,f⟩ := full_kernel_image s (kernel_transitive h) d babai v
  refine ⟨a.val.1,?_,?_⟩
  · exact (show π a.val.1=incl D a.val.2 from a.property).trans (congrArg (incl D) ha)
  intro y hy
  exact congrArg Subtype.val (DFunLike.congr_fun f (⟨y,hy⟩ : ↥(orbit π x)))

lemma Correctable.mono {B : Finset F} (h : Correctable π D x) (sub : B ⊆ D) :
    Correctable π B x := by
  intro v
  obtain ⟨u,e⟩ := incl_mono sub v
  rw [←e]
  exact h u

lemma Correctable.respects (h : Correctable π D x) : Respects π D x := by
  apply respects_of_point
  intro v
  obtain ⟨g,hg,f⟩ := h v
  exact ⟨g,hg,f x (self_orbit _ _)⟩

theorem large_correctable (babai : AlternatingQuotients)
    (width : 1000*bits (Fintype.card E) ≤ Fintype.card F)
    (p : 2 ≤ bits (Fintype.card E)) (surj : Function.Surjective π) (x : E) :
    ∃ D : Finset F, 99*Fintype.card F ≤ 100*D.card ∧ Correctable π D x := by
  obtain ⟨D,num,h⟩ := station_large width p surj x
  exact ⟨D,num,orbit_lift babai h (by omega)⟩

end
end DFA.DiameterProof.Cubic
