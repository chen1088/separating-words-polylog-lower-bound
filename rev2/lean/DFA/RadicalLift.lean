import DFA.ReducedGeometry

/-!
# Lifting isometries across a singular polar form

Over a finite field of characteristic two the square root of a
quadratic form with zero polarization is a linear functional.
This gives the correction in the radical direction.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I J F : Type} [Field F]
namespace Quad.Cut
variable {D : Quad I F} (A : D.Cut J)

lemma square_linear [Fintype F] (two : (2:F)=0) (f : V J F → F)
    (add : ∀ x y, f (x+y)=f x+f y) (scale : ∀ a : F, ∀ x, f (a • x)=a^2*f x) :
    ∃ c : V J F →ₗ[F] F, ∀ x, (c x)^2=f x := by
  have inj : Injective (fun a : F => a^2) := by
    intro a b h
    change a^2=b^2 at h
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [sub_sq,h,two]
    linear_combination b^2*two
  choose r hr using fun x => Finite.surjective_of_injective inj (f x)
  change ∀ x, r x^2=f x at hr
  refine ⟨⟨⟨r,?_⟩,?_⟩,hr⟩
  · intro x y
    apply inj
    change r (x+y)^2=(r x+r y)^2
    rw [add_sq,two,zero_mul,zero_mul,add_zero,hr,hr,hr,add]
  intro a x
  apply inj
  change r (a • x)^2=(a*r x)^2
  rw [mul_pow,hr,hr,scale]

variable (g : preserving A.space)

lemma correct [Fintype F] :
    ∃ r, A.P r=0 ∧ ∃ c : V J F →ₗ[F] F,
      ∀ y, D.Q (A.E y)=D.Q (A.E (g.val y))+(c y)^2*D.Q r := by
  by_cases h : A.Vanishes
  · refine ⟨0,map_zero _,0,fun y => ?_⟩
    rw [← A.q_space h,← A.q_space h,g.property.2]
    simp
  have two := A.char_two h
  unfold Vanishes at h
  push_neg at h
  obtain ⟨r,hr,nr⟩ := h
  let f (x : V J F) := (D.Q (A.E x)-D.Q (A.E (g.val x)))/D.Q r
  have add (x y) : f (x+y)=f x+f y := by
    unfold f
    rw [map_add,map_add,map_add,D.polar,D.polar,← A.polarized,← A.polarized,g.property.1]
    ring
  have scale (a : F) (x) : f (a • x)=a^2*f x := by
    unfold f
    rw [map_smul,map_smul,map_smul,D.scale,D.scale,← mul_sub,mul_div_assoc]
  obtain ⟨c,eq⟩ := square_linear two f add scale
  exact ⟨r,hr,c,fun y => by rw [eq]; unfold f; rw [div_mul_cancel₀ _ nr,add_sub_cancel]⟩

def lift (r : V I F) (c : V J F →ₗ[F] F) : Op I F :=
  A.E.comp (g.val.toLinearMap.comp A.P) + (LinearMap.id-A.E.comp A.P) +
  (c.comp A.P).smulRight r

lemma lift_apply (r : V I F) (c : V J F →ₗ[F] F) (x) :
    A.lift g r c x=A.E (g.val (A.P x))+(x-A.E (A.P x))+c (A.P x) • r := rfl

variable {r : V I F} {c : V J F →ₗ[F] F}

lemma lift_proj (h : A.P r=0) (x) :
    A.P (A.lift g r c x)=g.val (A.P x) := by
  rw [A.lift_apply,map_add,map_add,A.section_eq,A.error,map_smul,h,smul_zero,add_zero,add_zero]

lemma lift_injective (h : A.P r=0) : Injective (A.lift g r c) := by
  intro x y e
  have eq : A.P x=A.P y := g.val.injective (by rw [← A.lift_proj g h (c:=c),e,A.lift_proj g h])
  rw [A.lift_apply,A.lift_apply,eq] at e
  exact sub_left_inj.mp (add_left_cancel (add_right_cancel e))

lemma lift_preserves (h : A.P r=0) (eq : ∀ y, D.Q (A.E y)=D.Q (A.E (g.val y))+(c y)^2*D.Q r)
    (x) : D.Q (A.lift g r c x)=D.Q x := by
  have e := A.add_error (A.E (A.P x)) _ (A.error x)
  rw [add_sub_cancel] at e
  rw [A.lift_apply,A.add_error _ _ (by rw [map_smul,h,smul_zero]),
    A.add_error _ _ (A.error _),D.scale,e,eq (A.P x),add_right_comm]

theorem onto [Fintype I] [Fintype J] [Fintype F] : Surjective A.project := by
  intro y
  obtain ⟨r,h,c,eq⟩ := A.correct y
  let x : D.group := ⟨LinearEquiv.ofInjectiveEndo (A.lift y r c) (A.lift_injective y h),
    A.lift_preserves y h eq⟩
  refine ⟨x,Subtype.ext (LinearEquiv.ext fun v => ?_)⟩
  change A.P (A.lift y r c (A.E v))=y.val v
  rw [A.lift_proj y h,A.section_eq]

end Quad.Cut

end
end DFA.Revision.ClassicalData
