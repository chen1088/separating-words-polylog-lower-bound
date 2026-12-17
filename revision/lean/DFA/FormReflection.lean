import DFA.FormSpace

/-!
# Moving between nonorthogonal isotropic vectors

The correction in the direction y minus x works in all three
kinds of space. For the orthogonal case the last calculation
uses the quadratic form itself.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I : Type} [Field F] (H : Geometry I F)
  {x y u : V I F}

def reflect (x y : V I F) : Op I F := slide (H.B (y-x)) x y

lemma denominator (hx : H.Isotropic x) (pair : H.B y x≠0) : H.B (y-x) x≠0 := by
  rw [H.sub_left,hx.1,sub_zero]
  exact pair

lemma reflect_move (hx : H.Isotropic x) (pair : H.B y x≠0) :
    H.reflect x y x=y := slide_moves (H.denominator hx pair)

lemma reflect_fix {w : V I F} (a : H.B x w=0) (b : H.B y w=0) :
    H.reflect x y w=w := slide_fixes (by rw [H.sub_left,b,a,sub_zero])

lemma polar_swap (polar : ∀ x y, H.Q (x+y)=H.Q x+H.Q y+H.B x y)
    (x y : V I F) : H.B x y=H.B y x := by
  have e := congrArg H.Q (add_comm x y)
  rw [polar,polar,add_comm (H.Q y)] at e
  exact add_left_cancel e

lemma relation (hx : H.Isotropic x) (hy : H.Isotropic y) (e : u+x=y) :
    H.B u u+H.B u x+H.B x u=0 := by
  have h := hy.1
  rw [← e,H.add_left,map_add,map_add,hx.1,add_zero] at h
  exact h

lemma coefficient (x u v : V I F) (nz : H.B u x≠0) :
    H.B u v=(H.B u v/H.B u x)*H.B u x := (div_mul_cancel₀ _ nz).symm

lemma opposite (x u v : V I F) (nz : H.B u x≠0) :
    H.B v u=H.σ (H.B u v/H.B u x)*H.B x u := by
  calc
    _ = H.sign*H.σ ((H.B u v/H.B u x)*H.B u x) := by
      rw [H.swap v u,div_mul_cancel₀ _ nz]
    _ = _ := by rw [map_mul,H.swap x u]; ring

lemma slide_form (x u v w : V I F) (nz : H.B u x≠0)
    (rel : H.B u u+H.B u x+H.B x u=0) :
    H.B (v+(H.B u v/H.B u x) • u) (w+(H.B u w/H.B u x) • u)=H.B v w := by
  rw [H.add_left,H.scale_left,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    H.opposite x u v nz]
  let a := H.σ (H.B u v/H.B u x)
  let b := H.B u w/H.B u x
  change H.B v w+b*(a*H.B x u)+a*(H.B u w+b*H.B u u)=_
  have t : H.B u w=b*H.B u x := H.coefficient x u w nz
  rw [t]
  linear_combination a*b*rel

lemma reflect_iso (hx : H.Isotropic x) (hy : H.Isotropic y) (pair : H.B y x≠0) :
    H.Isometry (H.reflect x y) := by
  let u := y-x
  have e : u+x=y := sub_add_cancel _ _
  have nz : H.B u x≠0 := H.denominator hx pair
  constructor
  · intro v w
    rw [reflect,slide_apply,slide_apply]
    exact H.slide_form x u v w nz (H.relation hx hy e)
  intro v
  rcases H.kind with ⟨zero,_⟩|⟨scale,polar⟩
  · rw [zero,zero]
  have rel := hy.2
  rw [← e,polar,hx.2,add_zero] at rel
  let a := H.B u v/H.B u x
  rw [reflect,slide_apply]
  change H.Q (v+a • u)=H.Q v
  rw [polar,scale,map_smul,smul_eq_mul,H.polar_swap polar v u]
  have t : H.B u v=a*H.B u x := H.coefficient x u v nz
  rw [t]
  linear_combination a^2*rel

end
end DFA.Revision.MatrixGroup.Geometry
