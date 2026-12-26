import DFA.FormReflection

/-!
# A shear fixing the first vector

After the first member e of a hyperbolic pair has been fixed,
the old and new second vectors both pair to one with e. The
correction sends x to y. On the perpendicular space to e it
adds only a multiple of e, chosen to preserve the pairing with x.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I : Type} [Field F] (H : Geometry I F) {e x y v w : V I F}

def shear (e x y : V I F) : Op I F :=
  1+(H.B e).smulRight (y-x) +
    ((H.B x e)⁻¹ • (H.B (y-x) x • H.B e - H.B (y-x))).smulRight e

lemma shear_apply (e x y w : V I F) :
    H.shear e x y w = w+H.B e w • (y-x)+
      ((H.B (y-x) x * H.B e w - H.B (y-x) w)/H.B x e) • e := by
  simp only [shear,LinearMap.add_apply,Module.End.one_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma shear_move (hx : H.B e x=1) : H.shear e x y x=y := by
  rw [H.shear_apply,hx,one_smul,add_sub_cancel,mul_one,sub_self,zero_div,zero_smul,add_zero]

lemma shear_perp (hw : H.B e w=0) :
    H.shear e x y w=w-(H.B (y-x) w/H.B x e) • e := by
  rw [H.shear_apply,hw,zero_smul,add_zero,mul_zero,zero_sub,neg_div,neg_smul,← sub_eq_add_neg]

lemma shear_fix (hw : H.B e w=0) (h : H.B y w=H.B x w) :
    H.shear e x y w=w := by
  rw [H.shear_perp hw,H.sub_left,h,sub_self,zero_div,zero_smul,sub_zero]

lemma perp_pair (he : H.Isotropic e) (hv : H.B e v=0) (hw : H.B e w=0) :
    H.B (H.shear e x y v) (H.shear e x y w)=H.B v w := by
  rw [H.shear_perp hv,H.shear_perp hw,H.sub_left,H.scale_left,
    map_sub,map_sub,map_smul,map_smul,orth hv,hw,he.1]
  simp

lemma perp_quadratic (he : H.Isotropic e) (hw : H.B e w=0) :
    H.Q (H.shear e x y w)=H.Q w := by
  rcases H.kind with ⟨zero,_⟩|⟨scale,polar⟩
  · rw [zero,zero]
  rw [H.shear_perp hw,sub_eq_add_neg,← neg_smul,polar,scale,he.2,map_smul,orth hw]
  simp

lemma cross_pair (hx : H.B e x=1) (hy : H.B e y=1) (hw : H.B e w=0) :
    H.B (H.shear e x y x) (H.shear e x y w)=H.B x w := by
  have same : H.B y e=H.B x e := by rw [H.swap y e,H.swap x e,hx,hy]
  have nz : H.B x e≠0 := fun h => one_ne_zero (hx.symm.trans (orth h))
  rw [H.shear_move hx,H.shear_perp hw,map_sub,map_smul,smul_eq_mul,same,
    div_mul_cancel₀ _ nz,H.sub_left,sub_sub_cancel]

lemma decompose (hx : H.B e x=1) (v : V I F) :
    ∃ w : V I F, ∃ a : F, H.B e w=0 ∧ v=w+a • x := by
  refine ⟨v-H.B e v • x,H.B e v,?_,(sub_add_cancel _ _).symm⟩
  rw [map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]

lemma shear_iso (he : H.Isotropic e) (ix : H.Isotropic x) (iy : H.Isotropic y)
    (hx : H.B e x=1) (hy : H.B e y=1) : H.Isometry (H.shear e x y) := by
  let L := H.shear e x y
  have diag : H.B (L x) (L x)=H.B x x := by rw [H.shear_move hx,iy.1,ix.1]
  have cross (w : V I F) (hw : H.B e w=0) : H.B (L w) (L x)=H.B w x := by
    rw [H.swap,H.cross_pair hx hy hw,← H.swap]
  constructor
  · intro a b
    obtain ⟨u,c,hu,rfl⟩ := H.decompose hx a
    obtain ⟨v,d,hv,rfl⟩ := H.decompose hx b
    rw [map_add L,map_add L,map_smul L,map_smul L,H.add_left,H.scale_left,H.add_left u,
      H.scale_left c,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      diag,cross u hu,H.cross_pair hx hy hv,H.perp_pair he hu hv]
  intro v
  rcases H.kind with ⟨zero,_⟩|⟨scale,polar⟩
  · rw [zero,zero]
  obtain ⟨w,a,hw,rfl⟩ := H.decompose hx v
  rw [map_add L,map_smul L,polar,polar,scale,scale,map_smul,map_smul,
    H.perp_quadratic he hw,cross w hw,H.shear_move hx,ix.2,iy.2]

end
end DFA.Revision.MatrixGroup.Geometry
