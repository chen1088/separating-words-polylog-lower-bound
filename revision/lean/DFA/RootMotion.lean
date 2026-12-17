import DFA.OneLine

/-!
# Shears along an isotropic line
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

variable (H) in
def root (e v : V I F) (a : F) : Op I F :=
  1+(H.B e).smulRight v + (a • H.B e - (H.sign)⁻¹ • H.B v).smulRight e

section
omit [Fintype I] [DecidableEq I]

lemma root_apply (x : V I F) :
    H.root e v a x=x+H.B e x • v+(a*H.B e x-H.B v x/H.sign) • e := by
  simp only [root,LinearMap.add_apply,LinearMap.smulRight_apply,Module.End.one_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma root_zero (e : V I F) : H.root e 0 0=1 := by
  apply LinearMap.ext
  intro x
  simp [root_apply,orth (show H.B x 0=0 from map_zero _)]

lemma root_fix (p : H.B e w=0) (q : H.B v w=0) : H.root e v a w=w := by
  rw [root_apply,p,q]
  simp

lemma root_move (p : H.B e f=1) (z : H.B f v=0) :
    H.root e v a f=f+v+a • e := by
  rw [root_apply,p,orth z,one_smul,mul_one,zero_div,sub_zero]

lemma reverse (p : H.B e f=1) : H.B f e=H.sign := by
  rw [H.swap f e,p,map_one,mul_one]

lemma sign_ne (p : H.B e f=1) : H.sign≠0 := by
  intro z
  rw [← reverse p] at z
  exact one_ne_zero (p.symm.trans (orth z))

lemma root_shear (p : H.B e f=1) (z : H.B f v=0) :
    H.root e v a=H.shear e f (f+v+a • e) := by
  apply LinearMap.ext
  intro x
  rw [root_apply,H.shear_apply,add_assoc f,add_sub_cancel_left,H.add_left,H.add_left,H.scale_left,
    H.scale_left,p,orth z,reverse p,smul_add,smul_smul,mul_one,zero_add]
  rw [show H.σ a*H.B e x-(H.B v x+H.σ a*H.B e x)= -H.B v x by ring,neg_div,
    sub_eq_add_neg,add_smul,mul_comm a]
  abel

lemma root_iso (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (z : H.B f v=0) (iso : H.Isotropic (f+v+a • e)) :
    H.Isometry (H.root e v a) := by
  rw [root_shear p z]
  apply H.shear_iso ie jf iso p
  rw [map_add,map_add,p,u,map_smul,ie.1,smul_zero,add_zero,add_zero]

lemma root_exists (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (z : H.B f v=0) : ∃ a, H.Isometry (H.root e v a) := by
  obtain ⟨a,h⟩ := H.choose_scalar ie jf p u z
  exact ⟨a,root_iso ie jf p u z h⟩

lemma root_split (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (z : H.B f v=0) (iv : H.Isotropic v) :
    H.Isometry (H.root e v 0) := by
  apply root_iso ie jf p u z
  rw [zero_smul,add_zero]
  constructor
  · rw [H.add_left,map_add,map_add,jf.1,z,orth z,iv.1]
    simp
  rcases H.kind with ⟨h,_⟩|⟨_,polar⟩
  · exact h _
  rw [polar,jf.2,iv.2,z,zero_add,zero_add]

lemma iso_smul (a : F) (i : H.Isotropic v) : H.Isotropic (a • v) := by
  constructor
  · rw [H.scale_left,map_smul,i.1,smul_zero,mul_zero]
  rcases H.kind with ⟨h,_⟩|⟨scale,_⟩
  · exact h _
  rw [scale,i.2,mul_zero]

lemma root_relation (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (z : H.B f v=0) (iso : H.Isometry (H.root e v a)) :
    H.B v v+a*H.sign+H.σ a=0 := by
  have h := iso.1 f f
  rwa [root_move p z,H.diagonal ie jf p u z,jf.1] at h

lemma root_mul (ie : H.Isotropic e) (u : H.B e v=0) (z : H.B e w=0) :
    H.root e v a*H.root e w b=H.root e (v+w) (a+b-H.B v w/H.sign) := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply,root_apply,root_apply,root_apply,H.add_left]
  simp only [map_add,map_smul,smul_eq_mul,ie.1,z,orth u,mul_zero,add_zero]
  rw [show a*H.B e x-(H.B v x+H.B e x*H.B v w)/H.sign =
      (a+b-H.B v w/H.sign)*H.B e x-(H.B v x+H.B w x)/H.sign-
        (b*H.B e x-H.B w x/H.sign) by ring,
    sub_smul ((a+b-H.B v w/H.sign)*H.B e x-(H.B v x+H.B w x)/H.sign) _ e,smul_add]
  abel

lemma root_scale (c : F) : H.root (c • e) v a =
    H.root e (H.σ c • v) (c*H.σ c*a) := by
  apply LinearMap.ext
  intro x
  rw [root_apply,root_apply,H.scale_left,H.scale_left,H.invol,smul_smul,smul_smul]
  rw [show H.B e x * H.σ c=H.σ c * H.B e x by ring]
  congr 2
  ring

lemma root_offset (c : F) : H.root e (v+c • e) a =
    H.root e v (a+c-H.σ c/H.sign) := by
  apply LinearMap.ext
  intro x
  rw [root_apply,root_apply,H.add_left,H.scale_left,smul_add,smul_smul,
    show (a+c-H.σ c/H.sign)*H.B e x-H.B v x/H.sign =
      H.B e x*c + (a*H.B e x-(H.B v x+H.σ c*H.B e x)/H.sign) by ring,add_smul]
  abel

end

lemma root_covary (full : H.Full τ) (g : G) (x : V I F) :
    run τ g (H.root e v a x)=H.root (run τ g e) (run τ g v) a (run τ g x) := by
  rw [root_apply,root_apply,map_add,map_add,map_smul,map_smul,(full.1 g).1,(full.1 g).1]

lemma root_conj (full : H.Full τ) (g : G) {h : G} (eq : run τ h=H.root e v a) :
    run τ (g*h*g⁻¹)=H.root (run τ g e) (run τ g v) a := by
  apply LinearMap.ext
  intro x
  rw [run_mul,run_mul,eq,root_covary full,← run_mul,mul_inv_cancel,run_one]

lemma draw_root (full : H.Full τ) {g : G} (m : g∈L) (w : Draw τ L (H.root e v a)) :
    Draw τ L (H.root (run τ g e) (run τ g v) a) := by
  obtain ⟨h,n,hv⟩ := w
  exact ⟨_,L.mul_mem (L.mul_mem m n) (L.inv_mem m),root_conj full g hv⟩

end
end DFA.Revision.MatrixGroup.Geometry
