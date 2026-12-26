import DFA.RootMotion

/-!
# A commutator using one spare hyperbolic pair

Moving r to r+e changes the direction v of the resulting
shear by a multiple of r. For a split root this term vanishes.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

section
omit [Fintype I] [DecidableEq I]

lemma bracket_formula (ne : H.sign≠0) (z : H.B e r=0) (ir : H.Isotropic r)
    (x : H.B e v=0) (y : H.B r v=0)
    (rel : H.B v v+a*H.sign+H.σ a=0) (w : V I F) :
    H.root (r+e) v a w=H.root e (v+a • r) a (H.root r v a w) := by
  have val : H.B v v+H.σ a= -a*H.sign := by linear_combination rel
  rw [root_apply,root_apply,root_apply,H.add_left,H.add_left,H.scale_left]
  simp only [map_add,map_smul,smul_eq_mul,z,ir.1,x,y,orth y,mul_zero,add_zero]
  rw [show a*H.B e w-(H.B v w+H.B r w*H.B v v+H.σ a*H.B r w)/H.sign =
      a*(H.B r w+H.B e w)-H.B v w/H.sign by
        rw [add_assoc,mul_comm (H.σ a),← mul_add,val]
        field_simp
        ring]
  rw [smul_add,smul_add,smul_smul,show
    (a*(H.B r w+H.B e w)-H.B v w/H.sign) • r =
      (a*H.B r w-H.B v w/H.sign) • r+(H.B e w*a) • r by
        rw [← add_smul]; congr 1; ring,add_smul]
  abel

end

lemma bracket_right {g h : G} (mem : h∈π.ker) : ⁅g,h⁆∈π.ker := by
  rw [MonoidHom.mem_ker] at mem ⊢
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,mem]
  simp

lemma bracket_left {g h : G} (mem : g∈π.ker) : ⁅g,h⁆∈π.ker := by
  rw [MonoidHom.mem_ker] at mem ⊢
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,mem]
  simp

lemma bracket_at (τ : G →* Square I F) {g h : G} (first : run τ h v=w)
    (fix : run τ g v=v) : run τ ⁅g,h⁆ w=run τ g w := by
  rw [commutatorElement_def,run_mul,← first,← run_mul τ h⁻¹ h,inv_mul_cancel,run_one,
    run_mul,← fix,← run_mul τ g⁻¹ g,inv_mul_cancel,run_one,run_mul,fix]

/-- The spare pair r,t is disjoint from e,f and from the support
of the proposed direction. A permutation in the kernel takes e to
r while fixing v. -/
structure Spare (H : Geometry I F) (τ : G →* Square I F) (π : G →* Q)
    (e f r t v : V I F) : Prop where
  ir : H.Isotropic r
  it : H.Isotropic t
  dual : H.B r t=1
  er : H.B e r=0
  et : H.B e t=0
  ft : H.B f t=0
  rv : H.B r v=0
  tv : H.B t v=0
  perm : ∃ h∈π.ker, run τ h e=r ∧ run τ h v=v

lemma Spare.bridge (S : H.Spare τ π e f r t v) (full : H.Full τ)
    (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (ev : H.B e v=0) :
    ∃ g∈π.ker, run τ g r=r+e ∧ run τ g v=v := by
  obtain ⟨h,hh,hr,hv⟩ := S.perm
  have iso := root_split ie jf p
    (show H.B e ((-1 : F) • t)=0 by rw [map_smul,S.et,smul_zero])
    (by rw [map_smul,S.ft,smul_zero]) (iso_smul _ S.it)
  obtain ⟨g,ge⟩ := full.2 _ iso
  have eq := draw_mat ge
  have first : run τ g e=e := by
    rw [eq]; exact root_fix ie.1 (by rw [H.scale_left,orth S.et,mul_zero])
  have fix : run τ g v=v := by
    rw [eq]; exact root_fix ev (by rw [H.scale_left,S.tv,mul_zero])
  refine ⟨_,bracket_right (g:=g) hh,?_,(bracket_at τ hv fix).trans fix⟩
  rw [bracket_at τ hr first,eq,root_apply,S.er,H.scale_left,reverse S.dual,map_neg,map_one,
    neg_one_mul,neg_div,div_self (sign_ne p)]
  simp

lemma Spare.draw (S : H.Spare τ π e f r t v) (full : H.Full τ)
    (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (ev : H.B e v=0) (fv : H.B f v=0) (iso : H.Isometry (H.root e v a)) :
    Draw τ π.ker (H.root e (v+a • r) a) := by
  obtain ⟨h,_,hr,hv⟩ := S.perm
  obtain ⟨g,hg,gr,gv⟩ := S.bridge full ie jf p ev
  obtain ⟨x,eq⟩ := full.2 _ iso
  let y := h*x*h⁻¹
  have ey : run τ y=H.root r v a := by
    rw [show run τ y=_ from root_conj full h (draw_mat eq),hr,hv]
  refine ⟨_,bracket_left (h:=y) hg,LinearMap.ext fun w => ?_⟩
  rw [commutatorElement_def,run_mul,root_conj full g ey,gr,gv,
    bracket_formula (sign_ne p) S.er S.ir ev S.rv (root_relation ie jf p ev fv iso),
    ← ey,← run_mul,mul_inv_cancel,run_one]

lemma Spare.split (S : H.Spare τ π e f r t v) (full : H.Full τ)
    (ie : H.Isotropic e) (jf : H.Isotropic f) (p : H.B e f=1)
    (ev : H.B e v=0) (fv : H.B f v=0) (iv : H.Isotropic v) :
    Draw τ π.ker (H.root e v 0) := by
  simpa only [zero_smul,add_zero] using
    S.draw full ie jf p ev fv (root_split ie jf p ev fv iv)

end
end DFA.Revision.MatrixGroup.Geometry
