import SWP.S06FactorActions.Models.RootUnipotentFixed

/-! # Conjugating the general linear group by a semilinear map -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b e h l m t p r u : Nat}
open SWP.Pairing (unit)
variable {T : FinGroup m}

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

abbrev Semi (σ : R ≃+* R) (r : Nat) := Vec R r ≃ₛₗ[(σ : R →+* R)] Vec R r

namespace Semi

variable (f : Semi σ r)

def twist (σ : R ≃+* R) (r : Nat) : Semi σ r where
  toFun v i := σ (v i)
  invFun v i := σ.symm (v i)
  left_inv _ := funext fun _ => σ.symm_apply_apply _
  right_inv _ := funext fun _ => σ.apply_symm_apply _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

theorem scale (c : R) (v) : f (c • v) = σ c • f v := f.map_smulₛₗ c v

def action (f : Semi σ r) : LinearGroup R r →* LinearGroup R r where
  toFun g := f.symm.trans (g.trans f)
  map_one' := by
    refine LinearEquiv.ext fun x => ?_
    exact f.apply_symm_apply x
  map_mul' g h := by
    refine LinearEquiv.ext fun x => ?_
    change f (g (h (f.symm x))) = f (g (f.symm (f (h (f.symm x)))))
    rw [f.symm_apply_apply]

theorem apply_action (x : LinearGroup R r) (v) :
    action f x v = f (x (f.symm v)) := rfl

theorem intertwine (x : LinearGroup R r) (v) : action f x (f v) = f (x v) := by
  rw [apply_action,f.symm_apply_apply]

def adjust (f : Semi σ r) : LinearGroup R r := (twist σ r).symm.trans f

theorem twist_adjust (x : LinearGroup R r) :
    adjust f * action (twist σ r) x * (adjust f)⁻¹ = action f x := by
  apply LinearEquiv.ext
  intro v
  change f ((twist σ r).symm (action (twist σ r) x (twist σ r (f.symm v)))) = _
  rw [intertwine,LinearEquiv.symm_apply_apply,apply_action]

end Semi

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Field twisting and the determinant -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

noncomputable def coords (x : LinearGroup R r) := LinearMap.toMatrix' x.toLinearMap

theorem coords_apply (x : LinearGroup R r) (i j) : coords x i j = x (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

theorem coords_one : coords (1 : LinearGroup R r) = 1 := LinearMap.toMatrix'_one

theorem coords_mul (x y : LinearGroup R r) : coords (x*y) = coords x * coords y :=
  LinearMap.toMatrix'_mul x.toLinearMap y.toLinearMap

theorem coords_inj : Function.Injective (coords (R:=R) (r:=r)) := by
  intro x y h
  have a := LinearMap.toMatrix'.injective h
  exact LinearEquiv.ext (LinearMap.congr_fun a)

theorem coords_det (x : LinearGroup R r) : (coords x).det = (LinearEquiv.det x).val := by
  rw [LinearEquiv.coe_det,coords,LinearMap.det_toMatrix']

namespace Semi

variable (f : Semi σ r)

theorem twist_single (σ : R ≃+* R) (i) : twist σ r (Pi.single i 1) = Pi.single i 1 := by
  funext j
  change σ ((Pi.single i 1 : Vec R r) j) = _
  rw [Pi.single_apply]
  split <;> simp

theorem twist_coords (σ : R ≃+* R) (x : LinearGroup R r) :
    coords (action (twist σ r) x) = σ.mapMatrix (coords x) := by
  ext i j
  rw [coords_apply,apply_action,← twist_single σ j,LinearEquiv.symm_apply_apply]
  rfl

theorem determinant (x : LinearGroup R r) :
    (LinearEquiv.det (action f x)).val = σ (LinearEquiv.det x).val := by
  rw [← twist_adjust,map_mul,map_mul,map_inv,mul_comm (LinearEquiv.det (adjust f)),
    mul_assoc,mul_inv_cancel,mul_one,← coords_det,← coords_det,twist_coords,σ.map_det]

end Semi

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## The inverse-transpose graph action -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem tr_cancel {x y : LinearGroup R r} (h : y*x = 1) :
    (Matrix.mulVecLin (coords x).transpose).comp (Matrix.mulVecLin (coords y).transpose) =
      LinearMap.id := by
  rw [← Matrix.mulVecLin_mul,← Matrix.transpose_mul,← coords_mul,h,coords_one,
    Matrix.transpose_one,Matrix.mulVecLin_one]

noncomputable def inverseTranspose (x : LinearGroup R r) : LinearGroup R r :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (coords x⁻¹).transpose)
    (Matrix.mulVecLin (coords x).transpose) (tr_cancel (mul_inv_cancel x))
      (tr_cancel (inv_mul_cancel x))

theorem inverseTranspose_coords (x : LinearGroup R r) :
    coords (inverseTranspose x) = (coords x⁻¹).transpose := Matrix.toMatrix'_mulVecLin _

noncomputable def graph : LinearGroup R r →* LinearGroup R r where
  toFun := inverseTranspose
  map_one' := by
    apply coords_inj
    rw [inverseTranspose_coords,_root_.inv_one,coords_one,Matrix.transpose_one]
  map_mul' x y := by
    apply coords_inj
    rw [inverseTranspose_coords,mul_inv_rev,coords_mul,Matrix.transpose_mul,
      coords_mul,inverseTranspose_coords,inverseTranspose_coords]

theorem graph_coords (x : LinearGroup R r) :
    coords (graph x) = (coords x⁻¹).transpose := inverseTranspose_coords _

theorem graph_graph (x : LinearGroup R r) : graph (graph x) = x := by
  apply coords_inj
  rw [graph_coords,← map_inv,graph_coords,_root_.inv_inv,Matrix.transpose_transpose]

theorem graph_det (x : LinearGroup R r) : LinearEquiv.det (graph x) = (LinearEquiv.det x)⁻¹ := by
  apply Units.ext
  rw [← coords_det,graph_coords,Matrix.det_transpose,coords_det,map_inv]

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Single transvections in the special linear group -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
variable {i j : Fin r} (ne : i ≠ j) (c : R)

open Matrix (transvection)

noncomputable def trv (ne : i ≠ j) (c : R) : LinearGroup R r :=
  LinearEquiv.ofLinearMap (transvection i j c).mulVecLin (transvection i j (-c)).mulVecLin
    (by rw [← Matrix.mulVecLin_mul,Matrix.transvection_mul_transvection_same _ _ ne,
      add_neg_cancel,Matrix.transvection_zero,Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,Matrix.transvection_mul_transvection_same _ _ ne,
      neg_add_cancel,Matrix.transvection_zero,Matrix.mulVecLin_one])

theorem trv_coords : coords (trv ne c) = transvection i j c := Matrix.toMatrix'_mulVecLin _

theorem trv_special : trv ne c ∈ special ⊤ := by
  refine ⟨trivial,MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
  rw [← coords_det,trv_coords,Matrix.det_transvection_of_ne _ _ ne]
  rfl

theorem trv_eval (v : Vec R r) : trv ne c v = (c * v j) • unit i + v := by
  change (transvection i j c).mulVec v = _
  have eq : (Pi.single i 1 : Vec R r) = unit i := funext fun k => Pi.single_apply _ _ k
  rw [transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq,eq,add_comm]

theorem trv_unipotent : Unipotent (trv ne c) := by
  intro v
  rw [trv_eval,trv_eval,add_sub_cancel_right]
  simp only [Pi.smul_apply,smul_eq_mul,Pairing.unit_ne ne.symm,mul_zero,zero_smul,zero_add]

theorem trv_inv : (trv ne c)⁻¹ = trv ne (-c) := by
  apply LinearEquiv.ext; intro v; rfl

theorem graph_trv : graph (trv ne c) = trv ne.symm (-c) := by
  apply coords_inj
  rw [graph_coords,trv_inv,trv_coords,trv_coords,transvection,Matrix.transpose_add,
    Matrix.transpose_one,Matrix.transpose_single]
  rfl

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Inverse transpose cannot arise from semilinear conjugation -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {f : Vec R (128+e) →+ Vec R (128+e)}

/-- Projective agreement of an additive conjugator with inverse transpose. -/
def Reverses (f : Vec R r →+ Vec R r) :=
  ∀ x ∈ special ⊤, ∃ c : Rˣ, ∀ v, graph x (f v) = c.val • f (x v)

theorem Reverses.entry (rev : Reverses f) (inj : Function.Injective f)
    {i j : Fin (128+e)} (ne : i ≠ j) (v) :
    f (v j • unit i) = (-f v i) • unit j := by
  have a := rev _ (trv_special ne 1)
  rw [graph_trv] at a
  have eq := exact_unipotent (trv_unipotent ne 1) (trv_unipotent ne.symm (-1)) f inj a v
  rw [trv_eval,trv_eval,neg_one_mul,one_mul,map_add] at eq
  exact (add_right_cancel eq).symm

theorem Reverses.impossible (rev : Reverses f) (inj : Function.Injective f) : False := by
  have a := rev.entry inj (i:=pos e 0) (j:=pos e 1) ((pos_inj e).ne (by decide)) (unit (pos e 1))
  have b := rev.entry inj (i:=pos e 1) (j:=pos e 2) ((pos_inj e).ne (by decide)) (unit (pos e 2))
  rw [Pairing.unit_eq,one_smul] at b
  rw [Pairing.unit_eq,one_smul,b,Pi.smul_apply,smul_eq_mul,Pairing.unit_ne
    ((pos_inj e).ne (by decide : (0 : Fin 64) ≠ 2)),mul_zero,neg_zero,zero_smul] at a
  have hz := congrFun (inj (a.trans (map_zero f).symm)) (pos e 0)
  rw [Pairing.unit_eq] at hz
  exact one_ne_zero hz

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Effects of twisting and inverse transpose on the paired blocks -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem Semi.twist_trv (σ : R ≃+* R) {i j : Fin r} (ne : i ≠ j) (c : R) :
    action (twist σ r) (trv ne c) = trv ne (σ c) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨w,rfl⟩ := (twist σ r).surjective v
  have a : twist σ r (unit i) = unit i := by
    have eq : (Pi.single i 1 : Vec R r) = unit i := funext fun k => Pi.single_apply _ _ k
    rw [← eq,twist_single]
  rw [intertwine,trv_eval,trv_eval,map_add,scale,map_mul,a]
  rfl

theorem negPos_inj (e) : Function.Injective (negPos e) :=
  (Fin.castAdd_injective 128 e).comp (Fin.natAdd_injective 64 64)

variable {i j : Fin 64} (ne : i ≠ j) (s : R)

noncomputable def paired (e : Nat) (ne : i ≠ j) (s : R) :=
  trv ((pos_inj e).ne ne) s * trv ((negPos_inj e).ne ne.symm) (-s)

theorem paired_eval (v : Vec R (128+e)) : paired e ne s v = shear e i j s v := by
  unfold paired
  rw [mul_apply_eq_comp,trv_eval,trv_eval,shear_eq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pairing.unit_ne (opposite_ne j j),mul_zero,zero_add]

theorem graph_paired : graph (paired e ne s) = paired e ne.symm (-s) := by
  rw [paired,paired,map_mul,graph_trv,graph_trv]

theorem Semi.twist_paired (σ : R ≃+* R) :
    action (twist σ (128+e)) (paired e ne s) = paired e ne (σ s) := by
  rw [paired,paired,map_mul,twist_trv,twist_trv,map_neg]

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Descent through the scalar kernel -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ImageMap

variable (p : ImageMap K T) {F : LinearGroup R r →* LinearGroup R r} {θ : MulAut (Carrier T)}

def Induces (p : ImageMap K T) (F : LinearGroup R r →* LinearGroup R r) (θ : MulAut (Carrier T)) :=
  ∀ x ∈ K, F x ∈ K ∧ p.project (F x) = Carrier.number θ (p.project x)

theorem central (simple : SimpleQuotients.NonabelianSimple T) (x : K) :
    p.hom x = 1 ↔ ∀ y : K, x*y = y*x := by
  constructor
  · intro eq y
    obtain ⟨c,h⟩ := (p.kernel x).mp eq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change x.val (y.val v) = y.val (x.val v)
    rw [h,h,map_smul]
  intro comm
  apply Carrier.of_val
  apply Mixed.center simple
  intro t
  obtain ⟨y,eq⟩ := p.onto ⟨t⟩
  have a := congrArg p.hom (comm y)
  rw [map_mul,map_mul,eq] at a
  have b := congrArg Carrier.val a
  change T.mul _ t = T.mul t _ at b
  rw [conjugate,b,T.mul_assoc,T.mul_inv,T.mul_one]

theorem descend [Finite R] (simple : SimpleQuotients.NonabelianSimple T)
    (inj : Function.Injective F) (mem : ∀ x ∈ K, F x ∈ K) :
    ∃ θ : MulAut (Carrier T), p.Induces F θ := by
  have : Finite (LinearGroup R r) := finiteGL
  let f : K →* K := (F.comp K.subtype).codRestrict K (fun x => mem x x.property)
  have onto : Function.Surjective f := Finite.surjective_of_injective
    (fun x y h => Subtype.ext (inj (congrArg Subtype.val h)))
  have ker : p.hom.ker ≤ (p.hom.comp f).ker := by
    intro x hx
    apply (p.central simple (f x)).mpr
    intro y
    obtain ⟨z,rfl⟩ := onto y
    rw [← map_mul,← map_mul,(p.central simple x).mp hx]
  let g := p.hom.liftOfSurjective p.onto ⟨p.hom.comp f,ker⟩
  have eq (x) : g (p.hom x) = p.hom (f x) :=
    p.hom.liftOfRightInverse_comp_apply _ _ ⟨p.hom.comp f,ker⟩ x
  have surj : Function.Surjective g := by
    intro y
    obtain ⟨z,rfl⟩ := p.onto y
    obtain ⟨x,rfl⟩ := onto z
    exact ⟨_,eq x⟩
  refine ⟨MulEquiv.ofBijective g ⟨(Finite.injective_iff_surjective).mpr surj,surj⟩,fun x hx =>
    ⟨mem x hx,?_⟩⟩
  rw [p.project_mem hx,p.project_mem (mem x hx)]
  exact congrArg Carrier.val (eq ⟨x,hx⟩).symm

end ImageMap

end

section
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

/-! ## Field actions with the optional graph involution -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

noncomputable def diagram (b : Bool) : LinearGroup R r →* LinearGroup R r :=
  if b then graph else MonoidHom.id _

theorem diagram_sq (b : Bool) (x : LinearGroup R r) : diagram b (diagram b x) = x := by
  cases b
  · rfl
  exact graph_graph _

theorem diagram_det (b : Bool) {x : LinearGroup R r} (h : LinearEquiv.det x = 1) :
    LinearEquiv.det (diagram b x) = 1 := by
  cases b
  · exact h
  change LinearEquiv.det (graph x) = 1
  rw [graph_det,h,_root_.inv_one]

namespace Semi

noncomputable def matrixAction (b : Bool) (f : Semi σ r) := (action f).comp (diagram b)

theorem matrix_inj (b : Bool) (f : Semi σ r) : Function.Injective (matrixAction b f) := by
  intro x y h
  have eq : diagram b x = diagram b y := by
    apply LinearEquiv.ext
    intro v
    have a := LinearEquiv.congr_fun h (f v)
    change action f (diagram b x) _ = action f (diagram b y) _ at a
    rw [intertwine,intertwine] at a
    exact f.injective a
  exact (diagram_sq b x).symm.trans ((congrArg (diagram b) eq).trans (diagram_sq b y))

theorem matrix_special (b : Bool) (f : Semi σ r) (x : LinearGroup R r)
    (h : LinearEquiv.det x = 1) : LinearEquiv.det (matrixAction b f x) = 1 := by
  apply Units.ext
  rw [matrixAction,MonoidHom.comp_apply,determinant,diagram_det b h,Units.val_one,map_one]

theorem matrix_adjust (b : Bool) (f : Semi σ r) (x) :
    adjust f * matrixAction b (twist σ r) x * (adjust f)⁻¹ = matrixAction b f x :=
  twist_adjust _ _

end Semi

end

section
open SWP.LinearSeries (natural flatten unpack flatten_unpack same_of_flat same_eq)
variable (u : LinearGroup R (128+e) ≃ Fin l)
variable {K : Subgroup (LinearGroup R (128+e))} {σ : R ≃+* R}

/-! ## The induced action on the numbered elementary copy -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem space_paired {i j : Fin 64} (ne : i ≠ j) (s : R) (g) :
    Pairing.Elementary (spaceAction u) i j s g ↔ u.symm g = paired e ne s := by
  constructor
  · intro hg
    apply LinearEquiv.ext
    intro v
    have a := congrArg flatten (same_eq (hg (unpack v)))
    rw [space_eval,flatten_unpack] at a
    rw [paired_eval]
    exact a
  intro eq v
  apply same_of_flat
  rw [space_eval,eq,paired_eval,shear_flat]

namespace Semi

noncomputable def part (u : LinearGroup R (128+e) ≃ Fin l) (σ : R ≃+* R) (b : Bool)
    (g : Fin l) := u (matrixAction b (twist σ _) (u.symm g))

theorem part_hom (σ : R ≃+* R) (b : Bool) :
    KernelTests.Hom (transportGroup u) (transportGroup u) (part u σ b) := by
  intro x y
  apply u.symm.injective
  simp only [part,index.mul,u.symm_apply_apply,map_mul]

theorem same (σ : R ≃+* R) (b : Bool) :
    Offered.SameOnBlocks (spaceAction u) σ (part u σ b) := by
  cases b
  · left
    intro i j s g ne el
    rw [space_paired u ne] at el ⊢
    rw [part,u.symm_apply_apply,el]
    exact twist_paired ne s σ
  right
  intro i j s g ne el
  rw [space_paired u ne] at el
  rw [space_paired u ne.symm,part,u.symm_apply_apply,el]
  change action (twist σ _) (graph (paired e ne s)) = _
  rw [graph_paired,twist_paired,map_neg]

end Semi

end

section
open SWP.LinearSeries (natural flatten unpack flatten_unpack same_of_flat same_eq)
variable (u : LinearGroup R (128+e) ≃ Fin l)
variable {K : Subgroup (LinearGroup R (128+e))} {σ : R ≃+* R}

/-! ## Semilinear actions give natural representatives in Lemma 8.25 -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open Semi (matrixAction twist adjust part)

theorem ImageMap.Induces.natural {p : ImageMap K T} {b : Bool} {f : Semi σ (128+e)}
    {θ : MulAut (Carrier T)} (h : p.Induces (matrixAction b f) θ) :
    Offered.Natural (spaceAction u) (inside u K) (quotientMap u p) (Carrier.number θ) := by
  refine ⟨σ,part u σ b,u (adjust f),⟨map_add _,map_mul _,map_one _⟩,Semi.part_hom u σ b,
    Semi.same u σ b,?_⟩
  intro x hx
  obtain ⟨mem,eq⟩ := h _ hx
  let y := matrixAction b f (u.symm x)
  refine ⟨(transportGroup u).one,u y,?_,?_,?_,?_⟩
  · intro z
    rw [(transportGroup u).mul_one,(transportGroup u).one_mul]
  · rw [inside,u.symm_apply_apply]
    exact mem
  · apply u.symm.injective
    rw [index.conj,index.mul,index.one,one_mul,part,u.symm_apply_apply,
      u.symm_apply_apply,u.symm_apply_apply,Semi.matrix_adjust]
  rw [quotientMap,u.symm_apply_apply]
  exact eq

end

end SWP.ClassicalGeometry
