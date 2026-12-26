import SWP.S08OrbitComparisons.Classical.RootWittBasis

/-! # The dual half of a hyperbolic basis including the Hermitian twist -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b d e h n t q r u : Nat}
open SWP.Pairing (unit)
open SWP.Rank (mv zeros)
open SWP.LinearSeries (matrix)
variable {G : FinGroup n}
open SWP.Pairing (dot pairing)
open SWP.LinearSeries (Linear pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))} {Z : Fin n → Mat R (128+(h+h+b))}
variable {σ : R ≃+* R} {f : Vec R h ≃ₗ[R] Vec R h}

theorem dot_add (x y z : Vec R h) : dot (x + y) z = dot x z + dot y z := by
  have e : dot ((1 : R) • x + y) z = 1 * dot x z + dot y z := Rank.dot_combine 1 x y z
  rwa [one_smul,one_mul] at e

theorem dot_smul (a : R) (x y : Vec R h) : dot (a • x) y = a * dot x y := by
  have e : dot (a • x + 0) y = a * dot x y + dot 0 y := Rank.dot_combine a x 0 y
  have t : dot 0 y = 0 := Rank.dot_zero y
  rwa [add_zero,t,add_zero] at e

def functional (y : Vec R h) : Func R h where
  toFun x := dot x y
  map_add' x z := dot_add x z y
  map_smul' s x := dot_smul s x y

def coeff (σ : R ≃+* R) (c : Func R h) : Vec R h := fun i => σ (c (unit i))

theorem pairing_coeff (σ : R ≃+* R) (c : Func R h) (x : Vec R h) :
    pairing σ x (coeff σ c) = σ (c x) := by
  symm
  refine expand_semilinear σ (fun v => σ (c v)) ?_ ?_ x
  · change σ (c 0) = 0
    rw [map_zero,map_zero]
  intro t u v
  change σ (c (t • u + v)) = _
  rw [map_add,map_smul,smul_eq_mul,map_add,map_mul]

theorem coeff_pairing (inv : ∀ a, σ (σ a) = a) (c : Func R h) (x : Vec R h) :
    pairing σ (coeff σ c) x = c x := by
  have e := pairing_coeff (RingEquiv.refl R) c x
  unfold pairing coeff at *
  rw [Pairing.dot_comm]
  simp only [inv]
  exact e

def dualNumbers (σ : R ≃+* R) (h : Nat) : Func R h ≃+ Vec R h where
  toFun := coeff σ
  invFun y := functional (fun i => σ.symm (y i))
  left_inv c := by
    apply LinearMap.ext
    intro x
    change dot x (fun i => σ.symm (σ (c (unit i)))) = c x
    simp only [RingEquiv.symm_apply_apply]
    exact pairing_coeff (RingEquiv.refl R) _ _
  right_inv y := by
    funext i
    change σ (dot (unit i) (fun j => σ.symm (y j))) = y i
    rw [Pairing.unit_dot,RingEquiv.apply_symm_apply]
  map_add' c d := by
    funext i
    exact map_add σ (c (unit i)) (d (unit i))

/-! ## Parametrizing the residual space by a vector, a functional and a tail -/

theorem pair_add (x u : Vec R a) (y v : Vec R b) :
    pair (x + u) (y + v) = pair x y + pair u v := by
  have h : pair ((1 : R) • x + u) ((1 : R) • y + v) = (1 : R) • pair x y + pair u v :=
    LinearSeries.pair_combine 1 x u y v
  simpa only [one_smul] using h

theorem pair_zero : pair (0 : Vec R a) (0 : Vec R b) = 0 := by
  have h := pair_add (0 : Vec R a) 0 (0 : Vec R b) 0
  rw [add_zero,add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem pair_smul (s : R) (x : Vec R a) (y : Vec R b) :
    pair (s • x) (s • y) = s • pair x y := by
  have h : pair (s • x + 0) (s • y + 0) = s • pair x y + pair (0 : Vec R a) (0 : Vec R b) :=
    LinearSeries.pair_combine s x 0 y 0
  simpa only [pair_zero,add_zero] using h

def coordinates (σ : R ≃+* R) (h b : Nat) :
    (Vec R h × Func R h × Vec R b) ≃+ Vec R (h+h+b) where
  toFun w := pair (pair w.1 (dualNumbers σ h w.2.1)) w.2.2
  invFun z := (front (front z),(dualNumbers σ h).symm (back (front z)),back z)
  left_inv w := by simp only [front_pair,back_pair,AddEquiv.symm_apply_apply]
  right_inv z := by simp only [AddEquiv.apply_symm_apply,pair_parts]
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,pair_add]

theorem coord_add (σ : R ≃+* R) (a a' : Vec R 128) (x x' : Vec R h)
    (c c' : Func R h) (z z' : Vec R b) :
    point (coordinates σ h b) a x c z + point (coordinates σ h b) a' x' c' z' =
      point (coordinates σ h b) (a+a') (x+x') (c+c') (z+z') := by
  rw [point,point,point,← pair_add,← map_add]
  rfl

theorem coord_smul (σ : R ≃+* R) (s : R) (a : Vec R 128) (x : Vec R h)
    (c : Func R h) (z : Vec R b) :
    s • point (coordinates σ h b) a x c z =
      point (coordinates σ h b) (s • a) (s • x) (σ.symm s • c) (s • z) := by
  have eq : coeff σ (σ.symm s • c) = s • coeff σ c := by
    funext i
    change σ (σ.symm s * c (unit i)) = s * σ (c (unit i))
    rw [map_mul,RingEquiv.apply_symm_apply]
  change s • pair a (pair (pair x (coeff σ c)) z) =
    pair _ (pair (pair _ (coeff σ _)) _)
  rw [eq,pair_smul,pair_smul,pair_smul]

/-! ## The residual change of basis acts contragrediently on functionals -/

def diagonal (σ : R ≃+* R) (b : Nat) (f : Vec R h ≃ₗ[R] Vec R h)
    (v : Vec R (128+(h+h+b))) :=
  let w := (coordinates σ h b).symm (back v)
  point (coordinates σ h b) (front v) (f w.1) (w.2.1.comp f.symm.toLinearMap) w.2.2

theorem diagonal_point (σ : R ≃+* R) (a : Vec R 128) (x : Vec R h)
    (c : Func R h) (z : Vec R b) :
    diagonal σ b f (point (coordinates σ h b) a x c z) =
      point (coordinates σ h b) a (f x) (c.comp f.symm.toLinearMap) z := by
  simp only [diagonal,point,front_pair,back_pair,AddEquiv.symm_apply_apply]

theorem diagonal_inverse (σ : R ≃+* R) (b : Nat) (f : Vec R h ≃ₗ[R] Vec R h)
    (v : Vec R (128+(h+h+b))) : diagonal σ b f.symm (diagonal σ b f v) = v := by
  obtain ⟨a,x,c,z,rfl⟩ := point_cases (D:=coordinates σ h b) v
  have e : (c.comp f.symm.toLinearMap).comp f.toLinearMap = c := by
    ext w
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  rw [diagonal_point,diagonal_point,LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply,e]

def diagonalEquiv (σ : R ≃+* R) (b : Nat) (f : Vec R h ≃ₗ[R] Vec R h) :
    Vec R (128+(h+h+b)) ≃ₗ[R] Vec R (128+(h+h+b)) where
  toFun := diagonal σ b f
  invFun := diagonal σ b f.symm
  left_inv := diagonal_inverse σ b f
  right_inv := diagonal_inverse σ b f.symm
  map_add' v w := by
    obtain ⟨a,x,c,z,rfl⟩ := point_cases (D:=coordinates σ h b) v
    obtain ⟨a',x',c',z',rfl⟩ := point_cases (D:=coordinates σ h b) w
    rw [coord_add,diagonal_point,diagonal_point,diagonal_point,coord_add,map_add]
    rfl
  map_smul' s v := by
    obtain ⟨a,x,c,z,rfl⟩ := point_cases (D:=coordinates σ h b) v
    rw [coord_smul,diagonal_point,diagonal_point,map_smul]
    change _ = s • _
    rw [coord_smul]
    rfl

section

/-! ## The form evaluated on vector and dual coordinates -/

def outerPart (h : Nat) (a : Vec R 128) (z : Vec R b) :=
  pair a (pair (0 : Vec R (h+h)) z)

namespace Residual

variable (dataW : Residual U)

theorem outside (a : Vec R 128) (z : Vec R b) :
    dataW.chart.Outside (outerPart h a z) := by
  simp only [Chart.Outside,chart,outerPart,back_pair,front_pair]
  exact ⟨rfl,rfl⟩

theorem mix (a : Vec R 128) (x : Vec R h) (c : Func R h) (z : Vec R b) :
    point (coordinates U.σ h b) a x c z = dataW.chart.mix x (coeff U.σ c) (outerPart h a z) := by
  have form (x : Vec R h) (c : Func R h) (z : Vec R b) :
      coordinates U.σ h b (x,c,z) = pair (pair x (coeff U.σ c)) z := rfl
  simp only [point,form,Chart.mix,chart,outerPart,lift,inject,
    show ∀ n, zeros R n = (0 : Vec R n) from fun _ => rfl,← pair_add,zero_add,add_zero]

include dataW in
theorem pair_form (a a' : Vec R 128) (x x' : Vec R h)
    (c c' : Func R h) (z z' : Vec R b) :
    U.B (point (coordinates U.σ h b) a x c z) (point (coordinates U.σ h b) a' x' c' z') =
    U.σ (c' x) + (U.eps * c x' + U.B (outerPart h a z) (outerPart h a' z')) := by
  rw [dataW.mix,dataW.mix,dataW.chart.pair (dataW.outside _ _) (dataW.outside _ _),pairing_coeff,
    coeff_pairing U.invol]

include dataW in
theorem quadratic_form (q : U.quad = true) (a : Vec R 128) (x : Vec R h)
    (c : Func R h) (z : Vec R b) :
    U.Q (point (coordinates U.σ h b) a x c z) = c x + U.Q (outerPart h a z) := by
  have eq := pairing_coeff U.σ c x
  unfold pairing at eq
  simp only [(U.quadratic q).1] at eq
  rw [dataW.mix,dataW.chart.value q (dataW.outside _ _),eq]

end Residual

end

/-! ## Diagonal actions on the residual pairs in all four families -/

theorem Residual.preserves (H : Residual U) (f : Vec R h ≃ₗ[R] Vec R h) :
    U.Preserves (diagonalEquiv U.σ b f) := by
  constructor
  · intro v w
    obtain ⟨a,x,c,z,rfl⟩ := point_cases (D:=coordinates U.σ h b) v
    obtain ⟨a',x',c',z',rfl⟩ := point_cases (D:=coordinates U.σ h b) w
    simp only [diagonalEquiv,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      diagonal_point,H.pair_form,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  intro q v
  obtain ⟨a,x,c,z,rfl⟩ := point_cases (D:=coordinates U.σ h b) v
  simp only [diagonalEquiv,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    diagonal_point,H.quadratic_form q,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

theorem Residual.paired (H : Residual U) (full : U.Full Z) : Paired Z h b := by
  refine ⟨coordinates U.σ h b,?_⟩
  intro f
  obtain ⟨s,eq⟩ := full.realize _ (H.preserves f)
  exact ⟨s,fun a x c z => (eq _).trans (diagonal_point (f:=f) U.σ a x c z)⟩

theorem linear_realize {Y : Fin n → Mat R r} (full : BlockReader.Full G Y)
    (g : Vec R r ≃ₗ[R] Vec R r) : ∃ a, ∀ x, mv (Y a) x = g x := by
  have lin (u : Vec R r ≃ₗ[R] Vec R r) : Linear u := by
    intro s x y
    change u (s • x + y) = s • u x + u y
    rw [map_add,map_smul]
  have inv : MatrixReader.Inverse (matrix g) (matrix g.symm) := by
    apply inverse_of_actions
    · intro x
      rw [(lin _).eval,(lin _).eval,g.symm_apply_apply]
    intro x
    rw [(lin _).eval,(lin _).eval,g.apply_symm_apply]
  obtain ⟨a,ha,_⟩ := full _ _ inv
  exact ⟨a,fun x => (funext (MatrixReader.same_mv ha x)).trans ((lin _).eval _)⟩

theorem linear_paired (full : BlockReader.Full G Z) : Paired Z h b := by
  refine ⟨coordinates (RingEquiv.refl R) h b,?_⟩
  intro f
  obtain ⟨s,eq⟩ := linear_realize full (diagonalEquiv (RingEquiv.refl R) b f)
  exact ⟨s,fun a x c z => (eq _).trans (diagonal_point (f:=f) (RingEquiv.refl R) a x c z)⟩

end SWP.ClassicalGeometry
