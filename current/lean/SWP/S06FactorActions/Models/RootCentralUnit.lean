import SWP.S08OrbitComparisons.Classical.RootAutoReadings

/-! # Matrix units as products of differences of paired shears -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b e h n t q p r u : Nat}
open SWP.Pairing (unit)
open SWP.Rank (mv)
open SWP.BlockReader (Rep)
variable {G : FinGroup n} {X : Fin n → Mat R (128+e)}
variable {σ : R ≃+* R} {i j k : Fin 64}

def changeAt (e : Nat) (i j : Fin 64) (x : Vec R (128+e)) :=
  shear e i j 1 x - x

theorem change_eq (i j : Fin 64) (x : Vec R (128+e)) :
    changeAt e i j x = x (pos e j) • unit (pos e i) + (-x (negPos e i)) • unit (negPos e j) := by
  rw [changeAt,shear_eq,one_mul,neg_one_mul,← add_assoc,add_sub_cancel_right]

theorem change_pos (i j k : Fin 64) (x : Vec R (128+e)) :
    changeAt e i j x (pos e k) = x (pos e j) * unit (pos e i) (pos e k) := by
  rw [change_eq,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pairing.unit_ne (opposite_ne _ _),mul_zero,add_zero]

theorem change_neg (i j k : Fin 64) (x : Vec R (128+e)) :
    changeAt e i j x (negPos e k) = -x (negPos e i) * unit (negPos e j) (negPos e k) := by
  rw [change_eq,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pairing.unit_ne (opposite_ne _ _).symm,mul_zero,zero_add]

theorem changes (ne : i ≠ k) (j) (x : Vec R (128+e)) :
    changeAt e i j (changeAt e j k x) = x (pos e k) • unit (pos e i) := by
  have inj : Function.Injective (negPos e) :=
    (Fin.castAdd_injective 128 e).comp (Fin.natAdd_injective 64 64)
  rw [change_eq,change_pos,change_neg,Pairing.unit_eq,Pairing.unit_ne (inj.ne ne),
    mul_one,mul_zero,neg_zero,zero_smul,add_zero]

section
variable {f : Vec R (128+e) →+ Vec R (128+e)}

/-! ## Centralizing the paired shears on the distinguished axes -/

def Commutes (f : Vec R (128+e) →+ Vec R (128+e)) :=
  ∀ i j : Fin 64, i ≠ j → ∀ v, f (shear e i j 1 v) = shear e i j 1 (f v)

theorem Commutes.change (h : Commutes f) (ne : i ≠ j) (v) :
    f (changeAt e i j v) = changeAt e i j (f v) := by
  rw [changeAt,changeAt,map_sub,h _ _ ne]

theorem Commutes.unit (h : Commutes f) (ne : i ≠ k) (x : Vec R (128+e)) :
    f (x (pos e k) • Pairing.unit (pos e i)) =
      f x (pos e k) • Pairing.unit (pos e i) := by
  obtain ⟨j,u⟩ := Pairing.third (by decide : 3 ≤ 64) ne
  rw [← changes ne j,h.change u.ij,h.change u.jl,changes ne]

theorem Commutes.axis (h : Commutes f) (ne : i ≠ k) :
    f (Pairing.unit (pos e i)) =
      f (Pairing.unit (pos e k)) (pos e k) • Pairing.unit (pos e i) := by
  simpa only [Pairing.unit_eq,one_smul] using h.unit ne (Pairing.unit (pos e k))

theorem Commutes.coeff (h : Commutes f) (i k : Fin 64) :
    f (Pairing.unit (pos e i)) (pos e i) = f (Pairing.unit (pos e k)) (pos e k) := by
  by_cases e : i = k
  · rw [e]
  rw [h.axis e,Pi.smul_apply,smul_eq_mul,Pairing.unit_eq,mul_one]

theorem Commutes.axes (h : Commutes f) :
    ∃ t : R, ∀ i, f (Pairing.unit (pos e i)) = t • Pairing.unit (pos e i) := by
  refine ⟨f (Pairing.unit (pos e 0)) (pos e 0),?_⟩
  intro i
  obtain ⟨k,ne⟩ := Constituent.another (by decide) i
  exact (h.axis ne.symm).trans (congrArg (· • Pairing.unit (pos e i)) (h.coeff k 0))

/-! ## A common scalar on the anchored translates -/

def OnConjugates (G : FinGroup n) (X : Fin n → Mat R (128+e))
    (f : Vec R (128+e) →+ Vec R (128+e)) :=
  ∀ g (i j : Fin 64), i ≠ j → ∀ x,
    f (mv (X g) (shear e i j 1 (mv (X (G.inv g)) x))) =
      mv (X g) (shear e i j 1 (mv (X (G.inv g)) (f x)))

theorem mv_smul (A : Mat R r) (s : R) (v : Vec R r) :
    mv A (s • v) = s • mv A v := map_smul (LinearSeries.endomorphism A) s v

theorem OnConjugates.axes (h : OnConjugates G X f) (rep : Rep G X) (g) :
    ∃ t : R, ∀ i, f (mv (X g) (unit (pos e i))) = t • mv (X g) (unit (pos e i)) := by
  let E := fun g => (LinearSeries.endomorphism (X g)).toAddMonoidHom
  let z := (E (G.inv g)).comp (f.comp (E g))
  have ok : Commutes z := by
    intro i j ne v
    have eq := h g i j ne (mv (X g) v)
    rw [funext (rep.inverse _ _)] at eq
    change mv (X (G.inv g)) (f (mv (X g) _)) = _
    rw [eq,funext (rep.inverse _ _)]
    rfl
  obtain ⟨t,eq⟩ := ok.axes
  refine ⟨t,fun i => ?_⟩
  have a := congrArg (mv (X g)) (eq i)
  change mv (X g) (mv (X (G.inv g)) (f (mv (X g) _))) = _ at a
  rwa [funext (rep.cancel _ _),mv_smul] at a

theorem OnConjugates.translate (h : OnConjugates G X f) (rep : Rep G X) :
    ∃ t : R, ∀ g, Anchored X g → ∀ i,
      f (mv (X g) (unit (pos e i))) = t • mv (X g) (unit (pos e i)) := by
  obtain ⟨t,eq⟩ := h.axes rep G.one
  refine ⟨t,?_⟩
  rintro g ⟨j,fix⟩
  obtain ⟨s,u⟩ := h.axes rep g
  have a := eq j
  have b := u j
  rw [funext (rep.act_one _)] at a
  rw [fix,a] at b
  have v := congrFun b (pos e j)
  simp only [Pi.smul_apply,smul_eq_mul,Pairing.unit_eq,mul_one] at v
  rw [v]
  exact u

end

/-! ## Anchored scalings of the first reserved axis -/

theorem NullPair.scale {P : Polar R (128+e)} {x : Vec R (128+e)} {s : R}
    (a : NullPair P j x) (hs : s ≠ 0) : NullPair P j (s • x) := by
  obtain ⟨i,ne,nz⟩ := a.apart
  refine ⟨⟨?_,?_⟩,?_,i,ne,mul_ne_zero hs nz⟩
  · rw [P.smul_left,P.smul_right,a.singular.1,mul_zero,mul_zero]
  · intro q
    have h := (P.quadratic q).2.2 s x 0
    simpa only [add_zero,P.qzero q,a.singular.2 q,P.zero_right,mul_zero] using h
  rw [P.smul_right,a.orth,mul_zero]

def scaleAt (i : Fin r) (s : Rˣ) : Vec R r ≃ₗ[R] Vec R r :=
  LinearEquiv.piCongrRight (φ:=fun _ : Fin r => R) (ψ:=fun _ => R)
    (fun j => if j = i then LinearEquiv.smulOfUnit s else LinearEquiv.refl R _)

theorem scaleAt_unit (i j : Fin r) (s : Rˣ) :
    scaleAt i s (unit j) = (if j = i then s.val else 1) • unit j := by
  funext k
  rw [scaleAt,LinearEquiv.piCongrRight_apply,Pi.smul_apply]
  by_cases h : k = j
  · subst k
    split
    · rfl
    exact (one_smul R _).symm
  rw [Pairing.unit_ne h,map_zero,smul_zero]

theorem Action.scale (a : Action G X) {s : R} (hs : s ≠ 0) :
    ∃ g, Anchored X g ∧ mv (X g) (unit (pos e 0)) = s • unit (pos e 0) := by
  cases a with
  | linear full =>
    obtain ⟨g,h⟩ := linear_realize full (scaleAt (pos e 0) (Units.mk0 s hs))
    refine ⟨g,⟨1,?_⟩,?_⟩
    · rw [h,scaleAt_unit,ite_eq_right ((pos_inj e).ne (by decide : (1 : Fin 64) ≠ 0)),one_smul]
    rw [h,scaleAt_unit,ite_eq_left rfl,Units.val_mk0]
  | form D full witt =>
    have p := D.left_pair (by decide : (0 : Fin 64) ≠ 1)
    exact D.move full witt p (p.scale hs)

section
variable {f : Vec R (128+e) →+ Vec R (128+e)}

/-! ## The semilinear centralizer of all translated paired shears -/

theorem OnConjugates.scalar (h : OnConjugates G X f) (rep : Rep G X)
    (a : Action G X) (inj : Function.Injective f)
    (semi : ∀ t v, f (t • v) = σ t • f v) :
    σ = RingEquiv.refl R ∧ ∃ c : R, c ≠ 0 ∧ ∀ v, f v = c • v := by
  obtain ⟨c,same⟩ := h.translate rep
  have axis : f (unit (pos e 0)) = c • unit (pos e 0) := by
    have eq := same G.one ⟨0,funext (rep.act_one _)⟩ 0
    rwa [funext (rep.act_one _)] at eq
  have nz : c ≠ 0 := by
    intro zero
    rw [zero,zero_smul,← map_zero f] at axis
    have eq := congrFun (inj axis) (pos e 0)
    rw [Pairing.unit_eq] at eq
    exact one_ne_zero eq
  have fixed (s : R) : σ s = s := by
    by_cases hz : s = 0
    · rw [hz,map_zero]
    obtain ⟨g,u,eq⟩ := a.scale hz
    have v := same g u 0
    rw [eq,semi,axis,smul_smul,smul_smul] at v
    have ck := congrFun v (pos e 0)
    rw [Pi.smul_apply,Pi.smul_apply,Pairing.unit_eq,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one,mul_comm c] at ck
    exact mul_right_cancel₀ nz ck
  refine ⟨RingEquiv.ext fixed,c,nz,?_⟩
  apply (a.spans rep).1 (fun v => f v = c • v) _ same
  refine ⟨?_,fun h p => (funext h) ▸ p,?_⟩
  · change f 0 = c • 0
    rw [map_zero,smul_zero]
  intro u v s fu fv
  change f (s • u + v) = c • (s • u + v)
  rw [map_add,semi,fixed,fu,fv,smul_add,smul_smul,smul_smul,mul_comm s c]

end

end SWP.ClassicalGeometry
