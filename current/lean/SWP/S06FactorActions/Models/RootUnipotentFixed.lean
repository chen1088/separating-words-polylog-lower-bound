import SWP.S06FactorActions.Models.RootGroupStandard

/-! # Removing projective scalar ambiguity on unipotent elements -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b e h n t p r : Nat}
open SWP.Pairing (unit)
variable {K J : Subgroup (LinearGroup R (128+e))} {i j : Fin 64}
open SWP.LinearSeries (unpack flatten_unpack)

/-- A transformation with square-zero difference from the identity. -/
def Unipotent (g : LinearGroup R r) := ∀ v, g (g v - v) = g v - v

theorem Unipotent.conjugate {g : LinearGroup R r} (h : Unipotent g) (x : LinearGroup R r) :
    Unipotent (x * g * x⁻¹) := by
  intro v
  obtain ⟨w,rfl⟩ := x.surjective v
  change x (g (x.symm (x (g (x.symm (x w))) - x w))) = x (g (x.symm (x w))) - x w
  rw [x.symm_apply_apply,← map_sub,x.symm_apply_apply,h]

theorem Unipotent.eigen {g : LinearGroup R r} (h : Unipotent g)
    {v : Vec R r} {c : R} (nz : v ≠ 0) (eig : g v = c • v) : c = 1 := by
  have a := h v
  rw [eig,map_sub,map_smul,eig,← smul_sub] at a
  have b : (c-1) • (c • v - v) = 0 := by rw [sub_smul,one_smul,a,sub_self]
  by_contra ne
  apply nz
  have p := (smul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr ne)
  have e : (c - 1) • v = 0 := by rw [sub_smul,one_smul,p]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)

theorem Unipotent.fixed {g : LinearGroup R (128+e)} (h : Unipotent g) :
    ∃ v, v ≠ 0 ∧ g v = v := by
  let v : Vec R (128+e) := unit (pos e 0)
  by_cases e : g v = v
  · refine ⟨v,?_,e⟩
    intro z
    have eq := congrFun z (pos _ 0)
    dsimp only [v] at eq
    rw [Pairing.unit_eq] at eq
    exact one_ne_zero eq
  exact ⟨g v-v,sub_ne_zero.mpr e,h v⟩

/-! ## Shears and their conjugates in the classical subgroup -/

theorem exact_unipotent {x y : LinearGroup R (128+e)}
    (hx : Unipotent x) (hy : Unipotent y) (f : Vec R (128+e) →+ Vec R (128+e))
    (inj : Function.Injective f) (h : ∃ c : Rˣ, ∀ v, y (f v) = c.val • f (x v)) :
    ∀ v, y (f v) = f (x v) := by
  obtain ⟨c,eq⟩ := h
  obtain ⟨v,ne,fix⟩ := hx.fixed
  have a := eq v
  rw [fix] at a
  have one := hy.eigen (fun e => ne (inj (e.trans (map_zero f).symm))) a
  intro z
  rw [eq,one,one_smul]

theorem shear_unipotent (ne : i ≠ j) {x : LinearGroup R (128+e)}
    (eq : ∀ v, x v = shear e i j 1 v) : Unipotent x := by
  intro v
  obtain ⟨a,b⟩ := shear_fixed ne (1 : R) v
  rw [eq v,eq,shear_eq i j _ (_ - _)]
  simp only [Pi.sub_apply,a,b,sub_self,mul_zero,zero_smul,zero_add]

theorem Between.shear (bet : Between K J) (v : J ≃ Fin n)
    (act : Action (transportGroup v) (table v)) (ne : i ≠ j) :
    ∃ x ∈ K, ∀ z, x z = ClassicalGeometry.shear e i j 1 z := by
  obtain ⟨x,hx,eq⟩ := act.elementary (table_rep _) (bet.soluble v) i j ne 1 (Pairing.prime R).one
  refine ⟨(v.symm x).val,hx,fun z => ?_⟩
  have a := eq (unpack z)
  rw [table_eval,flatten_unpack] at a
  exact a

theorem Between.conjugate (bet : Between K J) (x : J) {y} (mem : y ∈ K) :
    x.val * y * x.val⁻¹ ∈ K :=
  bet.normal.conj_mem (⟨y,bet.sub mem⟩ : J) mem x

/-! ## The semilinear projective centralizer consists of scalars -/

/-- Projective scalar ambiguities may a priori depend on x. -/
def ProjectiveCentralizer (K : Subgroup (LinearGroup R r)) (f : Vec R r →+ Vec R r) :=
  ∀ x ∈ K, ∃ c : Rˣ, ∀ v, x (f v) = c.val • f (x v)

theorem ProjectiveCentralizer.commutes {f : Vec R (128+e) →+ Vec R (128+e)}
    (comm : ProjectiveCentralizer K f) (bet : Between K J) (v : J ≃ Fin n)
    (act : Action (transportGroup v) (table v)) (inj : Function.Injective f) :
    OnConjugates (transportGroup v) (table v) f := by
  intro g i j ne y
  obtain ⟨x,hx,eq⟩ := bet.shear v act ne
  have uni := (shear_unipotent ne eq).conjugate (v.symm g).val
  have a := exact_unipotent uni uni f inj (comm _ (bet.conjugate (v.symm g) hx)) y
  rw [table_eval,table_eval,table_eval,table_eval,index.inv,← eq,← eq]
  exact a.symm

theorem ProjectiveCentralizer.scalar [Finite R] {f : Vec R (128+e) →+ Vec R (128+e)}
    (comm : ProjectiveCentralizer K f) (bet : Between K J)
    (act : ∀ {n} (v : J ≃ Fin n), Action (transportGroup v) (table v))
    (inj : Function.Injective f) {σ : R ≃+* R}
    (semi : ∀ t v, f (t • v) = σ t • f v) :
    σ = RingEquiv.refl R ∧ ∃ c : Rˣ, ∀ v, f v = c.val • v := by
  have : Finite (LinearGroup R (128+e)) := finiteGL
  let v := Finite.equivFin J
  have a := comm.commutes bet v (act v) inj
  obtain ⟨eq,c,nz,sc⟩ := a.scalar (table_rep _) (act v) inj semi
  exact ⟨eq,Units.mk0 c nz,sc⟩

end SWP.ClassicalGeometry
