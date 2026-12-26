import SWP.Foundations.Mathlib.QuadraticAlgebras
import SWP.S06FactorActions.Models.RootFormOdd

/-! # Writing the anisotropic binary form as a multiple of a norm -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a d e h n t q p r : Nat}
open SWP.Pairing (unit)
variable {σ τ : R ≃+* R}

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {f : Semi σ r} {c : Rˣ}
variable {W : Polar R (128+(h+h+2))}
open QuadraticAlgebra (linearEquivTuple)

theorem tail_two (h : Nat) (x y : R) :
    tail h ![x,y] = x • tail h (unit 0 : Vec R 2) + y • tail h (unit 1 : Vec R 2) := by
  rw [← tail_scale,← tail_scale,← tail_add]
  apply congrArg (tail h)
  funext i
  fin_cases i <;> simp [unit]

theorem binary_formula (q : W.quad = true) (x y : R) :
    W.Q (tail h ![x,y]) = x*x * W.Q (tail h (unit 0)) + y*y * W.Q (tail h (unit 1)) +
      x*y * W.B (tail h (unit 0)) (tail h (unit 1)) := by
  rw [tail_two,W.add_value q,W.qscale q,W.qscale q,W.smul_left,W.smul_right,(W.quadratic q).1]
  ring

theorem binary_polynomial (q : W.quad = true)
    (anis : ∀ z : Vec R 2, W.Q (tail h z) = 0 → z = 0) :
    ∃ (a : Rˣ) (s t : R), (∀ x, x^2 ≠ s+t*x) ∧
      ∀ x y : R, W.Q (tail h ![x,y]) = a.val * (x*x+t*x*y-s*y*y) := by
  let d := W.Q (tail h (unit 0))
  let s := - W.Q (tail h (unit 1)) / d
  let t := W.B (tail h (unit 0)) (tail h (unit 1)) / d
  have nz : d ≠ 0 := by
    intro z
    have e := congrFun (anis _ z) 0
    rw [Pairing.unit_eq] at e
    exact one_ne_zero e
  have eq (x y : R) : W.Q (tail h ![x,y]) = d * (x*x+t*x*y-s*y*y) := by
    rw [binary_formula q]
    dsimp only [s,t]
    change x*x*d + _ + _ = _
    field_simp
    ring
  refine ⟨Units.mk0 d nz,s,t,?_,eq⟩
  intro x hx
  have zero : W.Q (tail h ![-x,1]) = 0 := by
    rw [eq,neg_mul_neg,← sq,hx]
    ring
  have a := congrFun (anis _ zero) 1
  exact one_ne_zero (α:=R) a

end

section

/-! ## A quadratic field model for the anisotropic plane -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {f : Semi σ r} {c : Rˣ}
variable {W : Polar R (128+(h+h+2))}
open QuadraticAlgebra (linearEquivTuple)

inductive NormPlane (W : Polar R (128+(h+h+2))) : Prop where
  | model {E : Type} [Field E] [Finite E] [Algebra R E]
      (dim : Module.finrank R E = 2) (g : E ≃ₗ[R] Vec R 2) (a : Rˣ)
      (eq : ∀ x, W.Q (tail h (g x)) = a.val * Algebra.norm R x) : NormPlane W

theorem binary_field [Fintype R] (q : W.quad = true)
    (anis : ∀ z : Vec R 2, W.Q (tail h z) = 0 → z = 0) : NormPlane W := by
  obtain ⟨a,s,t,nz,eq⟩ := binary_polynomial q anis
  have : Fact (∀ x, x^2 ≠ s+t*x) := ⟨nz⟩
  have : Finite (QuadraticAlgebra R s t) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd s t).symm
  refine .model (QuadraticAlgebra.finrank_eq_two s t) (linearEquivTuple s t) a ?_
  intro x
  rw [Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.linearEquivTuple_apply,
    QuadraticAlgebra.norm_def,eq]

end

section

/-! ## Extending field actions to finite extensions -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {f : Semi σ r} {c : Rˣ}
variable {E : Type} [Field E] [Algebra R E] [Finite E] [Fintype R]

theorem lift_twist (σ : R ≃+* R) :
    ∃ τ : E ≃+* E, ∀ x : R, τ (algebraMap R E x) = algebraMap R E (σ x) := by
  let p := ringChar R
  obtain ⟨n,pp,_⟩ := FiniteField.card R p
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero p := ⟨pp.ne_zero⟩
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let _ : Algebra (ZMod p) E := ((algebraMap R E).comp (algebraMap (ZMod p) R)).toAlgebra
  have comm (x : ZMod p) : σ (algebraMap (ZMod p) R x) = algebraMap (ZMod p) R x := by
    rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  let a := AlgEquiv.ofCommutes (R:=ZMod p) σ comm
  obtain ⟨i,hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) R).2 a
  refine ⟨(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ i.val).toRingEquiv,fun x => ?_⟩
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ i.val)
    (algebraMap R E x) = algebraMap R E (a x)
  change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) R ^ i.val = a at hi
  rw [← hi,AlgEquiv.coe_pow,AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,map_pow]

omit [Fintype R] in
theorem norm_twist (σ : R ≃+* R) (τ : E ≃+* E)
    (eq : ∀ x : R, τ (algebraMap R E x) = algebraMap R E (σ x)) (x : E) :
    Algebra.norm R (τ x) = σ (Algebra.norm R x) := by
  apply (algebraMap R E).injective
  rw [← eq,FiniteField.algebraMap_norm_eq_pow,FiniteField.algebraMap_norm_eq_pow,map_pow]

end

section

/-! ## All multipliers for the nonsplit even orthogonal form -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {f : Semi σ r} {c : Rˣ}
variable {W : Polar R (128+(h+h+2))}
open QuadraticAlgebra (linearEquivTuple)

theorem norm_multiplier [Fintype R] {E : Type} [Field E] [Algebra R E] [Finite E]
    (a c : Rˣ) (σ : R ≃+* R) :
    ∃ f : E ≃ₛₗ[(σ : R →+* R)] E,
      ∀ x, a.val * Algebra.norm R (f x) = c.val * σ (a.val * Algebra.norm R x) := by
  obtain ⟨τ,eq⟩ := lift_twist (E:=E) σ
  let t : E ≃ₛₗ[(σ : R →+* R)] E :=
    { τ.toAddEquiv with
      map_smul' := by
        intro s x
        change τ (s • x) = σ s • τ x
        rw [Algebra.smul_def,Algebra.smul_def,map_mul,eq] }
  let k := c * (Units.map σ.toMonoidHom a) / a
  obtain ⟨d,z⟩ := FiniteField.unitsMap_norm_surjective R E k
  have y := congrArg Units.val z
  simp only [k,Units.coe_map,Units.val_mul,Units.val_div_eq_div_val] at y
  change Algebra.norm R d.val = c.val * σ a.val / a.val at y
  refine ⟨t.trans ((LinearEquiv.smulOfUnit (M:=E) d).restrictScalars R),fun x => ?_⟩
  change a.val * Algebra.norm R (d.val * τ x) = _
  rw [map_mul,y,norm_twist σ τ eq,map_mul,← mul_assoc,mul_div_cancel₀ _ a.ne_zero,mul_assoc]

theorem binary_multipliers [Fintype R] (D : WittBasis W) (onQ : W.quad = true)
    (anis : ∀ z : Vec R 2, W.Q (tail h z) = 0 → z = 0) :
    Multipliers W (fun _ a => a) := by
  cases binary_field onQ anis with
  | @model E _ _ _ dim g a eq =>
    intro σ c
    obtain ⟨f,hf⟩ := norm_multiplier (E:=E) a c σ
    refine ⟨_,extend_quadratic D onQ c (g.symm.trans (f.trans g)) ?_⟩
    intro z
    obtain ⟨x,rfl⟩ := g.surjective z
    rw [LinearEquiv.trans_apply,g.symm_apply_apply,LinearEquiv.trans_apply,eq,eq,hf]

end

end SWP.ClassicalGeometry
