import SWP.S06FactorActions.Models.RootSemiRatio

/-! # Counting fibers and choosing the outer transversal -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Ambient Kind)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}
open SWP.Pairing (unit)
variable {T : FinGroup m}

/-- A code distinguishing points of every fiber suffices for surjectivity
when the upper bound on the target is attained. -/
theorem cover_of_fibers {A B C : Type} [Finite B] [Finite C] [Nonempty C]
    (f : A → B) (rel : A → A → C → Prop)
    (encode : ∀ x y, f x = f y → ∃ c, rel x y c)
    (decode : ∀ x y z c, rel x y c → rel x z c → y = z)
    (bound : Nat.card B * Nat.card C ≤ Nat.card A) : Function.Surjective f := by
  classical
  let base : Set.range f → A := fun y => y.property.choose
  let tag (x : A) : Set.range f := ⟨f x,x,rfl⟩
  choose key prop using fun x => encode (base (tag x)) x (tag x).property.choose_spec
  let pair (x) := (f x,key x)
  have inj : Function.Injective pair := by
    intro x y eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have c : tag x = tag y := Subtype.ext a
    have h := prop x
    rw [c,b] at h
    exact decode _ _ _ _ h (prop y)
  rw [← Nat.card_prod] at bound
  have onto := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj,le_antisymm (Nat.card_le_card_of_injective _ inj) bound⟩).2
  intro y
  obtain ⟨x,eq⟩ := onto (y,Classical.arbitrary C)
  exact ⟨x,congrArg Prod.fst eq⟩

theorem comparison_of_all {F : FinGroup l} {A : Ambient F R 64 e}
    {L : Fin l → Prop} {π : Fin l → Fin m}
    (all : ∀ θ : MulAut (Carrier T), Offered.Natural A L π (Carrier.number θ)) :
    Offered.Comparison A L T π := by
  classical
  let P (k) := ∃ ν : Fin k → Fin m → Fin m,
    (∀ i, Outer.Auto T (ν i)) ∧ ModelBounds.DistinctOuter T ν
  let B := Nat.card (Fin m → Fin m)
  have zero : P 0 := ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  obtain ⟨ν,auto,dist⟩ := Nat.findGreatest_spec (Nat.zero_le B) zero
  refine ⟨_,ν,?_,auto,dist,fun i => all (Carrier.ofAuto (auto i))⟩
  intro k f a d
  have inj : Function.Injective f := fun i j eq => d i j T.one (fun x => by
    rw [conjugate_one,eq])
  have small := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at small
  exact Nat.le_findGreatest small ⟨f,a,d⟩

section
open scoped commutatorElement
open SWP.LinearSeries (lift)
variable [Fintype R] {J K : Subgroup (LinearGroup R (128+(h+h+b)))} {k : Kind}

/-! ## The numerical comparison with A.15 -/

/-- The displayed factor in A.15. Here r denotes the Lie rank,
q the field parameter and b the dimension of the final summand.
In the two A rows the natural dimension is r+1. -/
def outerFactor (r q b : Nat) : Kind → Nat
  | .linear => 2*Nat.gcd (r+1) (q-1)
  | .symplectic => Nat.gcd 2 (q-1)
  | .unitary => Nat.gcd (r+1) (q+1)
  | .orthogonal =>
    if b = 1 then 2 else 2*Nat.gcd 4 (if b = 0 then q^r-1 else q^r+1)

noncomputable def absoluteDegree (R : Type) [Field R] [Fintype R] :=
  Nat.log (ringChar R) (Fintype.card R)

/-- A.15 with |Inn(T)| = m. Only the numerical upper bound is used. -/
def OrderBound (R : Type) [Field R] [Fintype R] (T : FinGroup m) (r q b : Nat) (k : Kind) :=
  Nat.card (MulAut (Carrier T)) ≤ m * absoluteDegree R * outerFactor r q b k

theorem finiteTwists : Finite (R ≃+* R) :=
  Finite.of_injective (fun σ : R ≃+* R => (⇑σ : R → R))
    (fun _ _ h => RingEquiv.ext (congrFun h))

theorem degree_le_twists : absoluteDegree R ≤ Nat.card (R ≃+* R) := by
  let p := ringChar R
  obtain ⟨n,pp,_⟩ := FiniteField.card R p
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have : Finite (R ≃+* R) := finiteTwists
  have a : Fintype.card R = p ^ Module.finrank (ZMod p) R := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=R),ZMod.card]
  unfold absoluteDegree
  rw [a,Nat.log_pow pp.one_lt,← IsGalois.card_aut_eq_finrank]
  exact Nat.card_le_card_of_injective AlgEquiv.toRingEquiv AlgEquiv.toRingEquiv_injective

omit [Fintype R] in
theorem ImageMap.card {K J : Subgroup (LinearGroup R d)} (p : ImageMap K T) (le : K ≤ J) :
    Nat.card J = K.relIndex J * (m * Nat.card p.hom.ker) := by
  have index : p.hom.ker.index = m := by
    rw [Subgroup.index_eq_card,Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective p.hom p.onto).toEquiv,Carrier.card]
  have eq := K.relIndex_mul_card J
  rw [inf_eq_left.mpr le,← p.hom.ker.index_mul_card,index] at eq
  exact eq.symm

end

section
variable {B L : Type} {J K : Subgroup (LinearGroup R (128+e))} {k : Kind}

/-! ## Parameters for counting natural representatives -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open Semi (matrixAction)
namespace Choices

abbrev Params (J : Subgroup (LinearGroup R r)) (B L : Type) :=
  (R ≃+* R) × B × L × J

theorem size [Fintype R] (p : ImageMap K T) (le : K ≤ J)
    (idx : K.relIndex J = indexSize q (Fintype.card R) k)
    (upper : OrderBound R T r q b k) (C : Rˣ → Prop)
    (bound : outerFactor r q b k * Nat.card {c // C c} ≤ Nat.card B * Nat.card L *
      indexSize q (Fintype.card R) k * Nat.card p.hom.ker) :
    Nat.card (MulAut (Carrier T)) * Nat.card {c // C c} ≤ Nat.card (Params J B L) := by
  have a := Nat.mul_le_mul_right (Nat.card {c // C c}) upper
  unfold Params
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,p.card le,idx]
  refine a.trans ?_
  rw [Nat.mul_assoc (m * absoluteDegree R)]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left m degree_le_twists) bound).trans ?_
  exact le_of_eq (by ring)

abbrev Twists (R : Type) [Field R] (r : Nat) (L : Type) :=
  ∀ σ : R ≃+* R, L → Semi σ r

def transform (s : Twists R (128+e) L) (x : Params J B L) : Semi x.1 (128+e) :=
  x.2.2.2.val.trans (s x.1 x.2.2.1)

end Choices

end

section
variable {B L : Type} {J K : Subgroup (LinearGroup R (128+e))} {k : Kind}

/-! ## Coding the scalar ambiguity in one automorphism fiber -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open Semi (matrixAction)
namespace Choices
variable (s : Twists R (128+e) L) (C : Rˣ → Prop) (flag : B → Bool) (p : ImageMap K T)

def Separates (s : Twists R (128+e) L) (J : Subgroup (LinearGroup R (128+e))) :=
  ∀ σ t u (x y : J), (∀ v, s σ t (x.val v) = s σ u (y.val v)) → t = u

def Scalars (s : Twists R (128+e) L) (J : Subgroup (LinearGroup R (128+e))) (C : Rˣ → Prop) :=
  ∀ σ t u (x y : J) (c : Rˣ), (∀ v, s σ t (x.val v) = c.val • s σ u (y.val v)) → C c

def Code (x y : Params J B L) (c : {c // C c}) :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ ∀ v, transform s y v = c.val.val • transform s x v

theorem decode (distinct : Separates s J) (x y z : Params J B L) (c : {c // C c})
    (a : Code s C x y c) (b : Code s C x z c) : y = z := by
  rcases x with ⟨σ,d,i,x⟩
  rcases y with ⟨τ,e,j,y⟩
  rcases z with ⟨φ,f,k,z⟩
  obtain ⟨rfl,rfl,ya⟩ := a
  obtain ⟨rfl,rfl,za⟩ := b
  have eq (v) : s σ j (y.val v) = s σ k (z.val v) := (ya v).trans (za v).symm
  obtain rfl := distinct _ _ _ _ _ eq
  have h : y = z := Subtype.ext (LinearEquiv.ext fun v => (s σ j).injective (eq v))
  rw [h]

theorem encode [Fintype R] (bet : Between K J)
    (act : ∀ {n} (v : J ≃ Fin n), Action (transportGroup v) (table v))
    (inj : Function.Injective flag) (allow : ∀ d, GraphAllowed K (flag d))
    (sc : Scalars s J C)
    {x y : Params J B L} {θ : MulAut (Carrier T)}
    (ax : p.Induces (matrixAction (flag x.2.1) (transform s x)) θ)
    (ay : p.Induces (matrixAction (flag y.2.1) (transform s y)) θ) :
    ∃ c, Code s C x y c := by
  obtain ⟨d,e,c,h⟩ := ax.unique ay (allow _) (allow _) bet act
  refine ⟨⟨c,?_⟩,e,inj d,h⟩
  rcases x with ⟨σ,b,i,x⟩
  rcases y with ⟨τ,b',j,y⟩
  change σ = τ at e
  subst τ
  exact sc σ j i y x c h

end Choices

end

section
variable {B L : Type} {J K : Subgroup (LinearGroup R (128+e))} {k : Kind}

/-! ## From a counted family of similarities to the full comparison -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open Semi (matrixAction)
namespace Choices
variable (s : Twists R (128+e) L) (C : Rˣ → Prop) (flag : B → Bool) (p : ImageMap K T)

def Normalizes (s : Twists R (128+e) L) (flag : B → Bool)
    (J K : Subgroup (LinearGroup R (128+e))) :=
  ∀ σ t (g : J) d, ∀ x ∈ K, matrixAction (flag d) (g.val.trans (s σ t)) x ∈ K

theorem comparison [Fintype R] [Finite B] [Finite L]
    (simple : SimpleQuotients.NonabelianSimple T) (bet : Between K J)
    (act : ∀ {n} (v : J ≃ Fin n), Action (transportGroup v) (table v))
    (idx : K.relIndex J = indexSize q (Fintype.card R) k)
    (upper : OrderBound R T r q b k) (one : C 1)
    (inj : Function.Injective flag) (allow : ∀ d, GraphAllowed K (flag d))
    (normal : Normalizes s flag J K) (distinct : Separates s J) (sc : Scalars s J C)
    (bound : outerFactor r q b k * Nat.card {c // C c} ≤ Nat.card B * Nat.card L *
      indexSize q (Fintype.card R) k * Nat.card p.hom.ker)
    (u : LinearGroup R (128+e) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p) := by
  classical
  have : Nonempty {c // C c} := ⟨1,one⟩
  have : Finite (MulAut (Carrier T)) := Carrier.finiteAut T
  choose f lift using fun x : Params J B L =>
    p.descend simple (Semi.matrix_inj (flag x.2.1) (transform s x))
      (normal x.1 x.2.2.1 x.2.2.2 x.2.1)
  have surj : Function.Surjective f := by
    apply cover_of_fibers f (Code s C)
      _ (decode s C distinct) (size p bet.sub idx upper C bound)
    intro x y eq
    exact encode s C flag p bet act inj allow sc (lift x) (eq.symm ▸ lift y)
  apply comparison_of_all
  intro θ
  obtain ⟨x,rfl⟩ := surj θ
  exact (lift x).natural u

end Choices

end

/-! ## Counting scalar matrices in the projective kernel -/

def dilate (r : Nat) (c : Rˣ) : LinearGroup R r := LinearEquiv.smulOfUnit c

theorem dilate_apply (c : Rˣ) (x : Vec R r) : dilate r c x = c.val • x := rfl

theorem dilate_det (c : Rˣ) : LinearEquiv.det (dilate r c) = c^r := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (c.val • (LinearMap.id : Vec R r →ₗ[R] Vec R r)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_fin]
  simp

theorem dilate_inj : Function.Injective (dilate (R:=R) (128+e)) := by
  intro c d eq
  apply Units.ext
  have a := congrFun (LinearEquiv.congr_fun eq (unit (pos e 0))) (pos e 0)
  rw [dilate_apply,dilate_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pairing.unit_eq,mul_one,mul_one] at a
  exact a

theorem scalars_card [Fintype R] (d) :
    Nat.card {c : Rˣ // c^d = 1} = Nat.gcd d (Fintype.card R-1) := by
  change Nat.card (powMonoidHom d : Rˣ →* Rˣ).ker = _
  rw [IsCyclic.card_powMonoidHom_ker,Nat.card_units,Nat.card_eq_fintype_card,Nat.gcd_comm]

theorem all_scalars [Fintype R] :
    Nat.card {_c : Rˣ // True} = Fintype.card R-1 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),Nat.card_units,
    Nat.card_eq_fintype_card]

theorem ImageMap.lower [Fintype R] {K : Subgroup (LinearGroup R (128+e))} (p : ImageMap K T)
    (d : Nat) (mem : ∀ c : Rˣ, c^d = 1 → dilate (128+e) c ∈ K) :
    Nat.gcd d (Fintype.card R-1) ≤ Nat.card p.hom.ker := by
  have : Finite (LinearGroup R (128+e)) := finiteGL
  let f : {c : Rˣ // c^d = 1} → p.hom.ker := fun c =>
    ⟨⟨_,mem _ c.property⟩,(p.kernel _).mpr ⟨c.val,dilate_apply _⟩⟩
  rw [← scalars_card (R:=R)]
  exact Nat.card_le_card_of_injective f (fun x y eq =>
    Subtype.ext (dilate_inj (congrArg (fun a : p.hom.ker => a.val.val) eq)))

section
variable {K J : Subgroup (LinearGroup R r)} {σ τ : R ≃+* R}

/-! ## Counting linear, field and graph actions for PSL -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open Choices (Twists)
variable [Fintype R]

theorem linear_comparison (p : ImageMap (special (⊤ : Subgroup (LinearGroup R (128+e)))) T)
    (simple : SimpleQuotients.NonabelianSimple T)
    (idx : (special (⊤ : Subgroup (LinearGroup R (128+e)))).relIndex ⊤ = Fintype.card R-1)
    (upper : OrderBound R T (127+e) (Fintype.card R) b .linear)
    (u : LinearGroup R (128+e) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u (special ⊤)) T (quotientMap u p) := by
  let s : Twists R (128+e) Unit := fun σ _ => Semi.twist σ _
  let C : Rˣ → Prop := fun _ => True
  refine Choices.comparison (k:=.linear) (q:=Fintype.card R) s C (id : Bool → Bool) p simple (between_special _)
    (fun v => .linear (top_full v)) idx upper trivial Function.injective_id (fun _ _ => rfl)
    ?_ (fun _ _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ _ _ => trivial) ?_ u
  · intro σ t g d x h
    exact ⟨trivial,MonoidHom.mem_ker.mpr
      (Semi.matrix_special _ _ _ (MonoidHom.mem_ker.mp h.2))⟩
  have a := p.lower (128+e) (fun c eq =>
    ⟨trivial,MonoidHom.mem_ker.mpr ((dilate_det _).trans eq)⟩)
  dsimp only [C]
  rw [all_scalars,outerFactor,indexSize,Nat.card_unique (α:=Unit),
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl,
    show 127+e+1 = 128+e by omega]
  exact (le_of_eq (by ring : 2 * Nat.gcd (128+e) (Fintype.card R-1) * (Fintype.card R-1) =
    2 * 1 * (Fintype.card R-1) * Nat.gcd (128+e) (Fintype.card R-1))).trans
      (Nat.mul_le_mul_left _ a)

end

end SWP.ClassicalGeometry
