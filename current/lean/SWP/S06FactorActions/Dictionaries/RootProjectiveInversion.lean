import SWP.S06FactorActions.Models.RootLinearCopy
import SWP.Foundations.Mathlib.ProjectiveGroups

/-! # The full inverse image of a finite projective representation -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
variable {m n d q r : Nat} {T : FinGroup m} {R : Type} [Field R]

section
variable {A B : Type} [Group A] [Group B]

def transportGroup (e : A ≃ Fin n) : FinGroup n where
  mul i j := e (e.symm i * e.symm j)
  one := e 1
  inv i := e (e.symm i)⁻¹
  mul_assoc i j k := by simp [mul_assoc]
  mul_one i := by simp
  one_mul i := by simp
  mul_inv i := by simp
  inv_mul i := by simp

/-- A faithful projective action is expressed in the ambient group,
without choosing any compatible lifts. -/
structure Faithful (T : FinGroup m) (f : Fin m → B) : Prop where
  mul : ∀ x y, f (T.mul x y) = f x * f y
  inj : Function.Injective f

variable {f : Fin m → B}

theorem Faithful.one (h : Faithful T f) : f T.one = 1 := by
  have eq := h.mul T.one T.one
  rw [T.one_mul] at eq
  exact mul_left_cancel ((mul_one (f T.one)).trans eq).symm

theorem Faithful.inverse (h : Faithful T f) (x : Fin m) : f (T.inv x) = (f x)⁻¹ := by
  apply mul_left_cancel (a:=f x)
  rw [← h.mul,T.mul_inv,h.one,mul_inv_cancel]

def preimage (h : Faithful T f) (π : A →* B) : Subgroup A where
  carrier := {g | ∃ t, f t = π g}
  one_mem' := ⟨T.one,by rw [h.one,map_one]⟩
  mul_mem' := by
    rintro a b ⟨s,p⟩ ⟨t,q⟩
    exact ⟨T.mul s t,by rw [h.mul,p,q,map_mul]⟩
  inv_mem' := by
    rintro a ⟨t,p⟩
    exact ⟨T.inv t,by rw [h.inverse,p,map_inv]⟩

theorem Faithful.pullback [Finite A] (h : Faithful T f) (π : A →* B)
    (surj : Function.Surjective π) :
    ∃ n, ∃ G : FinGroup n, ∃ g : Fin n → A,
      Faithful G g ∧ ∃ τ, SimpleQuotients.Epi G T τ ∧ ∀ i, π (g i) = f (τ i) := by
  classical
  let K := preimage h π
  let _ : Fintype K := Fintype.ofFinite K
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let G := transportGroup e
  let g := fun i => (e.symm i).val
  have hg : Faithful G g := by
    constructor
    · intro x y
      change (e.symm (e (e.symm x * e.symm y))).val = _
      rw [e.symm_apply_apply]
      rfl
    exact Subtype.val_injective.comp e.symm.injective
  have lift (i) : ∃ x, f x = π (g i) := (e.symm i).property
  choose τ eq using lift
  refine ⟨_,G,g,hg,τ,⟨?_,?_⟩,fun i => (eq i).symm⟩
  · intro x y
    apply h.inj
    rw [eq,h.mul,eq,eq,hg.mul,map_mul]
  intro t
  obtain ⟨a,ha⟩ := surj (f t)
  let z : K := ⟨a,t,ha.symm⟩
  refine ⟨e z,h.inj ?_⟩
  rw [eq]
  dsimp only [g]
  rw [e.symm_apply_apply]
  exact ha

end

/-! ## The matrix section of a projective action over its given field -/

abbrev General (d : Nat) (R : Type) [Field R] := Matrix.GeneralLinearGroup (Fin d) R
abbrev ProjectiveGroup (d : Nat) (R : Type) [Field R] := Matrix.ProjGenLinGroup (Fin d) R

theorem linear_apply (L : (Fin d → R) →ₗ[R] (Fin d → R)) :
    LinearSeries.Linear L := by
  intro s x y
  change L (s • x + y) = s • L x + L y
  rw [map_add,map_smul]

noncomputable def act (g : General d R) : Module.End R (Fin d → R) :=
  (Matrix.GeneralLinearGroup.toLin g).val

theorem act_one : act (1 : General d R) = 1 := by
  rw [act,map_one]; rfl

theorem act_mul (g h : General d R) : act (g*h) = act g * act h := by
  rw [act,map_mul]; rfl

theorem act_injective : Function.Injective (act (R:=R) (d:=d)) :=
  Units.val_injective.comp Matrix.GeneralLinearGroup.toLin.injective

theorem Faithful.linear {G : FinGroup n} {g : Fin n → General d R} (a : Faithful G g) :
    Bands.Linear G (fun i => LinearSeries.matrix (act (g i))) := by
  have app (i) (v) : Rank.mv (LinearSeries.matrix (act (g i))) v = act (g i) v :=
    (linear_apply _).eval v
  refine ⟨⟨CosetWords.whole_subgroup G,?_,?_⟩,?_⟩
  · intro v i
    rw [app,a.one,act_one]
    rfl
  · intro i j _ _ v l
    rw [app,app,app,a.mul,act_mul,mul_apply_eq_comp]
  intro i h
  apply a.inj
  apply act_injective
  apply LinearMap.ext
  intro v
  rw [a.one,act_one,← app]
  exact funext (h v)

theorem section_of_projective [Fintype R] {f : Fin m → ProjectiveGroup d R}
    (a : Faithful T f) : Bands.SectionOf R T d := by
  classical
  obtain ⟨n,G,g,h,τ,ep,_⟩ := a.pullback Matrix.ProjGenLinGroup.mk
    Matrix.ProjGenLinGroup.mk_surjective
  exact ⟨n,G,_,h.linear,τ,ep⟩

section
variable {E : Type} [Field E]

/-! ## Numbering the matrix field once per cardinality -/

theorem section_transfer (h : Bands.SectionOf R T d) (f : R ≃+* E) :
    Bands.SectionOf E T d := by
  obtain ⟨n,G,Z,faith,π,ep⟩ := h
  have inc : SimultaneousLinear.Embedding f := ⟨map_zero _,map_one _,map_add _,map_mul _⟩
  refine ⟨n,G,_,⟨LinearSeries.extended_rep inc faith.rep,?_⟩,π,ep⟩
  intro x eq
  apply faith.inj x
  intro v i
  apply f.injective
  change LinearSeries.castVec f (Rank.mv (Z x) v) i = _
  rw [LinearSeries.cast_mv inc]
  exact eq _ _

/-- No compatibility between the concrete fields supplied for different
models is required. -/
noncomputable def numberedFields : Bands.Fields := by
  classical
  intro q
  exact if h : Nonempty (Field (Fin q)) then
    some (Classical.choice h) else none

theorem number_section [Fintype R] (h : Bands.SectionOf R T d)
    {Q : Nat} (sz : Fintype.card R = Q) :
    ∃ F, numberedFields Q = some F ∧ @Bands.SectionOf m (Fin Q) F T d := by
  classical
  have nonempty : Nonempty (Field (Fin Q)) :=
    ⟨(Fintype.equivFinOfCardEq sz).symm.field⟩
  let f := Classical.choice nonempty
  let _ : Field (Fin Q) := f
  have iso := FiniteField.ringEquivOfCardEq (sz.trans (Fintype.card_fin Q).symm)
  refine ⟨f,?_,section_transfer h iso⟩
  unfold numberedFields
  rw [dite_eq_left nonempty]

end

/-! ## The projective groups in the classical rows of A.6 -/

/-- Isomorphism with the projective image of an actual matrix subgroup.
The projection is the quotient of GL by its scalar matrices. -/
def ProjectiveImage (T : FinGroup m) (S : Subgroup (General d R)) :=
  ∃ e : Fin m ≃ ↥(S.map Matrix.ProjGenLinGroup.mk),
    ∀ x y, e (T.mul x y) = e x * e y

theorem ProjectiveImage.sectionOf [Fintype R] {S : Subgroup (General d R)}
    (a : ProjectiveImage T S) : Bands.SectionOf R T d := by
  obtain ⟨e,mul⟩ := a
  have h : Faithful T (fun i => (e i).val) :=
    ⟨fun i j => congrArg Subtype.val (mul i j),Subtype.val_injective.comp e.injective⟩
  exact section_of_projective h

/-- Natural dimensions and field sizes in the rows A and twisted A,
and in the remaining classical rows B, C, D and twisted D. -/
def Shape (r q d Q : Nat) :=
  (d = r+1 ∧ (Q = q ∨ Q = q^2)) ∨ ((d = 2*r ∨ d = 2*r+1) ∧ Q = q)

theorem Shape.bounds {Q : Nat} (s : Shape r q d Q) (r₀ : 9 ≤ r) (q₀ : 2 ≤ q) :
    Q ≤ q^2 ∧ 0 < d ∧ d ≤ 3*r := by
  have h : q ≤ q^2 := (pow_one q).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  unfold Shape at s
  omega

/-- Only the projective realization and parameters of the classical
entries in A.6 are relevant here. The subgroup itself can be arbitrary. -/
inductive ClassicalEntry (T : FinGroup m) (r q : Nat) : Prop where
  | image {d : Nat} {R : Type} [Field R] [Fintype R] {S : Subgroup (General d R)}
      (sz : Shape r q d (Fintype.card R)) (realize : ProjectiveImage T S) :
      ClassicalEntry T r q

/-- The Lie list with its natural projective models above rank eight.
The predicate F retains the choice of type labels for A.7 and A.8. -/
def lieList (F : Degree.Family) : Degree.Family := fun T r q =>
  F T r q ∧ 2 ≤ q ∧ (9 ≤ r → ClassicalEntry T r q)

theorem numbered_models (F : Degree.Family) :
    Bands.ClassicalModels (lieList F) numberedFields := by
  intro n T r q desc big
  cases desc.2.2 big with
  | @image d R _ _ S sz h =>
    obtain ⟨le,pos,dim⟩ := sz.bounds big desc.2.1
    have b : 2 ≤ Fintype.card R := Fintype.one_lt_card
    exact ⟨_,_,b,le,pos,dim,number_section h.sectionOf rfl⟩

section
open SWP.WordMerge (Candidate Succeeds)
open SWP.DyadicCalendar (ceilLog)
open SWP.ModelBounds (ListInput Second AltFamily)
open SWP.OrbitBudget (Fee Different)
variable {F : Degree.Family} {Alt : AltFamily}

/-! ## Proposition 6.29 from the classical entries in the classification -/

theorem lie_degree {k} (p : Degree.DegreeInput F k) : Degree.DegreeInput (lieList F) k :=
  ⟨p.1,fun ih => p.2 ih.1⟩

theorem lie_order {k} (p : Degree.OrderInput F k) : Degree.OrderInput (lieList F) k :=
  fun ih => p ih.1

/-- No consistent choices of numbered fields or lifts of the projective
actions are part of the input. They are constructed before the scale. -/
theorem inversion (names : ∃ f E, ListInput (lieList F) Alt f E)
    (degree : ∃ u, Degree.DegreeInput F u) (orders : ∃ c, Degree.OrderInput F c)
    (two : ∀ z : Schedule.Model, Readout.Two z.group)
    (ore : ∀ z : Schedule.Model, Mixed.Ore z.group) (h : Nat) :
    ∃ C, ∀ K a b, 2 ≤ K → a ≤ K^h → ∀ Z : Fin b → Fee, (∀ i, (Z i).degree ≤ K) →
      (∀ i j, i ≠ j → Different (Z i).model (Z j).model) →
      (∀ i, Second Alt (Z i).model) →
      ∃ u, u+1 ≤ 2^(C*(ceilLog K * ceilLog K)) ∧
      ∃ P : Candidate a, (∀ i, (P i).length = u) ∧
        ∀ n (G : FinGroup n) S, Bands.Allowed a (fun i => (Z i).model.group) n G S →
          Succeeds G S P := by
  obtain ⟨u,p⟩ := degree
  obtain ⟨c,t⟩ := orders
  exact Bands.inversion names ⟨u,lie_degree p⟩ ⟨c,lie_order t⟩ (numbered_models F) two ore h

end

end SWP.ClassicalGeometry
