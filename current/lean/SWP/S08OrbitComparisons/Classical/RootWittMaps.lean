import SWP.S06FactorActions.Models.RootGroupChart

/-! # Witt extension for nonsingular classical forms -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b e h l t q r u : Nat}
open SWP.Pairing (unit combine dot pairing)
open SWP.Rank (mv)
open SWP.LinearSeries (Linear matrix)

section
open SWP.Coefficients (Shape Formal Operator EqF)
variable {P : Polar R (128+e)}

/-- The three types of forms in A.14. For quadratic spaces we record
both the quadratic function and its polarization. -/
inductive ClassicalForm {E : Type} (B : E → E → R) (σ : R ≃+* R)
    (ε : R) (quad : Bool) : Prop where
  | alternating (off : quad = false) (triv : ∀ s, σ s = s) (sign : ε = -1)
      (alt : ∀ x, B x x = 0)
  | hermitian (off : quad = false) (twist : ∃ s, σ s ≠ s) (sign : ε = 1)
  | quadratic (onQ : quad = true) (triv : ∀ s, σ s = s) (sign : ε = 1)

/-- The vanishing radical makes both kernel intersections in A.14 zero. -/
structure NonsingularForm {E : Type} [AddCommGroup E] [Module R E]
    (B : E → E → R) (Q : E → R) (σ : R ≃+* R) (ε : R) (quad : Bool) : Prop where
  kind : ClassicalForm B σ ε quad
  invol : ∀ s, σ (σ s) = s
  first : ∀ (s : R) x y z, B (s • x + y) z = σ s * B x z + B y z
  second : ∀ (s : R) x y z, B x (s • y + z) = s * B x y + B x z
  reverse : ∀ x y, B x y = ε * σ (B y x)
  kernel : ∀ x, (∀ y, B x y = 0) → x = 0
  value : quad = true → ∀ (s : R) x y, Q (s • x + y) = Q y + (s*s*Q x + s*B x y)

/-- A.14 for nonsingular ambient spaces. The images of two injective
linear maps from a common space are the two subspaces. Their induced
isometry sends f(x) to g(x). Neither subspace need be nonsingular. -/
def WittExtension :=
  ∀ {R : Type} [Field R] [Fintype R] {E : Type} [AddCommGroup E] [Module R E]
    [FiniteDimensional R E] {B : E → E → R} {Q : E → R} {σ : R ≃+* R} {ε : R} {quad : Bool},
    NonsingularForm B Q σ ε quad →
    ∀ {U : Type} [AddCommGroup U] [Module R U] (f g : U →ₗ[R] E),
      Function.Injective f → Function.Injective g →
      (∀ x y, B (f x) (f y) = B (g x) (g y)) →
      (quad = true → ∀ x, Q (f x) = Q (g x)) →
      ∃ a : E ≃ₗ[R] E, ((∀ x y, B (a x) (a y) = B x y) ∧
        (quad = true → ∀ x, Q (a x) = Q x)) ∧ ∀ x, a (f x) = g x

theorem Frame.kind (D : Frame P) : ClassicalForm P.B P.σ P.eps P.quad := by
  cases flag : P.quad with
  | true =>
    obtain ⟨triv,sgn,_⟩ := P.quadratic flag
    exact .quadratic rfl triv sgn
  | false =>
    rcases P.bilinear flag with alt|⟨sgn,twist⟩
    · have step (s : R) : P.σ s + s * P.eps = 0 := by
        have h := alt (s • unit (pos e 0) + unit (negPos e 0))
        rw [P.first,P.second,P.second,alt,alt,D.left,D.right,
          Pairing.unit_eq,Pairing.unit_eq,mul_zero,zero_add,mul_one,mul_one,add_zero] at h
        exact h
      have sgn : P.eps = -1 := by
        have one := step 1
        rw [map_one,one_mul] at one
        exact neg_eq_of_add_eq_zero_right one |>.symm
      refine .alternating rfl (fun s => ?_) sgn alt
      have h := step s
      rw [sgn,mul_neg_one,← sub_eq_add_neg] at h
      exact sub_eq_zero.mp h
    exact .hermitian rfl twist sgn

theorem Frame.nonsingular (D : Frame P) :
    NonsingularForm P.B P.Q P.σ P.eps P.quad := by
  refine ⟨D.kind,P.invol,P.first,P.second,P.reverse,?_,fun q => (P.quadratic q).2.2⟩
  intro x h
  apply funext
  apply P.kernel
  intro y
  rw [P.reverse,h,map_zero,mul_zero]

theorem WittExtension.planes [Fintype R] (w : WittExtension) (D : Frame P) :
    P.PlaneExtension :=
  fun f g => w D.nonsingular f g

end

section
open SWP.Coefficients (Formal Operator EqF)
variable {P : Polar R (128+e)}

/-! ## Passing between linear maps and the four coefficient blocks -/

namespace WittMaps

omit [Field R] in
theorem eqF_iff {x y : Formal R l} : EqF x y ↔ x = y := by
  constructor
  · intro h
    exact Prod.ext (funext h.1) (funext h.2)
  rintro rfl
  exact EqF.refl _

variable {H : Vec R b → Vec R l → Formal R l}

def applyBoth (H : Vec R b → Vec R l → Formal R l) (x : Vec R b × Vec R l) :=
  H x.1 x.2

theorem mix (h : Coefficients.Embedding H) (s : R) (x y) :
    applyBoth H (s • x + y) = s • applyBoth H x + applyBoth H y :=
  eqF_iff.mp (h.add s x.1 y.1 x.2 y.2)

theorem zero (h : Coefficients.Embedding H) : applyBoth H 0 = 0 := by
  have e := mix h 1 0 0
  rw [one_smul,zero_add,one_smul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def ofEmbedding (h : Coefficients.Embedding H) :
    (Vec R b × Vec R l) →ₗ[R] Formal R l where
  toFun := applyBoth H
  map_add' x y := by simpa only [one_smul] using mix h 1 x y
  map_smul' s x := by simpa only [zero h,add_zero,RingHom.id_apply] using mix h s x 0

theorem injective (h : Coefficients.Embedding H) : Function.Injective (ofEmbedding h) := by
  intro x y e
  obtain ⟨u,v⟩ := h.inj (x:=x.1) (y:=y.1) (s:=x.2) (t:=y.2) (eqF_iff.mpr e)
  exact Prod.ext (funext u) (funext v)

variable (a : Formal R l ≃ₗ[R] Formal R l)

def blocks : Operator R l :=
  ⟨matrix (fun x => (a (x,0)).1),matrix (fun y => (a (0,y)).1),
   matrix (fun x => (a (x,0)).2),matrix (fun y => (a (0,y)).2)⟩

theorem act (x : Formal R l) : (blocks a).act x = a x := by
  have left (s : R) (u v : Vec R l) :
      a (combine s u v,0) = s • a (u,0) + a (v,0) := by
    rw [← map_smul,← map_add]
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add]
    rfl
  have right (s : R) (u v : Vec R l) :
      a (0,combine s u v) = s • a (0,u) + a (0,v) := by
    rw [← map_smul,← map_add]
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add]
    rfl
  have t : Linear (fun u => (a (u,0)).1) := fun s u v => congrArg Prod.fst (left s u v)
  have c : Linear (fun u => (a (0,u)).1) := fun s u v => congrArg Prod.fst (right s u v)
  have z : Linear (fun u => (a (u,0)).2) := fun s u v => congrArg Prod.snd (left s u v)
  have b : Linear (fun u => (a (0,u)).2) := fun s u v => congrArg Prod.snd (right s u v)
  dsimp only [blocks,Operator.act]
  rw [t.eval,c.eval,z.eval,b.eval]
  change a (x.1,0) + a (0,x.2) = a x
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem witt [Fintype R] (w : WittExtension) {D : Coefficients.Shape R l} {σ : R ≃+* R} {ε : R}
    (form : NonsingularForm D.B D.value σ ε D.quad) (b : Nat) : Coefficients.Witt D b := by
  intro _ F G f g h
  obtain ⟨u,⟨pair,val⟩,move⟩ := w form (ofEmbedding f) (ofEmbedding g) (injective f)
    (injective g) (fun x y => h.pair x.1 y.1 x.2 y.2) (fun q x => h.value q x.1 x.2)
  refine ⟨blocks u,blocks u.symm,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x y
    rw [act,act,pair]
  · intro q x
    rw [act,val q]
  · intro x
    rw [eqF_iff,act,act,LinearEquiv.apply_symm_apply]
  · intro x
    rw [eqF_iff,act,act,LinearEquiv.symm_apply_apply]
  intro x s
  rw [eqF_iff,act]
  exact move (x,s)

end WittMaps

end

section
open SWP.Coefficients (Formal Operator EqF)
variable {P : Polar R (128+e)}

/-! ## The classical form on a column space plus its dual -/

namespace WittMaps

variable {U : Polar R r} (F : Rank.Rows R r l)

theorem pair (U : Polar R r) (x y : Formal R l) :
    (U.shape F).B x y = U.B (mv F x.1) (mv F y.1) + pairing U.σ x.1 y.2 +
      U.eps * U.σ (pairing U.σ y.1 x.2) := by
  rw [Coefficients.Shape.B,Coefficients.Shape.read]
  unfold Coefficients.Shape.left pairing
  rw [Coefficients.dot_add,← U.left]
  rfl

theorem first_pair (σ : R ≃+* R) (s : R) (x y z : Vec R l) :
    pairing σ (s • x + y) z = σ s * pairing σ x z + pairing σ y z := by
  have e : (fun i => σ ((s • x + y) i)) =
      σ s • (fun i => σ (x i)) + (fun i => σ (y i)) := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    rfl
  unfold pairing
  rw [e,dot_add,dot_smul]

theorem second_pair (σ : R → R) (s : R) (x y z : Vec R l) :
    pairing σ x (s • y + z) = s * pairing σ x y + pairing σ x z := by
  unfold pairing
  rw [Pairing.dot_comm,dot_add,dot_smul,Pairing.dot_comm y,Pairing.dot_comm z]

theorem mv_add (s : R) (x y : Vec R l) : mv F (s • x + y) = s • mv F x + mv F y :=
  Linear.mv F s x y

theorem first (U : Polar R r) (s : R) (x y z : Formal R l) :
    (U.shape F).B (s • x + y) z = U.σ s * (U.shape F).B x z + (U.shape F).B y z := by
  simp only [pair,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    mv_add,U.first,first_pair,second_pair,map_add,map_mul]
  ring

theorem second (U : Polar R r) (s : R) (x y z : Formal R l) :
    (U.shape F).B x (s • y + z) = s * (U.shape F).B x y + (U.shape F).B x z := by
  simp only [pair,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    mv_add,U.second,first_pair,second_pair,map_add,map_mul,U.invol]
  ring

theorem reverse (D : Frame P) (F : Rank.Rows R (128+e) l) (x y : Formal R l) :
    (P.shape F).B x y = P.eps * P.σ ((P.shape F).B y x) := by
  have cancel (t : R) : P.eps * (P.σ P.eps * t) = t := by
    cases D.kind with
    | alternating _ _ sgn => rw [sgn,map_neg,map_one,neg_one_mul,neg_one_mul,neg_neg]
    | hermitian _ _ sgn | quadratic _ _ sgn => rw [sgn,map_one,one_mul,one_mul]
  rw [pair,pair,map_add,map_add,map_mul,P.invol,mul_add,mul_add,cancel,← P.reverse]
  exact add_right_comm _ _ _

theorem kind (D : Frame P) (F : Rank.Rows R (128+e) l) :
    ClassicalForm (P.shape F).B P.σ P.eps (P.shape F).quad := by
  cases D.kind with
  | hermitian q twist sgn => exact .hermitian q twist sgn
  | quadratic q triv sgn => exact .quadratic q triv sgn
  | alternating q triv sgn alt =>
    refine .alternating q triv sgn ?_
    intro x
    rw [pair,alt,triv,sgn,neg_one_mul,zero_add,add_neg_cancel]

end WittMaps

end

section
open SWP.Coefficients (Formal Operator EqF)
variable {P : Polar R (128+e)}

/-! ## Witt extension in the actual coefficient space -/

namespace WittMaps

variable (U : Polar R r) (F : Rank.Rows R r l)

theorem value (q : (U.shape F).quad = true) (x : Formal R l) :
    (U.shape F).value x = U.Q (mv F x.1) + dot x.1 x.2 := by
  rw [Coefficients.Shape.value,U.quadratic_coordinates q]

theorem cross (s : R) (x y u v : Vec R l) :
    dot (s • x + y) (s • u + v) =
      s*s*dot x u + dot y v + s*(dot x v + dot y u) := by
  rw [dot_add,dot_smul,Pairing.dot_comm x,Pairing.dot_comm y,dot_add,dot_add,
    dot_smul,dot_smul,Pairing.dot_comm u x,Pairing.dot_comm v x,
    Pairing.dot_comm u y,Pairing.dot_comm v y]
  ring

theorem quadratic (q : (U.shape F).quad = true) (s : R) (x y : Formal R l) :
    (U.shape F).value (s • x + y) =
      (U.shape F).value y + (s*s*(U.shape F).value x + s*(U.shape F).B x y) := by
  obtain ⟨triv,sgn,val⟩ := U.quadratic q
  simp only [value U F q,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    pair,mv_add,val,cross,pairing,triv,sgn]
  ring

theorem column_form (D : Frame P) (F : Rank.Rows R (128+e) l) :
    NonsingularForm (P.shape F).B (P.shape F).value P.σ P.eps (P.shape F).quad := by
  refine ⟨kind D F,P.invol,first F P,second F P,reverse D F,?_,quadratic P F⟩
  intro x h
  exact eqF_iff.mp ((P.valid F).regular x h)

end WittMaps

/-- A.14 applies even when the given columns of F are dependent.
The cross-pairing makes the larger ambient form nonsingular. -/
theorem WittExtension.columns [Fintype R] (w : WittExtension) (D : Frame P) :
    P.ColumnExtension :=
  fun {_ b} F => WittMaps.witt w (WittMaps.column_form D F) b

end

end SWP.ClassicalGeometry
