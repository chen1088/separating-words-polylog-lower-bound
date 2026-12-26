import SWP.S06FactorActions.Models.RootAxesNull

/-! # Computing pairings in arbitrary columns of a classical space -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat Ambient)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}
open SWP.Pairing (unit combine)
open SWP.Rank (mv zeros)
open SWP.LinearSeries (matrix)
open SWP.BlockReader (Rep)
variable {G : FinGroup n} {X : Fin n → Mat R (128+e)}

section
open SWP.Pairing (dot pairing eye)
open SWP.Coefficients (by_basis Realizes Valid)
variable {P : Polar R r} {F : Rank.Rows R r l} {D : Rank.Rows R l r}

theorem expand_semilinear (σ : R ≃+* R) (f : Vec R l → R) (zero : f (zeros R l) = 0)
    (map : ∀ a x y, f (combine a x y) = σ a * f x + f y) (x) :
    f x = pairing σ x (fun i => f (unit i)) := by
  let row := fun i => f (unit i)
  apply by_basis (fun y => f y = pairing σ y row) _ _ _ _ x
  · exact fun e m => (funext e) ▸ m
  · rw [zero,pairing,show (fun i => σ (zeros R l i)) = zeros R l from
      funext fun _ => map_zero _,Rank.dot_zero]
  · intro i
    have eq : (fun j => σ (unit i j)) = unit i := by
      funext j
      unfold unit
      split
      · exact map_one _
      exact map_zero _
    rw [pairing,eq,Pairing.unit_dot]
  intro a u v p q
  have eq : (fun i => σ (combine a u v i)) =
      combine (σ a) (fun i => σ (u i)) (fun i => σ (v i)) := by
    funext i
    rw [combine,map_add,map_mul]
    rfl
  rw [map,p,q]
  unfold pairing
  rw [eq,Rank.dot_combine]

namespace Polar

variable (P)

def row (x : Vec R r) := fun i => P.B x (unit i)

theorem row_eval (x y) : dot (P.row x) y = P.B x y := by
  rw [Pairing.dot_comm]
  exact (expand_semilinear (RingEquiv.refl R) (P.B x)
    (P.zero_right x) (fun a y z => P.second a x y z) y).symm

def gram (F : Rank.Rows R r l) : Mat R l :=
  fun i j => P.B (mv F (unit i)) (mv F (unit j))

def shape (F : Rank.Rows R r l) : Coefficients.Shape R l :=
  ⟨P.gram F,fun i => P.Q (mv F (unit i)),P.quad,P.σ,fun x => P.eps * P.σ x⟩

theorem column (F : Rank.Rows R r l) (i z) :
    mv (P.gram F) z i = P.B (mv F (unit i)) (mv F z) := by
  let f := fun x => P.B (mv F (unit i)) (mv F x)
  have h : f (zeros R l) = 0 := by
    dsimp only [f]
    rw [(LinearSeries.Linear.mv _).zero]
    exact P.zero_right _
  have m (a x y) : f (combine a x y) = a * f x + f y := by
    dsimp only [f]
    rw [LinearSeries.Linear.mv _ a]
    exact P.second _ _ _ _
  rw [mv,Pairing.dot_comm]
  exact (expand_semilinear (RingEquiv.refl R) f h m z).symm

theorem left (F : Rank.Rows R r l) (x y) :
    (P.shape F).left x (mv (P.gram F) y) = P.B (mv F x) (mv F y) := by
  let f := fun v => P.B (mv F v) (mv F y)
  have h : f (zeros R l) = 0 := by
    dsimp only [f]
    rw [(LinearSeries.Linear.mv _).zero]
    exact P.zero _
  have m (a u v) : f (combine a u v) = P.σ a * f u + f v := by
    dsimp only [f]
    rw [LinearSeries.Linear.mv _ a]
    exact P.first _ _ _ _
  have e : mv (P.gram F) y = fun i => f (unit i) := funext fun i => P.column F i y
  rw [e]
  exact (expand_semilinear _ f h m x).symm

end Polar

end

section
open SWP.Pairing (dot pairing eye)
open SWP.Coefficients (by_basis Realizes Valid)
variable {P : Polar R r} {F : Rank.Rows R r l} {D : Rank.Rows R l r}

/-! ## Gram and quadratic identities for a moving basis -/

namespace Polar

variable (P)

theorem symm (flag : P.quad = true) (x y) : P.B y x = P.B x y := by
  obtain ⟨a,b,_⟩ := P.quadratic flag
  rw [P.reverse,b,a,one_mul]

theorem valid (F : Rank.Rows R r l) : Valid (P.shape F) := by
  refine ⟨map_zero P.σ,map_one P.σ,map_add P.σ,P.invol,map_mul P.σ,?_,?_,?_,?_⟩
  · intro a b
    dsimp only [shape]
    rw [map_add,mul_add]
  · intro a b eq
    exact P.σ.injective (mul_left_cancel₀ P.nz eq)
  · intro x y
    change P.eps * P.σ ((P.shape F).left y (mv (P.gram F) x)) =
      (P.shape F).left x (mv (P.gram F) y)
    rw [P.left,P.left,← P.reverse]
  intro flag i j
  change P.quad = true at flag
  by_cases eq : i = j
  · subst j
    simp only [Coefficients.Shape.upper,shape,gram,ite_true]
    exact (P.diag flag _).symm
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun p => eq (Fin.ext p)) with lt|gt
  · simp only [Coefficients.Shape.upper,shape,gram,ite_eq_right eq,ite_eq_right (Ne.symm eq),
      ite_eq_left lt,ite_eq_right lt.not_gt,add_zero]
  simp only [Coefficients.Shape.upper,shape,gram,ite_eq_right eq,ite_eq_right (Ne.symm eq),
    ite_eq_left gt,ite_eq_right gt.not_gt,zero_add]
  exact P.symm flag _ _

theorem form (F : Rank.Rows R r l) : Coefficients.Form (P.shape F) P.B P.Q := by
  refine ⟨?_,P.zero,P.first,P.sum_right,P.reverse,fun q => (P.quadratic q).1,?_,
    P.qzero,fun q => (P.quadratic q).2.2⟩
  · intro x y u v a b
    rw [funext a,funext b]
  intro _ x y a
  rw [funext a]

theorem realizes (F : Rank.Rows R r l) :
    Realizes (P.shape F) F (fun i => P.row (mv F (unit i))) P.B P.Q := by
  refine ⟨P.form F,?_,fun _ _ => (P.row_eval _ _).symm,fun _ _ => rfl⟩
  intro i j
  change Rank.mm (fun i => P.row (mv F (unit i))) F i j = P.gram F i j
  rw [gram,← P.row_eval (mv F (unit i)) (mv F (unit j)),
    funext (Rank.mv_unit F j)]
  rfl

theorem quadratic_coordinates (q : P.quad = true) (F : Rank.Rows R r l) (x) :
    P.Q (mv F x) = (P.shape F).Q x :=
  (P.realizes F).quadratic (P.valid F) q x

end Polar

end

section
open SWP.Pairing (dot pairing eye)
open SWP.Coefficients (by_basis Realizes Valid)
variable {P : Polar R r} {F : Rank.Rows R r l} {D : Rank.Rows R l r}

/-! ## The two basis equations test exactly the isometries -/

theorem entries (σ : R → R) (M : Mat R r) (x y : Vec R r) :
    Pairing.total (fun s => Pairing.total (fun t => σ (x s) * M s t * y t)) =
      pairing σ x (mv M y) := by
  apply Pairing.total_congr
  intro i
  have e := Pairing.mul_total (σ (x i)) (fun j => M i j * y j)
  exact (Pairing.total_congr (fun j => mul_assoc _ _ _)).trans e

namespace Polar
open Candidates (Satisfies Tests Member noTest)

variable (P)

def tests : Tests R r :=
  (Candidates.pairing P.σ (P.gram (eye R r)),
    if P.quad then Candidates.quadratic (P.shape (eye R r)).upper else noTest R r)

theorem base_pair (x y) :
    pairing P.σ x (mv (P.gram (eye R r)) y) = P.B x y := by
  have u := P.left (eye R r) x y
  rw [funext (Rank.mv_eye x),funext (Rank.mv_eye y)] at u
  exact u

theorem test_pair (M : Mat R r) :
    Satisfies P.tests.1 M ↔ P.gram M = P.gram (eye R r) := by
  have each (i j) : Candidates.evaluate P.tests.1 M i j = P.gram M i j := by
    unfold gram
    rw [funext (Rank.mv_unit M i),funext (Rank.mv_unit M j)]
    exact (entries P.σ _ _ _).trans (P.base_pair _ _)
  constructor
  · intro h
    exact funext fun i => funext fun j => (each i j).symm.trans (h i j)
  intro h i j
  rw [each,h]
  rfl

theorem test_value (M : Mat R r) : Satisfies P.tests.2 M ↔
    (P.quad = true → ∀ i, P.Q (mv M (unit i)) = P.Q (unit i)) := by
  by_cases flag : P.quad = true
  · dsimp only [tests]
    rw [ite_eq_left flag,Candidates.diagonal]
    have each (i) :
        Pairing.total (fun s => Pairing.total
          (fun t => M s i * (P.shape (eye R r)).upper s t * M t i)) = P.Q (mv M (unit i)) := by
      have q := P.quadratic_coordinates flag (eye R r) (mv M (unit i))
      rw [funext (Rank.mv_eye _)] at q
      rw [q,funext (Rank.mv_unit M i)]
      exact entries id _ _ _
    have diag (i) : (P.shape (eye R r)).upper i i = P.Q (unit i) := by
      rw [Coefficients.Shape.upper,ite_eq_left rfl,shape]
      exact congrArg P.Q (funext (Rank.mv_eye _))
    simp only [each,diag,flag,forall_const]
  dsimp only [tests]
  rw [ite_eq_right flag]
  exact ⟨fun _ h => (flag h).elim,fun _ => Candidates.no_test M⟩

theorem test_iff (M : Mat R r) :
    Member P.tests M ↔ (∀ x y, P.B (mv M x) (mv M y) = P.B x y) ∧
      (P.quad = true → ∀ x, P.Q (mv M x) = P.Q x) := by
  rw [Member,P.test_pair,P.test_value]
  constructor
  · rintro ⟨pair,val⟩
    constructor
    · intro x y
      rw [← P.left M]
      change pairing P.σ x (mv (P.gram M) y) = _
      rw [pair,P.base_pair]
    intro flag x
    have eq : P.shape M = P.shape (eye R r) := by
      have v : (fun i => P.Q (mv M (unit i))) =
          fun i => P.Q (mv (eye R r) (unit i)) := by
        funext i
        rw [val flag,funext (Rank.mv_eye _)]
      rw [shape,shape,pair,v]
    rw [P.quadratic_coordinates flag M,eq,← P.quadratic_coordinates flag,
      funext (Rank.mv_eye _)]
  rintro ⟨pair,val⟩
  refine ⟨?_,fun q i => val q _⟩
  funext i j
  rw [gram,gram,pair,funext (Rank.mv_eye _),funext (Rank.mv_eye _)]

end Polar

end

section
open SWP.MatrixReader (Inverse Same)
open SWP.Candidates (Member Tests)
variable {A C : Mat R r}

/-! ## Realizing the matrix tests in the given full group -/

theorem left_inverse (h : Inverse A C) (x) : mv C (mv A x) = x := by
  rw [← funext (Rank.mv_mm _ _ _),funext (MatrixReader.same_mv h.left x),
    funext (Rank.mv_eye _)]

theorem right_inverse (h : Inverse A C) (x) : mv A (mv C x) = x :=
  left_inverse (A:=C) (C:=A) ⟨h.right,h.left⟩ x

noncomputable def equiv (h : Inverse A C) : Vec R r ≃ₗ[R] Vec R r :=
  LinearEquiv.ofLinearMap (LinearSeries.endomorphism A) (LinearSeries.endomorphism C)
    (LinearMap.ext (right_inverse h)) (LinearMap.ext (left_inverse h))

/-- This is the correspondence required of the tests in the reader.
The inverse condition is fulfilled for every scalar candidate. -/
structure Detects (G : FinGroup n) (X : Fin n → Mat R r) (J : Tests R r) : Prop where
  member : ∀ g, Member J (X g)
  full : ∀ A C, Member J A → Inverse A C → ∃ g, Same (X g) A ∧ Same (X (G.inv g)) C

theorem Polar.Full.detects {P : Polar R r} {X : Fin n → Mat R r}
    (h : P.Full X) (p : Rep G X) :
    Detects G X P.tests := by
  constructor
  · exact fun g => (P.test_iff _).mpr ⟨h.pair g,fun q => h.value q g⟩
  intro A C yes inv
  obtain ⟨g,eq⟩ := h.realize (equiv inv) ((P.test_iff _).mp yes)
  change ∀ x, mv (X g) x = mv A x at eq
  have back (x) : mv (X (G.inv g)) x = mv C x := by
    have u := funext (p.inverse g (mv C x))
    rw [eq,right_inverse inv] at u
    exact u
  refine ⟨g,?_,?_⟩
  · intro i j
    rw [← Rank.mv_unit (X g),eq,Rank.mv_unit]
  intro i j
  rw [← Rank.mv_unit (X (G.inv g)),back,Rank.mv_unit]

theorem Action.tests (h : Action G X) (p : Rep G X) : ∃ J, Detects G X J := by
  cases h with
  | linear full =>
    exact ⟨(Candidates.noTest _ _,Candidates.noTest _ _),
      fun g => ⟨Candidates.no_test _,Candidates.no_test _⟩,fun A C _ => full A C⟩
  | form _ full _ => exact ⟨_,full.detects p⟩

end

section
open SWP.Pairing (Space Prime)
open SWP.LinearSeries (inBasis inBasis_linear flatten unpack flatten_unpack unpack_flatten
  same_eq same_of_flat)
variable {P : Polar R (128+e)} {i j : Fin 64} {s : R}

/-! ## The elementary action and its two coordinate changes -/

def shear (e : Nat) (i j : Fin 64) (s : R) :=
  inBasis (Pairing.block (e:=e) i j s)

theorem shear_flat (i j : Fin 64) (s : R) (x : Space R 64 e) :
    shear e i j s (flatten x) = flatten (Pairing.block i j s x) := by
  rw [shear,inBasis,unpack_flatten]

theorem shear_linear (e : Nat) (i j : Fin 64) (s : R) :
    LinearSeries.Linear (shear e i j s) := inBasis_linear (Pairing.block_linear _ _ _)

theorem shear_inverse (ne : i ≠ j) (s : R) :
    MatrixReader.Inverse (matrix (shear e i j s)) (matrix (shear e i j (-s))) := by
  have undo (a : R) (v : Vec R (128+e)) :
      mv (matrix (shear e i j (-a))) (mv (matrix (shear e i j a)) v) = v := by
    rw [(shear_linear _ _ _ _).eval,(shear_linear _ _ _ _).eval,
      ← flatten_unpack (d:=64) (e:=e) v,shear_flat,shear_flat,
      same_eq (Pairing.block_undo ne a _)]
  apply inverse_of_actions (undo s)
  simpa only [neg_neg] using undo (-s)

theorem move_add (i j : Fin 64) (s : R) (x) :
    Pairing.move i j s x = combine (s*x j) (unit i) x := by
  funext k
  by_cases h : k = i
  · subst k
    rw [Pairing.at_row,combine,Pairing.unit_eq,mul_one,add_comm]
  rw [Pairing.away h,combine,Pairing.unit_ne h,mul_zero,zero_add]

theorem right_axis (i : Fin 64) :
    unit (R:=R) (negPos e i) = flatten (⟨zeros R 64,unit i,zeros R e⟩ : Space R 64 e) := by
  unfold negPos
  rw [LinearSeries.unit_front,LinearSeries.unit_back]
  rfl

theorem shear_eq (i j : Fin 64) (s : R) (x : Vec R (128+e)) :
    shear e i j s x = (s*x (pos e j)) • unit (pos e i) +
      ((-s*x (negPos e i)) • unit (negPos e j) + x) := by
  change _ = combine _ _ (combine _ _ _)
  rw [← flatten_unpack (d:=64) (e:=e) x]
  rw [shear_flat,at_pos,right_axis,← LinearSeries.flatten_mix,← LinearSeries.flatten_mix]
  apply congrArg flatten
  generalize unpack (d:=64) (e:=e) x = u
  have z (a : R) {c} (y : Vec R c) : combine a (zeros R c) y = y := by
    funext k
    rw [combine,zeros,mul_zero,zero_add]
  have getx (z : Vec R (128+e)) : z (pos e j) = (unpack (d:=64) (e:=e) z).x j := rfl
  have gety (z : Vec R (128+e)) : z (negPos e i) = (unpack (d:=64) (e:=e) z).y i := rfl
  rw [getx (flatten u),gety (flatten u),unpack_flatten]
  change Pairing.block i j s u = Pairing.mix (s*u.x j) _ (Pairing.mix (-s*u.y i) _ u)
  simp only [Pairing.block,Pairing.mix,Constituent.point,z,move_add]
  rfl

/-! ## Elementary transformations preserve the classical forms -/

theorem Frame.norm (D : Frame P) : P.eps * P.σ P.eps = 1 := by
  have h := P.reverse (unit (pos e 0)) (unit (negPos e 0))
  rw [D.left,D.right,Pairing.unit_eq,Pairing.unit_eq,mul_one] at h
  exact h.symm

theorem Frame.fromRight (D : Frame P) (x) (j) :
    P.B x (unit (negPos e j)) = P.σ (x (pos e j)) := by
  rw [P.reverse,D.right,map_mul,← mul_assoc,D.norm,one_mul]

theorem shear_fixed (ne : i ≠ j) (s : R) (x : Vec R (128+e)) :
    shear e i j s x (pos e j) = x (pos e j) ∧
    shear e i j s x (negPos e i) = x (negPos e i) := by
  have inj : Function.Injective (negPos e) :=
    (Fin.castAdd_injective 128 e).comp (Fin.natAdd_injective 64 64)
  simp only [shear_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pairing.unit_ne ((pos_inj e).ne ne.symm),Pairing.unit_ne (inj.ne ne),
    Pairing.unit_ne (opposite_ne j j),Pairing.unit_ne (opposite_ne i i).symm,
    mul_zero,zero_add,and_self]

theorem Frame.shear_pair (D : Frame P) (ne : i ≠ j) (prime : Pairing.Prime s)
    (x y : Vec R (128+e)) :
    P.B (shear e i j s x) (shear e i j s y) = P.B x y := by
  have fix := (Pairing.fixed_prime (σ:=P.σ)
    ⟨map_add _,map_mul _,map_one _⟩ s prime).fix
  have k := shear_fixed ne s y
  rw [shear_eq i j s x,P.first,P.first,D.left,D.right,k.1,k.2,
    shear_eq,P.second,P.second,D.fromRight,P.reverse x (unit (pos e i)),D.left,
    map_mul,map_mul,map_neg,fix]
  ring

theorem Frame.shear_value (D : Frame P) (ne : i ≠ j) (q : P.quad = true)
    (s : R) (x : Vec R (128+e)) : P.Q (shear e i j s x) = P.Q x := by
  have inj : Function.Injective (negPos e) :=
    (Fin.castAdd_injective 128 e).comp (Fin.natAdd_injective 64 64)
  obtain ⟨_,one,add⟩ := P.quadratic q
  rw [shear_eq,add,add,D.qleft q,D.qright q,D.left,D.right,one,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pairing.unit_ne (inj.ne ne)]
  ring

/-! ## The derived subgroup contains the prime-field elementary copy -/

theorem Action.shears (h : Action G X) : ElementaryIn X (fun _ => True) := by
  intro i j ne s prime
  have inv := shear_inverse (e:=e) ne s
  have realizable : ∃ g, ∀ x, mv (X g) x = shear e i j s x := by
    cases h with
    | linear full =>
      obtain ⟨g,yes,_⟩ := full _ _ inv
      exact ⟨g,fun x => (funext (MatrixReader.same_mv yes x)).trans
        ((shear_linear _ _ _ _).eval x)⟩
    | @form P D full _ =>
      have eq : ⇑(equiv inv) = shear e i j s := funext (shear_linear _ _ _ _).eval
      have good : P.Preserves (equiv inv) := by
        unfold Polar.Preserves
        rw [eq]
        exact ⟨D.shear_pair ne prime,fun q => D.shear_value ne q s⟩
      obtain ⟨g,gx⟩ := full.realize (equiv inv) good
      exact ⟨g,fun x => (gx x).trans (congrFun eq _)⟩
  obtain ⟨g,hg⟩ := realizable
  exact ⟨g,trivial,fun u => (hg _).trans (shear_flat _ _ _ u)⟩

def ambient (p : Rep G X) : Ambient G R 64 e where
  act g x := unpack (mv (X g) (flatten x))
  one x := by
    apply same_of_flat
    rw [flatten_unpack,funext (p.act_one _)]
  mul f g x := by
    apply same_of_flat
    rw [flatten_unpack,flatten_unpack,flatten_unpack,funext (p.product _ _ _)]
  faithful f g h := by
    apply p.faith
    intro i j
    have eq := congrArg flatten (same_eq (h (unpack (unit j))))
    rw [flatten_unpack,flatten_unpack,flatten_unpack] at eq
    rw [← Rank.mv_unit (X f),eq,Rank.mv_unit]

theorem Action.elementary {N : Fin n → Prop} (h : Action G X) (rep : Rep G X)
    (chain : Pairing.SolubleOver G N (fun _ => True)) : ElementaryIn X N := by
  have avail : Pairing.Available (ambient rep) Pairing.Prime := by
    intro i j ne s prime
    obtain ⟨g,_,hg⟩ := h.shears i j ne s prime
    refine ⟨g,fun u => same_of_flat ?_⟩
    rw [ambient,flatten_unpack,hg]
  have perfect := Pairing.perfect (by decide : 3 ≤ 64) (Pairing.prime R).one avail
  intro i j ne s prime
  obtain ⟨g,hg⟩ := avail i j ne s prime
  have mem := Pairing.generated _ _ i j s g ne prime hg
  refine ⟨g,perfect.below chain (fun _ _ => trivial) _ mem,?_⟩
  intro u
  have eq := congrArg flatten (same_eq (hg u))
  rw [ambient,flatten_unpack] at eq
  exact eq

end

end SWP.ClassicalGeometry
