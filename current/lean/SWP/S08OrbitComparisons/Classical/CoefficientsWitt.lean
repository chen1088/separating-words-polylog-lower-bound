import SWP.S03GroupWords.Classical.Rank

/-! # Coordinate operations for lists with dependencies -/

namespace SWP.Coefficients
open SWP.Pairing (Vec Mat dot unit combine dot_congr dot_unit unit_dot total_add
  total_zero total_congr pairing pairing_congr)
open SWP.Rank (Rows zeros mv tr mv_congr mv_linear mv_zeros)
variable {R : Type} [Field R] {a b e k l m r s t : Nat}

section

def sum (x y : Vec R a) : Vec R a := fun i => x i + y i

def EqV (x y : Vec R a) := ∀ i, x i = y i

variable {x y z : Vec R a}

omit [Field R] in
theorem EqV.refl (x : Vec R a) : EqV x x := fun _ => rfl
omit [Field R] in
theorem EqV.symm (h : EqV x y) : EqV y x := fun i => (h i).symm
omit [Field R] in
theorem EqV.trans (h : EqV x y) (p : EqV y z) : EqV x z := fun i => (h i).trans (p i)
theorem EqV.map (h : EqV x y) (M : Rows R b a) : EqV (mv M x) (mv M y) := mv_congr M h
theorem EqV.plus {w : Vec R a} (h : EqV x y) (p : EqV z w) :
    EqV (sum x z) (sum y w) := by
  intro i
  rw [sum,sum,h i,p i]

theorem sum_zero (x : Vec R a) : EqV (sum x (zeros R a)) x := fun _ => add_zero _
theorem zero_sum (x : Vec R a) : EqV (sum (zeros R a) x) x := fun _ => zero_add _

theorem dot_sum (x y z : Vec R a) : dot (sum x y) z = dot x z + dot y z :=
  (total_congr (f:=fun i => (x i + y i)*z i) (g:=fun i => x i*z i + y i*z i)
    (fun _ => add_mul _ _ _)).trans (total_add _ _)

theorem mv_sum (M : Rows R a b) (x y : Vec R b) :
    EqV (mv M (sum x y)) (sum (mv M x) (mv M y)) := by
  intro i
  change dot (M i) (sum x y) = dot (M i) x + dot (M i) y
  rw [Pairing.dot_comm,dot_sum,Pairing.dot_comm x,Pairing.dot_comm y]

theorem dot_zero (x : Vec R a) : dot x (zeros R a) = 0 :=
  (total_congr (f:=fun i => x i*0) (g:=fun _ => 0) (fun _ => mul_zero _)).trans total_zero

theorem zero_dot (x : Vec R a) : dot (zeros R a) x = 0 :=
  (Pairing.dot_comm _ _).trans (dot_zero x)

theorem sum_linear (p : R) (x y z w : Vec R a) :
    EqV (combine p (sum x z) (sum y w)) (sum (combine p x y) (combine p z w)) := by
  intro i
  change p*(x i+z i)+(y i+w i) = (p*x i+y i)+(p*z i+w i)
  rw [mul_add,add_add_add_comm]

end

section

/-! ## Pairing and quadratic data on the formal column space -/

set_option genInjectivity false in
/-- G and the diagonal are the only block-dependent data. For alternating
forms σ is the identity and τ is negation. In the Hermitian case they
are both conjugation. For a polar form both are the identity. -/
structure Shape (R : Type) (l : Nat) where
  G : Mat R l
  diagonal : Vec R l
  quad : Bool
  σ : R → R
  τ : R → R

def Shape.upper (D : Shape R l) : Mat R l := fun i j =>
  if i = j then D.diagonal i else if i.val < j.val then D.G i j else 0

def Shape.Q (D : Shape R l) (v : Vec R l) := dot v (mv D.upper v)
def Shape.left (D : Shape R l) (x y : Vec R l) := pairing D.σ x y
def Shape.right (D : Shape R l) (y x : Vec R l) := D.τ (D.left x y)

structure Valid (D : Shape R l) : Prop where
  zero : D.σ 0 = 0
  one : D.σ 1 = 1
  add : ∀ x y, D.σ (x+y) = D.σ x + D.σ y
  involutive : ∀ x, D.σ (D.σ x) = x
  product : ∀ x y, D.σ (x*y) = D.σ x * D.σ y
  radd : ∀ x y, D.τ (x+y) = D.τ x + D.τ y
  inj : ∀ {x y}, D.τ x = D.τ y → x = y
  adjoint : ∀ x y, D.right (mv D.G x) y = D.left x (mv D.G y)
  polar : D.quad = true → ∀ i j, D.upper i j + D.upper j i = D.G i j

variable {D : Shape R l} {x y w z : Vec R l}

theorem Shape.left_congr (D : Shape R l) (h : EqV x y) (p : EqV w z) :
    D.left x w = D.left y z := pairing_congr _ h p

theorem Shape.right_congr (D : Shape R l) (h : EqV x y) (p : EqV w z) :
    D.right x w = D.right y z := congrArg D.τ (D.left_congr p h)

theorem Shape.left_zero (D : Shape R l) (x : Vec R l) : D.left x (zeros R l) = 0 :=
  dot_zero (fun i => D.σ (x i))

theorem Valid.zero_left (h : Valid D) (x : Vec R l) : D.left (zeros R l) x = 0 :=
  (dot_congr (x:=fun _ => D.σ 0) (a:=zeros R l) (fun _ => h.zero) (EqV.refl x)).trans
    (zero_dot x)

theorem Valid.tau_zero (h : Valid D) : D.τ 0 = 0 := by
  have e := h.radd 0 0
  rw [add_zero] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem Valid.test_unit (h : Valid D) (i) (x : Vec R l) : D.left (unit i) x = x i := by
  have e (j) : D.σ (unit i j) = unit i j := by
    by_cases p : j = i
    · subst j
      rw [Pairing.unit_eq,h.one]
    rw [Pairing.unit_ne p,h.zero]
  exact (dot_congr e (EqV.refl x)).trans (unit_dot _ _)

theorem Valid.right_sep (h : Valid D) (p : ∀ u, D.right x u = D.right y u) : EqV x y :=
  fun i => (h.test_unit i x).symm.trans ((h.inj (p (unit i))).trans (h.test_unit i y))

end

section
variable {D : Shape R l} {x y w z : Vec R l}

/-! ## Recover the quadratic form from polar entries and the diagonal -/

theorem dot_transpose (M : Rows R a b) (x : Vec R a) (y : Vec R b) :
    dot x (mv M y) = dot y (mv (tr M) x) := by
  have e := Rank.dot_sum x (tr M) y
  apply e.trans
  rw [Pairing.dot_comm y]
  apply total_congr
  intro i
  exact congrArg (· * y i) (Pairing.dot_comm _ _)

theorem dot_add (x y z : Vec R a) : dot x (sum y z) = dot x y + dot x z := by
  rw [Pairing.dot_comm,dot_sum,Pairing.dot_comm y,Pairing.dot_comm z]

theorem Valid.polar_sum (h : Valid D) (q : D.quad = true) (x y) :
    dot x (mv D.upper y) + dot y (mv D.upper x) = dot y (mv D.G x) := by
  rw [dot_transpose,add_comm,← dot_add]
  apply dot_congr (EqV.refl y)
  intro i
  change dot (D.upper i) x + dot (tr D.upper i) x = dot (D.G i) x
  rw [← dot_sum]
  exact dot_congr (h.polar q i) (EqV.refl x)

theorem Shape.Q_congr (D : Shape R l) (p : EqV x y) : D.Q x = D.Q y :=
  dot_congr p (p.map _)

theorem Shape.Q_zero (D : Shape R l) : D.Q (zeros R l) = 0 := zero_dot _

theorem Valid.Q_add (h : Valid D) (q : D.quad = true) (x y) :
    D.Q (sum x y) = D.Q x + (D.Q y + dot y (mv D.G x)) := by
  unfold Shape.Q
  rw [dot_congr (EqV.refl _) (mv_sum D.upper x y),dot_sum,dot_add,dot_add,
    add_assoc,add_comm (dot y (mv D.upper x)) (dot y (mv D.upper y)),
    ← add_assoc (dot x (mv D.upper y)),add_comm (dot x (mv D.upper y)) (dot y (mv D.upper y)),
    add_assoc (dot y (mv D.upper y)),h.polar_sum q]

theorem Valid.left_add (h : Valid D) (x y z) :
    D.left (sum x y) z = D.left x z + D.left y z := by
  have p : EqV (fun i => D.σ (sum x y i)) (sum (fun i => D.σ (x i)) (fun i => D.σ (y i))) :=
    fun _ => h.add _ _
  exact (dot_congr p (EqV.refl z)).trans (dot_sum _ _ _)

theorem Shape.add_left (D : Shape R l) (x y z) :
    D.left x (sum y z) = D.left x y + D.left x z := dot_add _ _ _

theorem Valid.add_right (h : Valid D) (x y z) :
    D.right x (sum y z) = D.right x y + D.right x z := by
  unfold Shape.right
  rw [h.left_add,h.radd]

end

section

/-! ## The dual summand makes the formal pairing nondegenerate -/

abbrev Formal (R : Type) (l : Nat) := Vec R l × Vec R l

def EqF (x y : Formal R l) := EqV x.1 y.1 ∧ EqV x.2 y.2

def column (x : Vec R l) : Formal R l := (x,zeros _ _)
def dual (t : Vec R l) : Formal R l := (zeros _ _,t)
def extend (x : Formal R l) (a : Vec R l) : Formal R l := (sum x.1 a,x.2)

def Shape.read (D : Shape R l) (x : Formal R l) := sum (mv D.G x.1) x.2
def Shape.perp (D : Shape R l) (a : Vec R l) : Formal R l := (a,Rank.neg (mv D.G a))
def Shape.B (D : Shape R l) (x y : Formal R l) :=
  D.left x.1 (D.read y) + D.right x.2 y.1
def Shape.value (D : Shape R l) (x : Formal R l) :=
  D.Q x.1 + dot x.1 x.2

variable {D : Shape R l} {x y w z : Formal R l}

omit [Field R] in
theorem EqF.refl (x : Formal R l) : EqF x x := ⟨EqV.refl _,EqV.refl _⟩
omit [Field R] in
theorem EqF.symm (e : EqF x y) : EqF y x := ⟨e.1.symm,e.2.symm⟩
omit [Field R] in
theorem EqF.trans (h : EqF x y) (p : EqF y z) : EqF x z :=
  ⟨h.1.trans p.1,h.2.trans p.2⟩

theorem Shape.read_congr (D : Shape R l) (h : EqF x y) : EqV (D.read x) (D.read y) :=
  (h.1.map _).plus h.2

theorem Shape.B_congr (D : Shape R l) (h : EqF x y) (e : EqF w z) :
    D.B x w = D.B y z := by
  rw [Shape.B,Shape.B,D.left_congr h.1 (D.read_congr e),D.right_congr h.2 e.1]

theorem Shape.value_congr (D : Shape R l) (h : EqF x y) : D.value x = D.value y := by
  rw [Shape.value,Shape.value,D.Q_congr h.1,dot_congr h.1 h.2]

theorem Shape.read_dual (D : Shape R l) (t) : EqV (D.read (dual t)) t :=
  fun i => (congrArg (· + t i) (mv_zeros D.G i)).trans (zero_add _)

theorem Shape.read_perp (D : Shape R l) (a) : EqV (D.read (D.perp a)) (zeros R l) :=
  fun _ => add_neg_cancel _

theorem Shape.B_perp (D : Shape R l) (x a) : D.B x (D.perp a) = D.right x.2 a := by
  rw [Shape.B,D.left_congr (EqV.refl _) (D.read_perp a),D.left_zero,zero_add]
  rfl

theorem Valid.B_dual (h : Valid D) (x v) :
    D.B x (dual v) = D.left x.1 v := by
  change D.left x.1 (D.read (dual v)) + D.τ (D.left (zeros R l) x.2) = _
  rw [D.left_congr (EqV.refl _) (D.read_dual v),h.zero_left,h.tau_zero,add_zero]

def Regular (D : Shape R l) := ∀ x, (∀ y, D.B x y = 0) → EqF x (column (zeros R l))

theorem Valid.regular (h : Valid D) : Regular D := by
  intro x p
  have z : EqV x.2 (zeros R l) := by
    apply h.right_sep
    intro b
    rw [← D.B_perp,p,Shape.right,D.left_zero,h.tau_zero]
  have a : EqV x.1 (zeros R l) := by
    intro i
    have e : D.σ (x.1 i) = 0 := (dot_unit (fun j => D.σ (x.1 j)) i).symm.trans
      ((h.B_dual x _).symm.trans (p _))
    change x.1 i = 0
    exact (h.involutive _).symm.trans ((congrArg D.σ e).trans h.zero)
  exact ⟨a,z⟩

end

section
variable {D : Shape R l} {x y w z : Formal R l}

/-! ## Pairing and quadratic increments depend only on readings -/

def Shape.delta (D : Shape R l) (s t u v : Vec R l) :=
  D.left u (sum t (mv D.G v)) + D.right s v

def Shape.change (D : Shape R l) (s u : Vec R l) := D.Q u + dot u s

theorem Shape.read_extend (D : Shape R l) (x a) :
    EqV (D.read (extend x a)) (sum (D.read x) (mv D.G a)) := by
  intro i
  change mv D.G (sum x.1 a) i + x.2 i = (mv D.G x.1 i + x.2 i) + mv D.G a i
  rw [mv_sum,sum,add_right_comm]

theorem Valid.right_add (h : Valid D) (s t v) :
    D.right (sum s t) v = D.right s v + D.right t v := by
  unfold Shape.right
  rw [D.add_left,h.radd]

theorem Valid.B_extend (h : Valid D) (x y u v) :
    D.B (extend x u) (extend y v) =
      D.B x y + D.delta (D.read x) (D.read y) u v := by
  change D.left (sum x.1 u) (D.read (extend y v)) + D.right x.2 (sum y.1 v) =
    (D.left x.1 (D.read y) + D.right x.2 y.1) +
    (D.left u (sum (D.read y) (mv D.G v)) + D.right (sum (mv D.G x.1) x.2) v)
  rw [D.left_congr (EqV.refl _) (D.read_extend y v),h.left_add,
    D.add_left x.1,h.add_right,h.right_add,h.adjoint]
  rw [add_right_comm _ (D.left x.1 (mv D.G v)),add_assoc (D.left x.1 (D.read y)),add_add_add_comm,
    add_assoc (D.left u _)]

theorem Valid.Q_extend (h : Valid D) (q : D.quad = true) (x u) :
    D.value (extend x u) = D.value x + D.change (D.read x) u := by
  change D.Q (sum x.1 u) + dot (sum x.1 u) x.2 =
    (D.Q x.1 + dot x.1 x.2) + (D.Q u + dot u (sum (mv D.G x.1) x.2))
  rw [h.Q_add q,dot_sum,dot_add,add_add_add_comm,add_assoc (D.Q u)]

theorem Shape.delta_congr (D : Shape R l) {s t w z : Vec R l} (p : EqV s w) (q : EqV t z) (u v) :
    D.delta s t u v = D.delta w z u v := by
  rw [Shape.delta,Shape.delta,D.left_congr (EqV.refl _) (q.plus (EqV.refl _)),
    D.right_congr p (EqV.refl _)]

theorem Shape.change_congr (D : Shape R l) {s t : Vec R l} (p : EqV s t) (u) :
    D.change s u = D.change t u := congrArg (_ + ·) (dot_congr (EqV.refl u) p)

end

section

/-! ## Parametrizing the two blocks together with their common perpendicular -/

def mulAdd (p : R) (x y : Formal R l) : Formal R l :=
  (combine p x.1 y.1,combine p x.2 y.2)

structure Embedding (F : Vec R b → Vec R l → Formal R l) : Prop where
  congr : ∀ {x y s t}, EqV x y → EqV s t → EqF (F x s) (F y t)
  add : ∀ p x y s t, EqF (F (combine p x y) (combine p s t)) (mulAdd p (F x s) (F y t))
  inj : ∀ {x y s t}, EqF (F x s) (F y t) → EqV x y ∧ EqV s t

def Shape.frame (D : Shape R l) (U : Rows R l b) (x : Vec R b) (s : Vec R l) :=
  extend (D.perp s) (mv U x)

def Separated (D : Shape R l) (U : Rows R l b) :=
  ∀ {x y}, EqV (mv D.G (mv U x)) (mv D.G (mv U y)) → EqV x y

structure Blocks (D : Shape R l) (U V : Rows R l b) : Prop where
  src : Separated D U
  dst : Separated D V
  pairs : ∀ x y,
    D.left (mv U x) (mv D.G (mv U y)) = D.left (mv V x) (mv D.G (mv V y))
  values : D.quad = true → ∀ x, D.Q (mv U x) = D.Q (mv V x)

variable {D : Shape R l} {U V : Rows R l b}

theorem Shape.frame_read (D : Shape R l) (U : Rows R l b) (x s) :
    EqV (D.read (D.frame U x s)) (mv D.G (mv U x)) :=
  (D.read_extend _ _).trans (((D.read_perp s).plus (EqV.refl _)).trans (zero_sum _))

theorem Shape.frame_zero (D : Shape R l) (U : Rows R l b) (s) :
    EqF (D.frame U (zeros R b) s) (D.perp s) :=
  ⟨((EqV.refl s).plus (show EqV (mv U (zeros R b)) (zeros R l) from mv_zeros U)).trans
    (sum_zero _),EqV.refl _⟩

theorem Shape.frame_column (D : Shape R l) (U : Rows R l b) (x) :
    EqF (D.frame U x (zeros R l)) (column (mv U x)) := by
  refine ⟨zero_sum _,?_⟩
  intro i
  change -(mv D.G (fun _ => 0) i) = 0
  rw [mv_zeros]
  exact (zero_add _).symm.trans (add_neg_cancel _)

theorem Shape.embedding (D : Shape R l) (h : Separated D U) : Embedding (D.frame U) := by
  constructor
  · intro x y s t p q
    exact ⟨q.plus (p.map U),fun i => congrArg Neg.neg ((q.map D.G) i)⟩
  · intro p x y s t
    constructor
    · apply EqV.trans _ (sum_linear p s t (mv U x) (mv U y)).symm
      exact (EqV.refl _).plus (mv_linear _ _ _ _)
    intro i
    change -(mv D.G (combine p s t) i) = p * -(mv D.G s i) + -(mv D.G t i)
    rw [mv_linear,mul_neg]
    apply add_left_cancel (a:=p*mv D.G s i + mv D.G t i)
    rw [add_neg_cancel,add_add_add_comm,add_neg_cancel,add_neg_cancel,zero_add]
  intro x y s t e
  have f := h ((D.frame_read U x s).symm.trans ((D.read_congr e).trans (D.frame_read U y t)))
  refine ⟨f,?_⟩
  intro i
  have eq : s i + mv U x i = t i + mv U y i := e.1 i
  rw [f.map U i,add_comm,add_comm (t i)] at eq
  exact add_left_cancel eq

end

section

/-! ## Preparing the subspace isometry for Witt extension -/

set_option genInjectivity false in
/-- Four matrix blocks of a linear transformation of W ⊕ Wᵛ. -/
structure Operator (R : Type) (l : Nat) where
  top : Mat R l
  cross : Mat R l
  lower : Mat R l
  bottom : Mat R l

def Operator.act (H : Operator R l) (x : Formal R l) : Formal R l :=
  (sum (mv H.top x.1) (mv H.cross x.2),sum (mv H.lower x.1) (mv H.bottom x.2))

theorem Operator.congr (H : Operator R l) {x y : Formal R l} (h : EqF x y) :
    EqF (H.act x) (H.act y) :=
  ⟨(h.1.map _).plus (h.2.map _),(h.1.map _).plus (h.2.map _)⟩

structure Isometry (D : Shape R l) (H : Operator R l) : Prop where
  pair : ∀ x y, D.B (H.act x) (H.act y) = D.B x y
  value : D.quad = true → ∀ x, D.value (H.act x) = D.value x

structure Between (D : Shape R l) (U V : Vec R b → Vec R l → Formal R l) : Prop where
  pair : ∀ x y s t, D.B (U x s) (U y t) = D.B (V x s) (V y t)
  value : D.quad = true → ∀ x s, D.value (U x s) = D.value (V x s)

/-- External Witt extension in a nonsingular finite-dimensional space,
for subspaces parametrized injectively over a common domain. -/
def Witt (D : Shape R l) (b : Nat) :=
  Regular D → ∀ F H : Vec R b → Vec R l → Formal R l,
    Embedding F → Embedding H → Between D F H →
    ∃ A B : Operator R l, Isometry D A ∧
      (∀ x, EqF (A.act (B.act x)) x) ∧ (∀ x, EqF (B.act (A.act x)) x) ∧
      ∀ x s, EqF (A.act (F x s)) (H x s)

variable {D : Shape R l} {U V : Rows R l b}

theorem Valid.frame_pair (h : Valid D) (U : Rows R l b) (x y s t) :
    D.B (D.frame U x s) (D.frame U y t) =
      D.B (D.perp s) (D.perp t) + D.left (mv U x) (mv D.G (mv U y)) := by
  rw [Shape.frame,Shape.frame,h.B_extend,
    D.delta_congr (D.read_perp _) (D.read_perp _),Shape.delta,
    D.left_congr (EqV.refl _) (zero_sum _),Shape.right,D.left_zero,h.tau_zero,add_zero]

theorem Valid.frame_value (h : Valid D) (q : D.quad = true) (U : Rows R l b) (x s) :
    D.value (D.frame U x s) = D.value (D.perp s) + D.Q (mv U x) := by
  rw [Shape.frame,h.Q_extend q,D.change_congr (D.read_perp _),Shape.change,dot_zero,add_zero]

theorem Blocks.between (p : Blocks D U V) (h : Valid D) : Between D (D.frame U) (D.frame V) := by
  constructor
  · intro x y s t
    rw [h.frame_pair,h.frame_pair,p.pairs]
  intro q x s
  rw [h.frame_value q,h.frame_value q,p.values q]

end

section

/-! ## Factoring an extended isometry and its inverse through the readings -/

def Fixes (D : Shape R l) (A : Operator R l) :=
  ∀ a, EqF (A.act (D.perp a)) (D.perp a)

def Shape.move (D : Shape R l) (M : Mat R l) (x : Formal R l) :=
  extend x (mv M (D.read x))

variable {D : Shape R l} {U V : Rows R l b}
variable {A B : Operator R l} {M N : Mat R l}

theorem Isometry.inverse (h : Isometry D A) (inv : ∀ x, EqF (A.act (B.act x)) x) :
    Isometry D B := by
  constructor
  · intro x y
    exact (h.pair _ _).symm.trans (D.B_congr (inv x) (inv y))
  intro q x
  exact (h.value q _).symm.trans (D.value_congr (inv x))

theorem Fixes.inverse (p : Fixes D A) (inv : ∀ x, EqF (B.act (A.act x)) x) :
    Fixes D B := fun x => (B.congr (p x).symm).trans (inv _)

theorem Fixes.dual (p : Fixes D A) (h : Valid D) (iso : Isometry D A) (x) :
    EqV (A.act x).2 x.2 := by
  apply h.right_sep
  intro a
  rw [← D.B_perp,← D.B_perp x]
  exact (D.B_congr (EqF.refl _) (p a).symm).trans (iso.pair _ _)

theorem Fixes.first (p : Fixes D A) (x) :
    EqV (A.act x).1 (sum x.1 (mv A.cross (D.read x))) := by
  intro i
  have e : mv A.top x.1 i + mv A.cross (Rank.neg (mv D.G x.1)) i = x.1 i :=
    (p x.1).1 i
  rw [Rank.mv_neg] at e
  change mv A.top x.1 i + mv A.cross x.2 i =
    x.1 i + mv A.cross (sum (mv D.G x.1) x.2) i
  rw [mv_sum,sum,← add_assoc]
  have k := congrArg (· + mv A.cross (mv D.G x.1) i) e
  rw [add_assoc,neg_add_cancel,add_zero] at k
  rw [← k]

theorem Fixes.factor (p : Fixes D A) (h : Valid D) (iso : Isometry D A) (x) :
    EqF (A.act x) (D.move A.cross x) := ⟨p.first x,p.dual h iso x⟩

end

section

/-! ## Formal solutions of the two-sided coefficient problem -/

structure Solution (D : Shape R l) (U V : Rows R l b) (M N : Mat R l) : Prop where
  pair : ∀ x y, D.B (D.move M x) (D.move M y) = D.B x y
  value : D.quad = true → ∀ x, D.value (D.move M x) = D.value x
  right : ∀ x, EqF (D.move M (D.move N x)) x
  left : ∀ x, EqF (D.move N (D.move M x)) x
  takes : ∀ x, EqF (D.move M (column (mv U x))) (column (mv V x))

variable {D : Shape R l} {U V : Rows R l b}
variable {A B : Operator R l} {M N : Mat R l}

theorem Fixes.compose (f : Fixes D A) (g : Fixes D B) (h : Valid D)
    (i : Isometry D A) (j : Isometry D B) (inv : ∀ x, EqF (A.act (B.act x)) x) (x) :
    EqF (D.move A.cross (D.move B.cross x)) x :=
  (f.factor h i _).symm.trans ((A.congr (g.factor h j _).symm).trans (inv _))

theorem formal_solution (h : Valid D) (blocks : Blocks D U V) (witt : Witt D b) :
    ∃ M N, Solution D U V M N := by
  obtain ⟨A,B,i,r,t,e⟩ := witt h.regular _ _ (D.embedding blocks.src)
    (D.embedding blocks.dst) (blocks.between h)
  have f : Fixes D A := fun s => (A.congr (D.frame_zero U s).symm).trans
    ((e _ _).trans (D.frame_zero V s))
  have g := f.inverse t
  have j := i.inverse r
  have m := f.factor h i
  exact ⟨A.cross,B.cross,fun x y => (D.B_congr (m x).symm (m y).symm).trans (i.pair x y),
    fun q x => (D.value_congr (m x).symm).trans (i.value q x),
    f.compose g h i j r,g.compose f h j i t,fun x => (m _).symm.trans
      ((A.congr (D.frame_column U x).symm).trans ((e _ _).trans (D.frame_column V x)))⟩

end

end SWP.Coefficients
