import SWP.S08OrbitComparisons.Classical.Candidates
import SWP.S08OrbitComparisons.Classical.LinearBlock

/-! # Moving a column and its dual row in one faithful matrix group -/

namespace SWP.BlockReader
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat dot unit dot_congr dot_unit eye)
open SWP.Rank (Rows zeros mv mm tr mv_mm mv_unit)
open SWP.Coefficients (EqV dot_add act Gram matrix)
open SWP.MatrixReader (Same same_mv)
variable {R : Type} [Field R] {a b c d e f h k l m n q r s t u v w : Nat} {G : FinGroup n}
  {X : Fin n → Mat R r} {g p z : Fin n} {M N : Mat R l} {x y : Vec R r}

structure Rep (G : FinGroup n) (X : Fin n → Mat R r) : Prop where
  one : Same (X G.one) (eye R r)
  mul : ∀ g p, Same (X (G.mul g p)) (mm (X g) (X p))
  faith : ∀ {g p}, Same (X g) (X p) → g = p

def row (G : FinGroup n) (X : Fin n → Mat R r) (p : Fin n) (x : Vec R r) :=
  mv (tr (X (G.inv p))) x

theorem read_row (G : FinGroup n) (X : Fin n → Mat R r) (p x y) :
    dot (row G X p x) y = dot x (mv (X (G.inv p)) y) :=
  (Pairing.dot_comm _ _).trans (Coefficients.dot_transpose _ _ _).symm

theorem row_test (h : ∀ v, dot x v = dot y v) : EqV x y := by
  intro i
  rw [← dot_unit x i,h,dot_unit]

theorem Rep.act_one (p : Rep G X) (x) : EqV (mv (X G.one) x) x :=
  fun i => (same_mv p.one x i).trans (Rank.mv_eye x i)

theorem Rep.row_one (p : Rep G X) (x) : EqV (row G X G.one x) x := by
  apply row_test
  intro y
  rw [read_row,inv_one]
  exact dot_congr (EqV.refl _) (p.act_one _)

theorem Rep.product (p : Rep G X) (h g x) :
    EqV (mv (X (G.mul h g)) x) (mv (X h) (mv (X g) x)) :=
  fun i => (same_mv (p.mul h g) x i).trans (mv_mm _ _ _ i)

theorem Rep.inverse (p : Rep G X) (g x) :
    EqV (mv (X (G.inv g)) (mv (X g) x)) x := by
  apply EqV.trans (p.product _ _ _).symm
  rw [G.inv_mul]
  exact p.act_one x

theorem Rep.dual (p : Rep G X) (h g x) :
    EqV (row G X (G.mul h g) x) (row G X h (row G X g x)) := by
  apply row_test
  intro y
  rw [read_row,read_row,read_row,inv_mul_rev]
  exact dot_congr (EqV.refl _) (p.product _ _ _)

theorem Rep.invariant (p : Rep G X) (g x y) :
    dot (row G X g x) (mv (X g) y) = dot x y := by
  rw [read_row]
  exact dot_congr (EqV.refl _) (p.inverse _ _)

/-! ## Pairing queries and data for one block -/

set_option genInjectivity false in
inductive Port
  | base
  | current
  | target

def place (G : FinGroup n) (p g : Fin n) : Port → Fin n
  | .base => G.one
  | .current => p
  | .target => g

/-- Pair a transported row against a transported column. The vectors
are fixed parameters of the query. Only p and g vary with the input. -/
def query (G : FinGroup n) (X : Fin n → Mat R r) (p g : Fin n)
    (u v : Port) (x y : Vec R r) :=
  dot (row G X (place G p g u) x) (mv (X (place G p g v)) y)

set_option genInjectivity false in
structure Block (R : Type) (r : Nat) where
  size : Nat
  small : size ≤ 4
  source : Fin size → Bool
  col : Fin size → Vec R r
  dual : Fin size → Vec R r

def Block.port (B : Block R r) (i) := if B.source i then Port.current else Port.target

def Block.F (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) (p g : Fin n) : Rows R r B.size :=
  tr (fun i => mv (X (place G p g (B.port i))) (B.col i))

def Block.K (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) (p g : Fin n) : Rows R B.size r :=
  fun i => row G X (place G p g (B.port i)) (B.dual i)

def Block.gram (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) (p g) :=
  mm (B.K G X p g) (B.F G X p g)

def Orthogonal (B C : Block R r) :=
  (∀ i j, dot (B.dual i) (C.col j) = 0) ∧ (∀ i j, dot (C.dual j) (B.col i) = 0)

structure Matched (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) (p g : Fin n) : Prop where
  column : ∀ i, EqV (mv (X p) (B.col i)) (mv (X g) (B.col i))
  dual : ∀ i, EqV (row G X p (B.dual i)) (row G X g (B.dual i))

structure Response (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (p g z : Fin n) (M N : Mat R B.size) : Prop where
  forward : Same (X z) (matrix (B.F G X p g) (B.K G X p g) M)
  backward : Same (X (G.inv z)) (matrix (B.F G X p g) (B.K G X p g) N)
  aligns : Matched B G X (G.mul z p) g

def Local (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) :=
  ∀ p g, ∃ M N, ∀ p' g', Same (B.gram G X p g) (B.gram G X p' g') →
    ∃ z, Response B G X p' g' z M N

section
variable {B C : Block R r} {U V : Mat R B.size}

/-! ## A local correction preserves all previously matched targets and has rank change at most four -/

theorem moves {F : Rows R r l} {K : Rows R l r} {A : Mat R r}
    (p : Same A (matrix F K M)) (x) : EqV (mv A x) (act F K M x) :=
  fun i => (same_mv p x i).trans (Coefficients.matrix_act _ _ _ _ i)

theorem Response.bound [DecidableEq R] (h : Response B G X p g z U V) :
    Restriction.Bound (X z) 4 := by
  obtain ⟨k,_,⟨q⟩⟩ := Rank.rank_exists (X z)
  refine ⟨k,Nat.le_trans (Restriction.bound_via q (B.K G X p g) ?_) B.small,⟨q⟩⟩
  intro x e
  exact (moves h.forward x).trans (Coefficients.fixes e _ _)

theorem Matched.orthogonal (h : Matched C G X p g) (rep : Rep G X) (orth : Orthogonal B C)
    (j : Fin C.size) :
    EqV (mv (B.K G X p g) (mv (X p) (C.col j))) (zeros R B.size) ∧
    ∀ i, dot (row G X p (C.dual j)) (tr (B.F G X p g) i) = 0 := by
  constructor
  · intro i
    change dot (row G X (place G p g (B.port i)) (B.dual i)) (mv (X p) (C.col j)) = 0
    unfold Block.port
    cases B.source i with
    | true => exact (rep.invariant p _ _).trans (orth.1 i j)
    | false =>
      exact (dot_congr (EqV.refl _) (h.column j)).trans ((rep.invariant g _ _).trans (orth.1 i j))
  intro i
  change dot (row G X p (C.dual j)) (mv (X (place G p g (B.port i))) (B.col i)) = 0
  unfold Block.port
  cases B.source i with
  | true => exact (rep.invariant p _ _).trans (orth.2 i j)
  | false => exact (dot_congr (h.dual j) (EqV.refl _)).trans ((rep.invariant g _ _).trans (orth.2 i j))

theorem fixed_dual {F : Rows R r l} {u : Vec R r} (prev : ∀ j, dot u (tr F j) = 0)
    (K : Rows R l r) (M : Mat R l) (x) : dot u (act F K M x) = dot u x := by
  have e : EqV (mv (tr F) u) (zeros R l) := fun i =>
    (Pairing.dot_comm _ _).trans (prev i)
  rw [Coefficients.act,dot_add,Coefficients.dot_transpose F,
    dot_congr (EqV.refl _) e,Coefficients.dot_zero,add_zero]

theorem Response.preserves (f : Response B G X p g z U V) (rep : Rep G X)
    (orth : Orthogonal B C) (h : Matched C G X p g) : Matched C G X (G.mul z p) g := by
  constructor
  · intro j
    obtain ⟨k,_⟩ := h.orthogonal rep orth j
    exact (rep.product _ _ _).trans ((moves f.forward _).trans
      ((Coefficients.fixes k _ _).trans (h.column j)))
  intro j
  obtain ⟨_,e⟩ := h.orthogonal rep orth j
  apply EqV.trans (rep.dual _ _ _)
  apply EqV.trans _ (h.dual j)
  apply row_test
  intro y
  rw [read_row]
  exact (dot_congr (EqV.refl _) (moves f.backward y)).trans (fixed_dual e _ _ y)

end

section
open SWP.LinearBlock (two Normalized)

/-! ## Obtaining a local rule directly from the linear block table -/

def linear (v w : Vec R r) : Block R r :=
  ⟨2,by decide,two true false,fun _ => v,fun _ => w⟩

/-- Membership condition for the full linear group, independent
of the probes, the blocks and the reader. -/
def Full (G : FinGroup n) (X : Fin n → Mat R r) :=
  ∀ A B, MatrixReader.Inverse A B → ∃ z, Same (X z) A ∧ Same (X (G.inv z)) B

theorem linear_normalized (rep : Rep G X) (e : dot y x = 1) (p g) :
    Normalized ((linear x y).gram G X p g) :=
  ⟨(rep.invariant p y x).trans e,(rep.invariant g y x).trans e⟩

theorem linear_match (rep : Rep G X) {z : Fin n} {M N : Mat R 2}
    (a : Same (X z) (matrix ((linear x y).F G X p g) ((linear x y).K G X p g) M))
    (b : Same (X (G.inv z)) (matrix ((linear x y).F G X p g) ((linear x y).K G X p g) N))
    (c : LinearBlock.Correct ((linear x y).F G X p g) ((linear x y).K G X p g) M N) :
    Matched (linear x y) G X (G.mul z p) g := by
  constructor
  · intro i
    exact (rep.product z p x).trans ((moves a _).trans c.column)
  intro i
  apply EqV.trans (rep.dual z p y)
  apply row_test
  intro t
  rw [read_row]
  exact (dot_congr (EqV.refl _) (moves b t)).trans (c.row _)

theorem linear_local [DecidableEq R] (rep : Rep G X) (full : Full G X)
    (e : dot y x = 1) : Local (linear x y) G X := by
  intro p g
  let D := (linear x y).gram G X p g
  refine ⟨LinearBlock.forward D,LinearBlock.backward D,?_⟩
  intro a b h
  have gram : Gram D ((linear x y).F G X a b) ((linear x y).K G X a b) := h.symm
  have c := LinearBlock.linear_block (linear_normalized rep e p g) gram
  obtain ⟨z,f,i⟩ := full _ _ ⟨c.matrices.2,c.matrices.1⟩
  exact ⟨z,f,i,linear_match rep f i c⟩

end

section
open SWP.Coefficients (Shape Valid Realizes Form Blocks)
variable {B : Block R r} {P : Vec R r → Vec R r → R} {Q : Vec R r → R} {σ τ : R → R} {flag : Bool}
  {D : Shape R B.size}

/-! ## The Gram matrix and unchanged quadratic data in a moving isometry block -/

def shape (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (Q : Vec R r → R) (σ τ : R → R) (flag : Bool) (p g : Fin n) : Shape R B.size :=
  ⟨B.gram G X p g,fun i => Q (B.col i),flag,σ,τ⟩

/-- The full isometry group in the given basis. Its order, dimension
and coefficients are independent of the running product. -/
structure Geometry (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (P : Vec R r → Vec R r → R) (Q : Vec R r → R) (σ τ : R → R) (flag : Bool) : Prop where
  form : ∀ p g, Form (shape B G X Q σ τ flag p g) P Q
  valid : ∀ p g, Valid (shape B G X Q σ τ flag p g)
  dual : ∀ i v, dot (B.dual i) v = P (B.col i) v
  pair : ∀ g x y, P (mv (X g) x) (mv (X g) y) = P x y
  value : flag = true → ∀ g x, Q (mv (X g) x) = Q x
  full : ∀ A C, MatrixReader.Inverse A C →
    (∀ x y, P (mv A x) (mv A y) = P x y) →
    (flag = true → ∀ x, Q (mv A x) = Q x) →
    ∃ z, Same (X z) A ∧ Same (X (G.inv z)) C

theorem Rep.cancel (h : Rep G X) (p y) :
    EqV (mv (X p) (mv (X (G.inv p)) y)) y := by
  apply EqV.trans (h.product _ _ _).symm
  rw [G.mul_inv]
  exact h.act_one y

theorem Geometry.row (d : Geometry B G X P Q σ τ flag) (h : Rep G X) (p i y) :
    dot (BlockReader.row G X p (B.dual i)) y = P (mv (X p) (B.col i)) y := by
  rw [read_row,d.dual,← d.pair p (B.col i)]
  exact (d.form p p).same (EqV.refl _) (h.cancel _ _)

theorem Geometry.realizes (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    {u v : Fin n} (gram : Same (B.gram G X p g) (B.gram G X u v)) :
    Realizes (shape B G X Q σ τ flag p g) (B.F G X u v) (B.K G X u v) P Q := by
  refine ⟨d.form p g,gram.symm,?_,?_⟩
  · intro i y
    have e : EqV (mv (B.F G X u v) (unit i)) (mv (X (place G u v (B.port i))) (B.col i)) :=
      mv_unit _ _
    exact ((d.form p g).same e (EqV.refl y)).trans (d.row h _ _ _).symm
  intro q i
  have e : EqV (mv (B.F G X u v) (unit i)) (mv (X (place G u v (B.port i))) (B.col i)) :=
    mv_unit _ _
  exact ((d.form p g).respect q e).trans (d.value q _ _)

theorem Geometry.match_of_columns (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    (e : ∀ i, EqV (mv (X p) (B.col i)) (mv (X g) (B.col i))) : Matched B G X p g := by
  refine ⟨e,?_⟩
  intro i
  apply row_test
  intro y
  rw [d.row h,d.row h]
  exact (d.form p g).same (e i) (EqV.refl _)

end

section
open SWP.Coefficients (Shape Valid Realizes Form Blocks)
variable {B : Block R r} {P : Vec R r → Vec R r → R} {Q : Vec R r → R} {σ τ : R → R} {flag : Bool}
  {D : Shape R B.size}

/-! ## Selecting designated source and target columns from the same base block -/

def slots (f : Fin b → Fin l) : Rows R l b := tr (fun j => unit (f j))

/-- The block contains all source and target copies of a fixed
nondegenerate list. Other entries, if present, repeat that list. -/
structure Layout (B : Block R r) (P : Vec R r → Vec R r → R)
    (Y : Rows R r b) (u v : Fin b → Fin B.size) : Prop where
  src : ∀ j, B.source (u j) = true ∧ EqV (B.col (u j)) (tr Y j)
  dst : ∀ j, B.source (v j) = false ∧ EqV (B.col (v j)) (tr Y j)
  cover : ∀ i, ∃ j, EqV (B.col i) (tr Y j)
  regular : ∀ {x y}, (∀ t, P (mv Y t) (mv Y x) = P (mv Y t) (mv Y y)) → EqV x y

variable {Y : Rows R r b} {u v : Fin b → Fin B.size}

theorem slots_select (F : Rows R r l) (u : Fin b → Fin l) (i j) :
    mm F (slots u) i j = F i (u j) := dot_unit _ _

theorem select_column {w : Fin b → Fin B.size} {s : Fin n}
    (e : ∀ j, place G p g (B.port (w j)) = s)
    (f : ∀ j, EqV (B.col (w j)) (tr Y j)) (x) :
    EqV (mv (B.F G X p g) (mv (slots w) x)) (mv (X s) (mv Y x)) := by
  intro i
  rw [← mv_mm,← mv_mm (X s)]
  apply dot_congr _ (EqV.refl _)
  intro j
  rw [slots_select]
  change mv (X (place G p g (B.port (w j)))) (B.col (w j)) i = _
  rw [e j]
  exact (f j).map _ _

theorem Layout.source (d : Layout B P Y u v) (G : FinGroup n) (X : Fin n → Mat R r) (p g x) :
    EqV (mv (B.F G X p g) (mv (slots u) x)) (mv (X p) (mv Y x)) := by
  apply select_column _ (fun j => (d.src j).2)
  intro j
  rw [Block.port,(d.src j).1]
  rfl

theorem Layout.target (d : Layout B P Y u v) (G : FinGroup n) (X : Fin n → Mat R r) (p g x) :
    EqV (mv (B.F G X p g) (mv (slots v) x)) (mv (X g) (mv Y x)) := by
  apply select_column _ (fun j => (d.dst j).2)
  intro j
  rw [Block.port,(d.dst j).1]
  rfl

end

section
open SWP.Coefficients (Shape Valid Realizes Form Blocks)
variable {B : Block R r} {P : Vec R r → Vec R r → R} {Q : Vec R r → R} {σ τ : R → R} {flag : Bool}
  {D : Shape R B.size}
variable {Y : Rows R r b} {u v : Fin b → Fin B.size}

/-! ## The two diagonal blocks are nondegenerate and mutually isometric -/

theorem on_span {F : Rows R r B.size} {K : Rows R B.size r}
    (h : Valid D) (f : Realizes D F K P Q) (x y) :
    D.left x (mv D.G y) = P (mv F x) (mv F y) :=
  (D.left_congr (EqV.refl _) (f.gram.read y).symm).trans (f.pairing h _ _).symm

theorem Geometry.pull (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    {w : Fin b → Fin B.size}
    (sel : ∀ x, EqV (mv (B.F G X p g) (mv (slots w) x)) (mv (X z) (mv Y x))) (x y) :
    (shape B G X Q σ τ flag p g).left (mv (slots w) x)
      (mv (B.gram G X p g) (mv (slots w) y)) = P (mv Y x) (mv Y y) := by
  have f := d.realizes h (Same.refl (B.gram G X p g))
  exact (on_span (d.valid p g) f _ _).trans
    ((f.same (sel x) (sel y)).trans (d.pair z _ _))

theorem Geometry.separated (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    (layout : Layout B P Y u v) {w : Fin b → Fin B.size}
    (sel : ∀ x, EqV (mv (B.F G X p g) (mv (slots w) x)) (mv (X z) (mv Y x))) :
    Coefficients.Separated (shape B G X Q σ τ flag p g) (slots w) := by
  intro x y e
  apply layout.regular
  intro t
  exact (d.pull h sel t x).symm.trans
    (((shape B G X Q σ τ flag p g).left_congr (EqV.refl _) e).trans (d.pull h sel t y))

theorem Geometry.blocks (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    (layout : Layout B P Y u v) (p g) :
    Blocks (shape B G X Q σ τ flag p g) (slots u) (slots v) := by
  have a := layout.source G X p g
  have b := layout.target G X p g
  refine ⟨d.separated h layout a,d.separated h layout b,
    fun x y => (d.pull h a x y).trans (d.pull h b x y).symm,?_⟩
  intro q x
  have f := d.realizes h (Same.refl (B.gram G X p g))
  rw [← f.quadratic (d.valid p g) q,← f.quadratic (d.valid p g) q,
    f.respect q (a x),f.respect q (b x),d.value q,d.value q]

end

section
open SWP.Coefficients (Shape Valid Realizes Form Blocks)
variable {B : Block R r} {P : Vec R r → Vec R r → R} {Q : Vec R r → R} {σ τ : R → R} {flag : Bool}
  {D : Shape R B.size}
variable {Y : Rows R r b} {u v : Fin b → Fin B.size}
variable {A H : Mat R B.size}

/-! ## Local coefficients from the isometry block table -/

theorem Geometry.local_match (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    (layout : Layout B P Y u v)
    (f : Same (X z) (matrix (B.F G X p g) (B.K G X p g) A))
    (c : Coefficients.Correct (B.F G X p g) (B.K G X p g) (slots u) (slots v) A H) :
    Matched B G X (G.mul z p) g := by
  apply d.match_of_columns h
  intro i
  obtain ⟨j,k⟩ := layout.cover i
  have t : EqV (B.col i) (mv Y (unit j)) := k.trans
    (show EqV (mv Y (unit j)) (tr Y j) from mv_unit _ _).symm
  have a := (t.map (X p)).trans (layout.source G X p g (unit j)).symm
  exact (h.product _ _ _).trans ((a.map _).trans ((moves f _).trans
    ((c.takes _).trans ((layout.target G X p g _).trans (t.map _).symm))))

theorem Geometry.local_rule (d : Geometry B G X P Q σ τ flag) (h : Rep G X)
    (layout : Layout B P Y u v)
    (witt : ∀ p g, Coefficients.Witt (shape B G X Q σ τ flag p g) b) : Local B G X := by
  intro p g
  obtain ⟨M,N,c⟩ := Coefficients.isometry_block (d.valid p g) (d.blocks h layout p g) (witt p g)
  refine ⟨M,N,?_⟩
  intro p' g' e
  have f := d.realizes h e
  obtain ⟨t,i,_⟩ := c.2 _ _ _ _ f
  obtain ⟨z,s,j⟩ := d.full _ _ ⟨t.matrices.2,t.matrices.1⟩
    (fun x y => (f.same (Coefficients.matrix_act _ _ _ x)
      (Coefficients.matrix_act _ _ _ y)).trans (i.pair x y))
    (fun q x => (f.respect q (Coefficients.matrix_act _ _ _ x)).trans (i.value q x))
  exact ⟨z,s,j,d.local_match h layout s t⟩

end

section
open SWP.SimultaneousLinear (Alphabet record read_record)
variable {B : Block R r} {label : R → Fin q}

/-! ## One nonuniform lookup table indexed by the small Gram matrix -/

theorem find {f : Fin n → Fin a → Fin m} (i : Fin m) :
    (∃ x y, f x y = i) ∨ (∀ x y, f x y ≠ i) := by
  have c (x) : (∃ y, f x y = i) ∨ ¬∃ y, f x y = i := by
    rcases Counting.casesOf (fun y => f x y = i) with e | no
    · exact .inl e
    exact .inr (fun ⟨y,h⟩ => no y h)
  rcases Coord.finite_cases _ c with e | no
  · exact .inl e
  exact .inr (fun x y h => no x ⟨y,h⟩)

abbrev Address (B : Block R r) (q : Nat) := Fin ((q^B.size)^B.size)
def address (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r) (label : R → Fin q)
    (p g : Fin n) := record label (B.gram G X p g)

set_option genInjectivity false in
structure Rule (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (label : R → Fin q) where
  front : Address B q → Mat R B.size
  back : Address B q → Mat R B.size
  step : Fin n → Fin n → Fin n
  response : ∀ p g, Response B G X p g (step p g)
    (front (address B G X label p g)) (back (address B G X label p g))

theorem pairs {A : Type} (P : Fin n → Fin m → A → Prop)
    (h : ∀ x y, ∃ z, P x y z) : ∃ f : Fin n → Fin m → A, ∀ x y, P x y (f x y) :=
  CosetWords.finite_selection (fun x (f : Fin m → A) => ∀ y, P x y (f y))
    (fun x => CosetWords.finite_selection (P x) (h x))

theorem Local.rule (h : Local B G X) (alpha : Alphabet R q label) :
    Nonempty (Rule B G X label) := by
  let f := address B G X label
  let test := fun i (c : Mat R B.size × Mat R B.size) =>
    ∀ p g, f p g = i → ∃ z, Response B G X p g z c.1 c.2
  have cases (i) : ∃ c, test i c := by
    rcases find (f:=f) i with ⟨p,g,e⟩ | no
    · obtain ⟨M,N,a⟩ := h p g
      exact ⟨(M,N),fun x y h => a x y (read_record alpha (e.trans h.symm))⟩
    exact ⟨(fun _ _ => 0,fun _ _ => 0),fun x y h => (no x y h).elim⟩
  obtain ⟨c,t⟩ := CosetWords.finite_selection test cases
  obtain ⟨z,s⟩ := pairs (fun p g z => Response B G X p g z (c (f p g)).1 (c (f p g)).2)
    (fun p g => t _ p g rfl)
  exact ⟨fun i => (c i).1,fun i => (c i).2,z,s⟩

end

end SWP.BlockReader
