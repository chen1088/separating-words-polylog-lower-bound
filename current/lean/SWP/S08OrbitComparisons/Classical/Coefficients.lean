import SWP.S08OrbitComparisons.Classical.CoefficientsWitt

/-! # Extracting coefficient identities on all inputs to the table -/

namespace SWP.Coefficients
open SWP.Pairing (Vec Mat dot unit combine dot_congr unit_dot total_congr pairing)
open SWP.Rank (Rows zeros mv mm tr mv_mm mv_linear mv_unit mv_zeros)
variable {R : Type} [Field R] {a b c e k l r s t : Nat}

section

def update (G M : Mat R l) (u : Vec R l) := sum u (mv G (mv M u))

def Cancels (G M N : Mat R l) :=
  ∀ x, EqV (sum (mv N x) (mv M (update G N x))) (zeros R l)

def Takes (G M : Mat R l) (U V : Rows R l b) := ∀ x,
  EqV (sum (mv U x) (mv M (mv G (mv U x)))) (mv V x)

structure Table (D : Shape R l) (U V : Rows R l b) (M N : Mat R l) : Prop where
  pair : ∀ s t, D.delta s t (mv M s) (mv M t) = 0
  value : D.quad = true → ∀ s, D.change s (mv M s) = 0
  right : Cancels D.G M N
  left : Cancels D.G N M
  takes : Takes D.G M U V

variable {D : Shape R l} {U V : Rows R l b}
variable {B : Operator R l} {M N : Mat R l}

theorem Shape.on_dual (D : Shape R l) (M s) :
    EqF (D.move M (dual s)) (extend (dual s) (mv M s)) :=
  ⟨(EqV.refl _).plus ((D.read_dual s).map _),EqV.refl _⟩

theorem Shape.read_move (D : Shape R l) (M s) :
    EqV (D.read (D.move M (dual s))) (update D.G M s) :=
  (D.read_congr (D.on_dual M s)).trans ((D.read_extend _ _).trans
    ((D.read_dual _).plus (EqV.refl _)))

theorem cancel_identity (h : ∀ x, EqF (D.move M (D.move N x)) x) : Cancels D.G M N := by
  intro s
  have p : EqV (D.move N (dual s)).1 (mv N s) :=
    (D.on_dual N s).1.trans (zero_sum _)
  exact (p.plus ((D.read_move N s).map M)).symm.trans (h (dual s)).1

theorem Solution.table (p : Solution D U V M N) (h : Valid D) : Table D U V M N := by
  refine ⟨?_,?_,cancel_identity p.right,cancel_identity p.left,?_⟩
  · intro s t
    have e := (D.B_congr (D.on_dual M s).symm (D.on_dual M t).symm).trans
      (p.pair (dual s) (dual t))
    rw [h.B_extend,D.delta_congr (D.read_dual s) (D.read_dual t)] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · intro q s
    have e := (D.value_congr (D.on_dual M s).symm).trans (p.value q (dual s))
    rw [h.Q_extend q,D.change_congr (D.read_dual s)] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  intro x
  have k : EqV (D.read (column (mv U x))) (mv D.G (mv U x)) := sum_zero _
  exact ((EqV.refl (mv U x)).plus (k.map M).symm).trans (p.takes x).1

end

section

/-! ## Interpreting a coefficient on dependent columns and pairing rows -/

def act (F : Rows R r l) (K : Rows R l r) (M : Mat R l) (x : Vec R r) :=
  sum x (mv F (mv M (mv K x)))

def matrix (F : Rows R r l) (K : Rows R l r) (M : Mat R l) : Mat R r :=
  fun i => sum (unit i) (mm (mm F M) K i)

def Gram (G : Mat R l) (F : Rows R r l) (K : Rows R l r) :=
  ∀ i j, mm K F i j = G i j

variable {G M N : Mat R l} {F : Rows R r l} {K : Rows R l r} {U V : Rows R l b} {x y : Vec R r}

theorem matrix_act (F : Rows R r l) (K : Rows R l r) (M : Mat R l) (x) :
    EqV (mv (matrix F K M) x) (act F K M x) := by
  intro i
  change dot (sum (unit i) (mm (mm F M) K i)) x = x i + mv F (mv M (mv K x)) i
  rw [dot_sum,unit_dot,← mv_mm F,← mv_mm (mm F M)]
  rfl

theorem act_congr (F : Rows R r l) (K : Rows R l r) (M : Mat R l) (p : EqV x y) :
    EqV (act F K M x) (act F K M y) := p.plus (((p.map K).map M).map F)

theorem Gram.read (p : Gram G F K) (x) : EqV (mv K (mv F x)) (mv G x) :=
  fun i => (mv_mm _ _ _ i).symm.trans (dot_congr (p i) (EqV.refl _))

theorem Gram.update (p : Gram G F K) (M x) :
    EqV (mv K (act F K M x)) (update G M (mv K x)) :=
  (mv_sum K _ _).trans ((EqV.refl _).plus (p.read _))

theorem Cancels.actual (h : Cancels G M N) (p : Gram G F K) (x) :
    EqV (act F K M (act F K N x)) x := by
  have e : EqV (sum (mv N (mv K x)) (mv M (mv K (act F K N x)))) (zeros R l) :=
    ((EqV.refl _).plus ((p.update N x).map M)).trans (h _)
  have z := (mv_sum F _ _).symm.trans ((e.map F).trans (show EqV (mv F (zeros R l))
    (zeros R r) from mv_zeros F))
  intro i
  change (x i + mv F (mv N (mv K x)) i) + mv F (mv M (mv K (act F K N x))) i = x i
  rw [add_assoc]
  exact (congrArg (x i + ·) (z i)).trans (add_zero _)

theorem Takes.actual (h : Takes G M U V) (p : Gram G F K) (s) :
    EqV (act F K M (mv F (mv U s))) (mv F (mv V s)) :=
  ((EqV.refl _).plus (((p.read _).map M).map F)).trans
    ((mv_sum F _ _).symm.trans ((h s).map F))

theorem fixes (h : EqV (mv K x) (zeros R l)) (F : Rows R r l) (M : Mat R l) :
    EqV (act F K M x) x := by
  have a := (h.map M).trans (show EqV (mv M (zeros R l)) (zeros R l) from mv_zeros M)
  have b := (a.map F).trans (show EqV (mv F (zeros R l)) (zeros R r) from mv_zeros F)
  exact ((EqV.refl x).plus b).trans (sum_zero x)

end

section

/-! ## Extending equalities from the individual columns -/

def scale (p : R) (x : Vec R a) := fun i => p * x i

theorem mv_scale (M : Rows R a b) (p : R) (x) :
    EqV (mv M (scale p x)) (scale p (mv M x)) := by
  intro i
  change dot (M i) (scale p x) = p * dot (M i) x
  apply Eq.trans _ (Pairing.mul_total p (fun j => M i j * x j))
  exact total_congr (fun j => by rw [scale,← mul_assoc,mul_comm (M i j),mul_assoc])

theorem dot_scale (p : R) (x y : Vec R a) :
    dot (scale p x) y = p * dot x y :=
  (total_congr (f:=fun i => p*x i*y i) (g:=fun i => p*(x i*y i))
    (fun _ => mul_assoc _ _ _)).trans (Pairing.mul_total _ _)

theorem dot_right (p : R) (x y : Vec R a) :
    dot x (scale p y) = p * dot x y := by
  rw [Pairing.dot_comm,dot_scale,Pairing.dot_comm]

theorem by_basis (P : Vec R l → Prop)
    (congr : ∀ {x y}, EqV x y → P x → P y) (zero : P (zeros R l))
    (basis : ∀ i, P (unit i)) (add : ∀ p x y, P x → P y → P (combine p x y)) (w) : P w := by
  have aux : ∀ {b} (L : Fin b → Vec R l), (∀ i, P (L i)) → ∀ v, P (Rank.weighted L v) := by
    intro b
    induction b with
    | zero => exact fun _ _ _ => zero
    | succ b ih =>
      intro L h v
      exact add (v (Rank.first b)) _ _ (h _) (ih (fun j => L j.succ) (fun j => h _) (Rank.tail v))
  apply congr _ (aux _ basis w)
  intro i
  exact (Rank.weighted_mv unit w i).trans ((dot_congr (fun j => Pairing.eye_at j i)
    (EqV.refl w)).trans (unit_dot _ _))

variable {D : Shape R l}

theorem Shape.Q_unit (D : Shape R l) (i) : D.Q (unit i) = D.diagonal i := by
  rw [Shape.Q,unit_dot,mv_unit,Shape.upper,ite_eq_left rfl]

theorem Shape.Q_scale (D : Shape R l) (p x) :
    D.Q (scale p x) = p*p*D.Q x := by
  rw [Shape.Q,dot_congr (EqV.refl _) (mv_scale _ _ _),dot_scale,dot_right,mul_assoc]
  rfl

theorem Valid.combine_Q (h : Valid D) (q : D.quad = true) (p x y) :
    D.Q (combine p x y) = D.Q y + (p*p*D.Q x + p * dot x (mv D.G y)) := by
  have e : EqV (combine p x y) (sum y (scale p x)) := fun _ => add_comm _ _
  rw [D.Q_congr e,h.Q_add q,D.Q_scale,dot_scale]

theorem Valid.combine_left (h : Valid D) (p x y z) :
    D.left (combine p x y) z = D.σ p * D.left x z + D.left y z := by
  change D.left (sum (scale p x) y) z = _
  rw [h.left_add]
  have k : EqV (fun i => D.σ (scale p x i)) (scale (D.σ p) (fun i => D.σ (x i))) :=
    fun _ => h.product _ _
  exact congrArg (· + D.left y z) ((dot_congr k (EqV.refl z)).trans (dot_scale _ _ _))

end

section

/-! ## Reading an actual form from the columns, including dependencies -/

/-- Ambient form laws. Only the indicated specializations of
sesquilinearity, symmetry and polarization will be needed. -/
structure Form (D : Shape R l) (B : Vec R r → Vec R r → R) (Q : Vec R r → R) : Prop where
  same : ∀ {x y v w}, EqV x y → EqV v w → B x v = B y w
  zero : ∀ y, B (zeros R r) y = 0
  first : ∀ p x y z, B (combine p x y) z = D.σ p * B x z + B y z
  second : ∀ x y z, B x (sum y z) = B x y + B x z
  reverse : ∀ x y, B x y = D.τ (B y x)
  trivial : D.quad = true → ∀ x, D.σ x = x
  respect : D.quad = true → ∀ {x y}, EqV x y → Q x = Q y
  value_zero : D.quad = true → Q (zeros R r) = 0
  value : D.quad = true → ∀ p x y, Q (combine p x y) = Q y + (p*p*Q x + p * B x y)

structure Realizes (D : Shape R l) (F : Rows R r l) (K : Rows R l r)
    (B : Vec R r → Vec R r → R) (Q : Vec R r → R) : Prop extends Form D B Q where
  gram : Gram D.G F K
  rows : ∀ i y, B (mv F (unit i)) y = mv K y i
  diagonal : D.quad = true → ∀ i, Q (mv F (unit i)) = D.diagonal i

variable {D : Shape R l} {B : Vec R r → Vec R r → R} {Q : Vec R r → R} {F : Rows R r l}
  {K : Rows R l r} {M N : Mat R l} {U V : Rows R l b}

theorem Realizes.pairing (p : Realizes D F K B Q) (h : Valid D) (x y) :
    B (mv F x) y = D.left x (mv K y) := by
  apply by_basis (fun x => B (mv F x) y = D.left x (mv K y)) _ _ _ _ x
  · intro u v e k
    exact (p.same (e.map F).symm (EqV.refl y)).trans
      (k.trans (D.left_congr e (EqV.refl _)))
  · have e : EqV (mv F (zeros R l)) (zeros R r) := mv_zeros F
    exact (p.same e (EqV.refl y)).trans ((p.zero y).trans (h.zero_left _).symm)
  · intro i
    exact (p.rows i y).trans (h.test_unit _ _).symm
  intro a u v e k
  have f : EqV (mv F (combine a u v)) (combine a (mv F u) (mv F v)) := mv_linear _ _ _ _
  rw [p.same f (EqV.refl y),p.first,h.combine_left,e,k]

theorem Realizes.quadratic (p : Realizes D F K B Q) (h : Valid D) (q : D.quad = true) (x) :
    Q (mv F x) = D.Q x := by
  apply by_basis (fun x => Q (mv F x) = D.Q x) _ _ _ _ x
  · intro u v e k
    exact (p.respect q (e.map F).symm).trans (k.trans (D.Q_congr e))
  · have e : EqV (mv F (zeros R l)) (zeros R r) := mv_zeros F
    exact (p.respect q e).trans ((p.value_zero q).trans D.Q_zero.symm)
  · intro i
    exact (p.diagonal q i).trans (D.Q_unit i).symm
  intro a u v e k
  have f : EqV (mv F (combine a u v)) (combine a (mv F u) (mv F v)) := mv_linear _ _ _ _
  have j : D.left u (mv K (mv F v)) = dot u (mv D.G v) :=
    dot_congr (fun _ => p.trivial q _) (p.gram.read v)
  rw [p.respect q f,p.value q,p.pairing h,h.combine_Q q,e,k,j]

end

section
variable {D : Shape R l} {B : Vec R r → Vec R r → R} {Q : Vec R r → R} {F : Rows R r l}
  {K : Rows R l r} {M N : Mat R l} {U V : Rows R l b}

/-! ## Substituting actual columns in the formal equations -/

theorem Form.first_add (p : Form D B Q) (h : Valid D) (x y z) :
    B (sum x y) z = B x z + B y z := by
  have e : EqV (sum x y) (combine 1 x y) :=
    fun i => congrArg (· + y i) (one_mul (x i)).symm
  rw [p.same e (EqV.refl _),p.first,h.one,one_mul]

theorem Form.Q_add (p : Form D B Q) (q : D.quad = true) (x y) :
    Q (sum x y) = Q x + (Q y + B y x) := by
  have e : EqV (sum x y) (combine 1 y x) := by
    intro i
    rw [sum,combine,one_mul,add_comm]
  rw [p.respect q e,p.value q,one_mul,one_mul,one_mul]

theorem Realizes.B_act (p : Realizes D F K B Q) (h : Valid D) (M x y) :
    B (act F K M x) (act F K M y) =
      B x y + D.delta (mv K x) (mv K y) (mv M (mv K x)) (mv M (mv K y)) := by
  change B (sum x (mv F (mv M (mv K x)))) (act F K M y) = _
  rw [p.first_add h,p.pairing h,D.left_congr (EqV.refl _) (p.gram.update M y),
    act,p.second,p.reverse x (mv F _),p.pairing h]
  change B x y + D.right (mv K x) (mv M (mv K y)) +
    D.left (mv M (mv K x)) (update D.G M (mv K y)) = _
  rw [add_assoc,add_comm (D.right _ _)]
  rfl

theorem Realizes.Q_act (p : Realizes D F K B Q) (h : Valid D) (q : D.quad = true) (M x) :
    Q (act F K M x) = Q x + D.change (mv K x) (mv M (mv K x)) := by
  rw [act,p.Q_add q,p.quadratic h q,p.pairing h]
  have e (u) : D.left u (mv K x) = dot u (mv K x) :=
    dot_congr (fun _ => p.trivial q _) (EqV.refl _)
  rw [e]
  rfl

structure Correct (F : Rows R r l) (K : Rows R l r) (U V : Rows R l b)
    (M N : Mat R l) : Prop where
  right : ∀ x, EqV (act F K M (act F K N x)) x
  left : ∀ x, EqV (act F K N (act F K M x)) x
  takes : ∀ x, EqV (act F K M (mv F (mv U x))) (mv F (mv V x))
  fixed : ∀ x, EqV (mv K x) (zeros R l) → EqV (act F K M x) x ∧ EqV (act F K N x) x

structure Preserves (D : Shape R l) (F : Rows R r l) (K : Rows R l r)
    (M : Mat R l) (B : Vec R r → Vec R r → R) (Q : Vec R r → R) : Prop where
  pair : ∀ x y, B (act F K M x) (act F K M y) = B x y
  value : D.quad = true → ∀ x, Q (act F K M x) = Q x

theorem Table.correct (t : Table D U V M N) (p : Gram D.G F K) : Correct F K U V M N :=
  ⟨t.right.actual p,t.left.actual p,t.takes.actual p,fun _ e => ⟨fixes e _ _,fixes e _ _⟩⟩

theorem Table.preserves (t : Table D U V M N) (h : Valid D) (p : Realizes D F K B Q) :
    Preserves D F K M B Q := by
  constructor
  · intro x y
    rw [p.B_act h,t.pair,add_zero]
  intro q x
  rw [p.Q_act h q,t.value q,add_zero]

end

section
variable {G M N : Mat R l} {F : Rows R r l} {K : Rows R l r} {U V : Rows R l b} {x y : Vec R r}

/-! ## The two inverse matrices are literally I plus F M K and I plus F N K -/

theorem matrix_column (F : Rows R r l) (K : Rows R l r) (M : Mat R l) (j) :
    EqV (tr (matrix F K M) j) (act F K M (unit j)) :=
  (show EqV (mv (matrix F K M) (unit j)) (tr (matrix F K M) j)
    from mv_unit _ _).symm.trans (matrix_act _ _ _ _)

theorem matrix_cancel (h : ∀ x, EqV (act F K M (act F K N x)) x) (i j) :
    mm (matrix F K M) (matrix F K N) i j = Pairing.eye R r i j := by
  apply Eq.trans (matrix_act F K M (tr (matrix F K N) j) i)
  exact (act_congr F K M (matrix_column F K N j) i).trans
    ((h (unit j) i).trans (Pairing.eye_at i j).symm)

theorem Correct.matrices (c : Correct F K U V M N) :
    (∀ i j, mm (matrix F K M) (matrix F K N) i j = Pairing.eye R r i j) ∧
    (∀ i j, mm (matrix F K N) (matrix F K M) i j = Pairing.eye R r i j) :=
  ⟨matrix_cancel c.right,matrix_cancel c.left⟩

end

section
variable {D : Shape R l} {U V : Rows R l b}

/-! ## Lemma 8.30, correcting one isometry block -/

def Works (D : Shape R l) (U V : Rows R l b) (M N : Mat R l) :=
  Table D U V M N ∧ ∀ {r} (F : Rows R r l) (K : Rows R l r) B Q,
    Realizes D F K B Q → Correct F K U V M N ∧
    Preserves D F K M B Q ∧ Preserves D F K N B Q

theorem Table.works {M N} (p : Table D U V M N) (h : Valid D) : Works D U V M N := by
  refine ⟨p,?_⟩
  intro r F K B Q y
  have c := p.correct y.gram
  have i := p.preserves h y
  refine ⟨c,i,?_⟩
  constructor
  · intro x z
    exact (i.pair _ _).symm.trans (y.same (c.right x) (c.right z))
  intro q x
  exact (i.value q _).symm.trans (y.respect q (c.right x))

/-- For fixed designated source and target positions, choose the two
coefficients before any ambient dimension, column list or pairing rows.
The columns need not be independent. Both inverses, all earlier
orthogonal targets and the ambient form are preserved as specified. -/
theorem isometry_block (h : Valid D) (p : Blocks D U V) (witt : Witt D b) :
    ∃ M N, Works D U V M N := by
  obtain ⟨M,N,s⟩ := formal_solution h p witt
  exact ⟨M,N,(s.table h).works h⟩

end

end SWP.Coefficients
