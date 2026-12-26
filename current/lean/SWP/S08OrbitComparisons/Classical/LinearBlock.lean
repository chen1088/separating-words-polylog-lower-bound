import SWP.S08OrbitComparisons.Classical.Coefficients

/-! # Two coordinates, their rows and the block Gram matrix -/

namespace SWP.LinearBlock
open SWP.Pairing (Vec Mat dot unit combine dot_congr unit_dot)
open SWP.Rank (Rows zeros mv mm tr mv_mm mv_unit)
open SWP.Coefficients (sum EqV mv_sum dot_sum dot_add dot_scale scale act Gram Cancels
  matrix)
variable {R : Type} [Field R] {l r : Nat} {G M N : Mat R 2} {x y z : Vec R 2} {F : Rows R r 2}
  {K : Rows R 2 r}

def fst : Fin 2 := ⟨0,by decide⟩
def snd : Fin 2 := ⟨1,by decide⟩

def two {α : Type} (x y : α) (i : Fin 2) := if i.val = 0 then x else y

theorem both {P : Fin 2 → Prop} (a : P fst) (b : P snd) : ∀ i, P i :=
  Rank.allRows a (Rank.allRows b (fun i => nomatch i))

omit [Field R] in
theorem eq (a : x fst = y fst) (b : x snd = y snd) : EqV x y := both a b

theorem dot_pair (x y : Vec R 2) : dot x y = x fst*y fst+x snd*y snd := by
  change x fst*y fst+(x snd*y snd+0) = _
  rw [add_zero]

theorem mv_pair (M : Mat R 2) (x : Vec R 2) (i) :
    mv M x i = M i fst*x fst + M i snd*x snd := dot_pair _ _

theorem dot_minus (x y : Vec R l) : dot (Rank.neg x) y = -(dot x y) := by
  have e : EqV (Rank.neg x) (scale (-1) x) := by
    intro i
    rw [Rank.neg,scale,neg_mul,one_mul]
  rw [dot_congr e (EqV.refl _),dot_scale,neg_mul,one_mul]

theorem neg_zero : -(0:R) = 0 := (zero_add _).symm.trans (add_neg_cancel _)

structure Normalized (G : Mat R 2) : Prop where
  source : G fst fst = 1
  target : G snd snd = 1

def a (G : Mat R 2) := G fst snd
def b (G : Mat R 2) := G snd fst

theorem Normalized.second (h : Normalized G) (x) :
    mv G x snd = b G*x fst + x snd := by
  rw [mv_pair,h.target,one_mul]
  rfl

/-! ## The correction sends the column forward and pulls the dual row back -/

def row (b t : R) : Vec R 2 :=
  sum (Rank.neg (unit fst)) (scale t (combine (-b) (unit fst) (unit snd)))

/-- Factoring out the first row makes cancellation against the target
dual row explicit. These are the two rows of the rank-one update in 8.31. -/
def coefficient (b t : R) : Mat R 2 :=
  two (row b t) (Rank.sub (Rank.sub (unit fst) (unit snd)) (scale b (row b t)))

theorem first_row (b t : R) (x) :
    mv (coefficient b t) x fst = -(x fst) + t * ((-b) * x fst + x snd) := by
  change dot (sum (Rank.neg (unit fst))
    (scale t (combine (-b) (unit fst) (unit snd)))) x = _
  rw [dot_sum,dot_minus,unit_dot,dot_scale,Rank.dot_combine,unit_dot,unit_dot]

theorem second_row (b t : R) (x) :
    mv (coefficient b t) x snd = x fst + -(x snd) + -(b * mv (coefficient b t) x fst) := by
  change dot (Rank.sub (Rank.sub (unit fst) (unit snd)) (scale b (row b t))) x = _
  rw [Rank.dot_sub,Rank.dot_sub,unit_dot,unit_dot,dot_scale]
  rfl

def column_step (G M : Mat R 2) (x : Vec R 2) := sum x (mv M (mv G x))

theorem sends (h : Normalized G) (t : R) :
    EqV (column_step G (coefficient (b G) t) (unit fst)) (unit snd) := by
  have u : mv (coefficient (b G) t) (mv G (unit fst)) fst = -1 := by
    rw [first_row,mv_unit,mv_unit,h.source,mul_one]
    change -1 + t * (-(b G) + b G) = -1
    rw [neg_add_cancel,mul_zero,add_zero]
  have v : mv (coefficient (b G) t) (mv G (unit fst)) snd = 1 := by
    rw [second_row,u,mv_unit,mv_unit,h.source,mul_neg,mul_one,neg_neg]
    change 1 + -(b G) + b G = 1
    rw [add_assoc,neg_add_cancel,add_zero]
  apply eq
  · rw [column_step,sum,u,Pairing.unit_eq,Pairing.unit_ne (show fst ≠ snd from by decide),add_neg_cancel]
  rw [column_step,sum,v,Pairing.unit_eq,Pairing.unit_ne (show snd ≠ fst from by decide),zero_add]

theorem pulls (h : Normalized G) (t : R) (x) :
    Coefficients.update G (coefficient (b G) t) x snd = x fst := by
  rw [Coefficients.update,sum,h.second,second_row]
  rw [add_comm (b G * _),add_assoc (x fst + _),neg_add_cancel,add_zero,add_comm,add_assoc,neg_add_cancel,add_zero]

section

/-! ## Invertibility of the auxiliary matrix I plus M G -/

def step (G M : Mat R 2) : Mat R 2 := fun i => sum (unit i) (mm M G i)

theorem step_act (G M : Mat R 2) (x) :
    EqV (mv (step G M) x) (column_step G M x) := by
  intro i
  change dot (sum (unit i) (mm M G i)) x = x i + mv M (mv G x) i
  rw [dot_sum,unit_dot,← mv_mm]
  rfl

def Special (L : Mat R 2) := L fst fst = 0 ∧ L snd fst = 1 ∧ L fst snd ≠ 0

theorem Special.act {L : Mat R 2} (p : Special L) (x) :
    mv L x fst = L fst snd * x snd ∧ mv L x snd = x fst + L snd snd * x snd := by
  rw [mv_pair,mv_pair,p.1,p.2.1,zero_mul,zero_add,one_mul]
  exact ⟨rfl,rfl⟩

theorem Special.kernel {L : Mat R 2} (p : Special L) (e : EqV (mv L x) (zeros R 2)) :
    EqV x (zeros R 2) := by
  obtain ⟨u,v⟩ := p.act x
  have d : x snd = 0 := mul_left_cancel₀ p.2.2 (u.symm.trans ((e _).trans (mul_zero _).symm))
  have f := v.symm.trans (e snd)
  rw [d,mul_zero,add_zero] at f
  exact eq f d

variable [DecidableEq R]

def toggle (a : R) : R := if a = 0 then 1 else 0
def forward (G : Mat R 2) := coefficient (b G) (toggle (a G))

theorem pivot (h : Normalized G) :
    step G (forward G) fst snd = -(a G) + toggle (a G) * ((-b G) * a G + 1) := by
  apply Eq.trans (mv_unit (step G (forward G)) snd fst).symm
  rw [step_act,column_step,sum,Pairing.unit_ne (show fst ≠ snd from by decide),
    zero_add,forward,first_row,mv_unit,mv_unit,h.target]
  rfl

theorem special (h : Normalized G) : Special (step G (forward G)) := by
  have f := (show EqV (mv (step G (forward G)) (unit fst)) (tr (step G (forward G)) fst)
    from mv_unit _ _).symm.trans ((step_act _ _ _).trans (sends h _))
  refine ⟨(f fst).trans (Pairing.unit_ne (show fst ≠ snd from by decide)),
    (f snd).trans (Pairing.unit_eq _),?_⟩
  rw [pivot h,toggle]
  by_cases e : a G = 0
  · rw [ite_eq_left e,e,mul_zero,zero_add,neg_zero,zero_add,one_mul]
    exact Ne.symm zero_ne_one
  rw [ite_eq_right e,zero_mul,add_zero]
  intro p
  exact e ((neg_neg _).symm.trans ((congrArg Neg.neg p).trans neg_zero))

end

section

/-! ## A two-sided inverse computed without inverting the coefficient -/

def low (L M : Mat R 2) := scale (-(L fst snd)⁻¹) (M fst)
def solve (L M : Mat R 2) : Mat R 2 :=
  two (Rank.sub (Rank.neg (M snd)) (scale (L snd snd) (low L M))) (low L M)

theorem solves {L : Mat R 2} (p : Special L) (M x) :
    EqV (sum (mv L (mv (solve L M) x)) (mv M x)) (zeros R 2) := by
  obtain ⟨u,v⟩ := p.act (mv (solve L M) x)
  apply eq
  · rw [sum,u]
    change L fst snd * dot (scale (-(L fst snd)⁻¹) (M fst)) x + dot (M fst) x = 0
    rw [dot_scale,← mul_assoc,mul_neg,mul_inv_cancel₀ p.2.2,neg_mul,one_mul,neg_add_cancel]
  rw [sum,v]
  change dot (Rank.sub (Rank.neg (M snd)) (scale (L snd snd) (low L M))) x +
    L snd snd * dot (low L M) x + dot (M snd) x = 0
  rw [Rank.dot_sub,dot_minus,dot_scale,add_assoc _ (-_),neg_add_cancel,add_zero,neg_add_cancel]

theorem cancel_right (p : Special (step G M)) : Cancels G M (solve (step G M) M) := by
  intro x
  let N := solve (step G M) M
  have e := solves p M x
  intro i
  change mv N x i + mv M (sum x (mv G (mv N x))) i = 0
  rw [mv_sum,sum,add_comm (mv M x i),← add_assoc]
  exact (congrArg (· + mv M x i) (step_act G M (mv N x) i).symm).trans (e i)

theorem lift_step (G M : Mat R 2) (x) :
    EqV (mv (step G M) (mv M x)) (mv M (Coefficients.update G M x)) :=
  (step_act _ _ _).trans (mv_sum _ _ _).symm

theorem cancel_left (p : Special (step G M)) : Cancels G (solve (step G M) M) M := by
  intro x
  let N := solve (step G M) M
  let L := step G M
  let y := Coefficients.update G M x
  apply p.kernel
  apply EqV.trans (mv_sum _ _ _)
  intro i
  change mv L (mv M x) i + mv L (mv N y) i = 0
  rw [add_comm]
  exact (congrArg (mv L (mv N y) i + ·) (lift_step G M x i)).trans (solves p M y i)

variable [DecidableEq R]

def backward (G : Mat R 2) := solve (step G (forward G)) (forward G)

theorem cancels (h : Normalized G) :
    Cancels G (forward G) (backward G) ∧ Cancels G (backward G) (forward G) :=
  ⟨cancel_right (special h),cancel_left (special h)⟩

end

section

/-! ## Fixing previous columns and dual rows -/

theorem earlier_row {u : Vec R r} (prev : ∀ j, dot u (tr F j) = 0)
    (K : Rows R 2 r) (M : Mat R 2) (x) : dot u (act F K M x) = dot u x := by
  have z : EqV (mv (tr F) u) (zeros R 2) := fun i =>
    (Pairing.dot_comm _ _).trans (prev i)
  rw [Coefficients.act,dot_add,Coefficients.dot_transpose F,
    dot_congr (EqV.refl _) z,Coefficients.dot_zero,add_zero]

theorem first_column (p : Gram G F K) (h : Normalized G) (t) :
    EqV (act F K (coefficient (b G) t) (tr F fst)) (tr F snd) := by
  have e (j) : EqV (mv F (unit j)) (tr F j) := mv_unit _ _
  have u : EqV (mv K (tr F fst)) (mv G (unit fst)) :=
    ((e fst).map K).symm.trans (p.read _)
  exact ((e fst).symm.plus ((u.map _).map F)).trans
    ((mv_sum F _ _).symm.trans (((sends h t).map F).trans (e snd)))

theorem second_row_pull (p : Gram G F K) (h : Normalized G) (t x) :
    dot (K snd) (act F K (coefficient (b G) t) x) = dot (K fst) x :=
  (p.update _ x snd).trans (pulls h t _)

variable [DecidableEq R]

theorem source_row (p : Gram G F K) (h : Normalized G) (x) :
    dot (K fst) (act F K (backward G) x) = dot (K snd) x :=
  (second_row_pull p h (toggle (a G)) _).symm.trans
    (dot_congr (EqV.refl _) ((cancels h).1.actual p x))

theorem target_column (p : Gram G F K) (h : Normalized G) :
    EqV (act F K (backward G) (tr F snd)) (tr F fst) :=
  (Coefficients.act_congr _ _ _ (first_column p h (toggle (a G))).symm).trans
    ((cancels h).2.actual p _)

end

section

/-! ## Lemma 8.31, correcting one linear block from the Gram matrix -/

structure Correct (F : Rows R r 2) (K : Rows R 2 r) (M N : Mat R 2) : Prop where
  right : ∀ x, EqV (act F K M (act F K N x)) x
  left : ∀ x, EqV (act F K N (act F K M x)) x
  column : EqV (act F K M (tr F fst)) (tr F snd)
  inverse_column : EqV (act F K N (tr F snd)) (tr F fst)
  row : ∀ x, dot (K fst) (act F K N x) = dot (K snd) x
  inverse_row : ∀ x, dot (K snd) (act F K M x) = dot (K fst) x
  fixed : ∀ x, EqV (mv K x) (zeros R 2) → EqV (act F K M x) x ∧ EqV (act F K N x) x
  dual : ∀ u, (∀ j, dot u (tr F j) = 0) → ∀ x,
    dot u (act F K N x) = dot u x ∧ dot u (act F K M x) = dot u x

theorem Correct.matrices (p : Correct F K M N) :
    (∀ i j, mm (matrix F K M) (matrix F K N) i j = Pairing.eye R r i j) ∧
    (∀ i j, mm (matrix F K N) (matrix F K M) i j = Pairing.eye R r i j) :=
  ⟨Coefficients.matrix_cancel p.right,Coefficients.matrix_cancel p.left⟩

variable [DecidableEq R]

/-- These coefficients are functions of G only. Even when the source
and target are dependent the same formulas apply. No inversion of the
rank-one updated coefficient or of the Gram matrix is required. -/
theorem linear_block (h : Normalized G) (p : Gram G F K) :
    Correct F K (forward G) (backward G) :=
  ⟨(cancels h).1.actual p,(cancels h).2.actual p,first_column p h _,
    target_column p h,source_row p h,second_row_pull p h _,
    fun _ e => ⟨Coefficients.fixes e _ _,Coefficients.fixes e _ _⟩,
    fun _ e _ => ⟨earlier_row e _ _ _,earlier_row e _ _ _⟩⟩

end

end SWP.LinearBlock
