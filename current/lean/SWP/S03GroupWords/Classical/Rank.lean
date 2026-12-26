import SWP.S03GroupWords.Classical.RankDiff

/-! # Certificates for both the null space and the quotient -/

namespace SWP.Rank
open SWP.PositiveWalk SWP.Pairing
variable {R : Type} [Field R] {a b c d e k n p r s v : Nat} {G : FinGroup n} {g : Fin n}
  {H : Ambient G R d e}

section

def Kernel (M : Rows R a d) (x : Vec R d) := ∀ i, mv M x i = 0

def Range (M : Rows R a d) (y : Vec R a) := ∃ x, ∀ i, mv M x i = y i

structure Basis (P : Vec R d → Prop) (F : Rows R d a) : Prop where
  indep : Independent F
  span : ∀ x, P x ↔ Range F x

set_option genInjectivity false in
structure Resolution (M : Rows R a d) (f r : Nat) where
  dim : f+r = d
  free : Rows R d f
  coord : Rows R r d
  basis : Basis (Kernel M) free
  onto : ∀ v, Range coord v
  kernel : ∀ x, Kernel M x ↔ Kernel coord x

variable {M : Rows R a d} {F : Rows R d b} {Y : Rows R d c}

theorem Basis.compare [DecidableEq R] {P : Vec R d → Prop}
    (h : Basis P F) (k : Basis P Y) : b ≤ c := by
  have ex (i : Fin b) : Range Y (tr F i) :=
    (k.span _).mp ((h.span _).mpr ⟨unit i,mv_unit F i⟩)
  obtain ⟨Z,eq⟩ := CosetWords.finite_selection _ ex
  have same (i j) : mm Y (tr Z) i j = F i j := eq j i
  apply Independent.bound (M:=tr Z)
  intro x e
  apply h.indep x
  intro i
  exact (dot_congr (fun j => (same i j).symm) (fun _ => rfl)).trans
    ((mv_mm Y (tr Z) x i).trans ((mv_congr Y e i).trans (mv_zeros _ _)))

theorem Basis.unique [DecidableEq R] {P : Vec R d → Prop}
    (h : Basis P F) (k : Basis P Y) : b = c :=
  Nat.le_antisymm (h.compare k) (k.compare h)

def addRow {R : Type} (x : Vec R d) (F : Rows R a d) : Rows R (a+1) d
  | ⟨0,_⟩ => x
  | ⟨i+1,h⟩ => F ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem allRows {P : Fin (a+1) → Prop} (p : P (first a)) (q : ∀ i : Fin a, P i.succ) :
    ∀ i, P i := by
  intro i
  match i with
  | ⟨0,_⟩ => exact p
  | ⟨j+1,h⟩ => exact q ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem dot_zero (x : Vec R a) : dot (zeros R a) x = 0 :=
  (dot_comm _ _).trans (mv_zeros (fun _ : Fin 1 => x) (first 0))

theorem dot_tail (x : Vec R a) (y : Vec R (a+1)) : dot (cons 0 x) y = dot x (tail y) := by
  change 0*y (first a)+dot x (tail y) = _
  rw [zero_mul,zero_add]

theorem dot_head (x y : Vec R (a+1)) :
    dot x y = x (first a) * y (first a) + dot (tail x) (tail y) := rfl

omit [Field R] in
theorem cons_eq {x y : Vec R (a+1)} (h : x (first a) = y (first a))
    (s : ∀ i, tail x i = tail y i) : ∀ i, x i = y i := allRows h s

end

section

/-! ## An unconstrained first variable adds one basis vector -/

def omitFirst (M : Rows R a d) : Rows R a (d+1) := fun i => cons 0 (M i)
def tails (M : Rows R a (d+1)) : Rows R a d := fun i => tail (M i)
def extend (F : Rows R d b) : Rows R (d+1) (b+1) :=
  addRow (unit (first b)) (omitFirst F)

theorem extend_head (F : Rows R d b) (x : Vec R (b+1)) :
    mv (extend F) x (first d) = x (first b) := unit_dot _ _

theorem extend_tail (F : Rows R d b) (x : Vec R (b+1)) (i) :
    mv (extend F) x i.succ = mv F (tail x) i := dot_tail _ _

theorem extend_indep {F : Rows R d b} (h : Independent F) : Independent (extend F) := by
  intro x p
  apply allRows
  · exact (extend_head F x).symm.trans (p _)
  · exact h (tail x) (fun i => (extend_tail F x i).symm.trans (p _))

theorem extend_range (F : Rows R d b) (y : Vec R (d+1)) :
    Range (extend F) y ↔ Range F (tail y) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨tail x,fun i => (extend_tail F x i).symm.trans (h _)⟩
  · rintro ⟨x,h⟩
    let z := cons (y (first d)) x
    exact ⟨z,allRows (extend_head _ _) (fun i => (extend_tail F z i).trans (h i))⟩

variable {M : Rows R a (d+1)}

theorem free_kernel (zero : ∀ i, M i (first d) = 0) (x) :
    Kernel M x ↔ Kernel (tails M) (tail x) := by
  have eq (i) : mv M x i = mv (tails M) (tail x) i := by
    rw [mv,dot_head,zero,zero_mul,zero_add]; rfl
  exact ⟨fun h i => (eq i).symm.trans (h i),fun h i => (eq i).trans (h i)⟩

def free {f : Nat} (zero : ∀ i, M i (first d) = 0)
    (A : Resolution (tails M) f r) : Resolution M (f+1) r where
  dim := by rw [Nat.succ_add,A.dim]
  free := extend A.free
  coord := omitFirst A.coord
  basis := ⟨extend_indep A.basis.indep,fun x => (free_kernel zero x).trans
    ((A.basis.span (tail x)).trans (extend_range A.free x).symm)⟩
  onto v := by
    obtain ⟨w,h⟩ := A.onto v
    exact ⟨cons 0 w,fun i => (dot_tail (A.coord i) _).trans (h i)⟩
  kernel x := by
    apply Iff.trans (free_kernel zero x)
    apply Iff.trans (A.kernel _)
    exact ⟨fun h i => (dot_tail (A.coord i) x).trans (h i),
      fun h i => (dot_tail (A.coord i) x).symm.trans (h i)⟩

end

/-! ## Reinserting the variable determined by a pivot equation -/

def solve (p : Vec R (d+1)) (y : Vec R d) : R := -(p (first d))⁻¹ * dot (tail p) y

theorem solve_eq (p : Vec R (d+1)) (live : p (first d) ≠ 0) (x : Vec R (d+1)) :
    dot p x = 0 ↔ x (first d) = solve p (tail x) := by
  rw [dot_head]
  have h : p (first d)*solve p (tail x) = -(dot (tail p) (tail x)) := by
    rw [solve,neg_mul,mul_neg,← mul_assoc,mul_inv_cancel₀ live,one_mul]
  constructor
  · intro e
    apply mul_left_cancel₀ live
    rw [h]
    apply add_left_cancel (a:=dot (tail p) (tail x))
    rw [add_comm _ (_*_),e,add_neg_cancel]
  · intro e
    rw [e,h,neg_add_cancel]

def graph (p : Vec R (d+1)) (F : Rows R d b) : Rows R (d+1) b :=
  addRow (fun i => -(p (first d))⁻¹ * dot (tail p) (tr F i)) F

theorem graph_head (p : Vec R (d+1)) (F : Rows R d b) (x) :
    mv (graph p F) x (first d) = solve p (mv F x) := by
  have eq (i) : graph p F (first d) i*x i =
      -(p (first d))⁻¹*(dot (tail p) (tr F i)*x i) := mul_assoc _ _ _
  exact (total_congr eq).trans ((mul_total _ (fun i => dot (tail p) (tr F i)*x i)).trans
    (congrArg (fun v => -(p (first d))⁻¹*v) (dot_sum (tail p) (tr F) x).symm))

theorem solve_congr (p : Vec R (d+1)) {x y : Vec R d} (e : ∀ i, x i = y i) :
    solve p x = solve p y :=
  congrArg (fun v => -(p (first d))⁻¹*v) (dot_congr (x:=tail p) (fun _ => rfl) e)

theorem graph_indep (p : Vec R (d+1)) {F : Rows R d b} (h : Independent F) :
    Independent (graph p F) :=
  fun x eq => h x (fun i => eq i.succ)

theorem graph_range {p : Vec R (d+1)} (live : p (first d) ≠ 0)
    (F : Rows R d b) (y : Vec R (d+1)) :
    Range (graph p F) y ↔ dot p y = 0 ∧ Range F (tail y) := by
  constructor
  · rintro ⟨x,h⟩
    have eq (i) : mv F x i = tail y i := h i.succ
    exact ⟨(solve_eq p live y).mpr ((h _).symm.trans ((graph_head p F x).trans (solve_congr p eq))),x,eq⟩
  · rintro ⟨head,x,h⟩
    exact ⟨x,allRows ((graph_head p F x).trans ((solve_congr p h).trans ((solve_eq p live y).mp head).symm)) h⟩

theorem prescribe (p : Vec R (d+1)) (live : p (first d) ≠ 0) (y : Vec R d) (v : R) :
    ∃ w, dot p (cons w y) = v := by
  refine ⟨(p (first d))⁻¹*(v + -(dot (tail p) y)),?_⟩
  rw [dot_cons,← mul_assoc,mul_inv_cancel₀ live,one_mul,add_assoc,neg_add_cancel,add_zero]

section
variable {M : Rows R a (d+1)} {p : Fin a} {f : Nat}

/-! ## Constructive rank-nullity by elimination over any decidable field -/

def residual (M : Rows R a (d+1)) (p : Fin a) : Rows R a d :=
  fun i => tail (erase (M p) (M i))

theorem split_kernel (live : M p (first d) ≠ 0) (x : Vec R (d+1)) :
    Kernel M x ↔ dot (M p) x = 0 ∧ Kernel (residual M p) (tail x) := by
  have e (i) (zero : dot (M p) x = 0) :
      mv (residual M p) (tail x) i = mv M x i := by
    have h : dot (erase (M p) (M i)) x = mv (residual M p) (tail x) i := by
      rw [dot_head,erase_head _ _ live,zero_mul,zero_add]
      rfl
    rw [← h,erase,dot_combine,zero,mul_zero,zero_add]; rfl
  exact ⟨fun h => ⟨h p,fun i => (e i (h p)).trans (h i)⟩,
    fun h i => (e i h.1).symm.trans (h.2 i)⟩

def pivot (live : M p (first d) ≠ 0)
    (A : Resolution (residual M p) f r) : Resolution M f (r+1) where
  dim := by rw [← Nat.add_assoc,A.dim]
  free := graph (M p) A.free
  coord := addRow (M p) (omitFirst A.coord)
  basis := by
    refine ⟨graph_indep _ A.basis.indep,fun x => ?_⟩
    apply Iff.trans (split_kernel live x)
    apply Iff.trans _ (graph_range live A.free x).symm
    exact ⟨fun h => ⟨h.1,(A.basis.span _).mp h.2⟩,fun h => ⟨h.1,(A.basis.span _).mpr h.2⟩⟩
  onto v := by
    obtain ⟨y,hy⟩ := A.onto (tail v)
    obtain ⟨w,hw⟩ := prescribe _ live y (v (first r))
    refine ⟨cons w y,?_⟩
    apply allRows
    · exact hw
    · exact fun i => (dot_tail (A.coord i) (cons w y)).trans (hy i)
  kernel x := by
    apply Iff.trans (split_kernel live x)
    constructor
    · rintro ⟨a,b⟩
      apply allRows
      · exact a
      · exact fun i => (dot_tail (A.coord i) x).trans ((A.kernel _).mp b i)
    · intro h
      exact ⟨h (first r),(A.kernel _).mpr (fun i =>
        (dot_tail (A.coord i) x).symm.trans (h i.succ))⟩

theorem resolve [DecidableEq R] (M : Rows R a d) : ∃ f r, Nonempty (Resolution M f r) := by
  induction d with
  | zero =>
    have basis : Basis (Kernel M) (eye R 0) := by
      refine ⟨fun x _ i => i.elim0,fun x => ?_⟩
      exact ⟨fun _ => ⟨x,fun i => i.elim0⟩,fun _ i => rfl⟩
    exact ⟨0,0,⟨⟨rfl,eye R 0,eye R 0,basis,fun v => ⟨v,fun i => i.elim0⟩,
      fun x => ⟨fun _ i => i.elim0,fun _ i => rfl⟩⟩⟩⟩
  | succ d ih =>
    rcases finite (P:=fun i => M i (first d) ≠ 0) (fun _ => Decidable.em _) with
      ⟨p,h⟩|none
    · obtain ⟨f,r,⟨A⟩⟩ := ih (residual M p)
      exact ⟨_,_,⟨pivot h A⟩⟩
    · obtain ⟨f,r,⟨A⟩⟩ := ih (tails M)
      exact ⟨_,_,⟨free (fun i => Decidable.byContradiction (none i)) A⟩⟩

end

section
variable {M : Mat R d} {f : Nat}

/-! ## The rank change is dimension minus fixed-space dimension -/

def Dimension (P : Vec R d → Prop) (f : Nat) :=
  ∃ F : Rows R d f, Basis P F

def rankChange (M : Mat R d) (r : Nat) :=
  ∃ f, Dimension (FixedBy M) f ∧ d-f = r

theorem fixed_kernel (M : Mat R d) (x : Vec R d) :
    FixedBy M x ↔ Kernel (diff M) x :=
  ⟨fun h i => (mv_diff M x i).trans (sub_zero.mpr (h i)),
    fun h i => sub_zero.mp ((mv_diff M x i).symm.trans (h i))⟩

theorem Resolution.change (A : Resolution (diff M) f r) : Nonempty (Change M r) := by
  obtain ⟨Y,h⟩ := CosetWords.finite_selection _ (fun i => A.onto (unit i))
  have right (i j) : mm A.coord (tr Y) i j = unit i j := (h j i).trans (eye_at j i)
  exact ⟨⟨A.coord,tr Y,row_identity _ _ right,fun x => (fixed_kernel M x).trans (A.kernel x)⟩⟩

theorem Resolution.rank (A : Resolution (diff M) f r) : rankChange M r := by
  refine ⟨f,⟨A.free,A.basis.indep,fun x => (fixed_kernel M x).trans (A.basis.span x)⟩,?_⟩
  have le : f ≤ d := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq A.dim)
  have h : f+(d-f) = f+r := (Nat.add_comm _ _).trans
    ((Nat.sub_add_cancel le).trans A.dim.symm)
  exact Nat.add_left_cancel h

variable [DecidableEq R]

theorem rank_exists (M : Mat R d) : ∃ r, rankChange M r ∧ Nonempty (Change M r) := by
  obtain ⟨_,r,⟨A⟩⟩ := resolve (diff M)
  exact ⟨r,A.rank,A.change⟩

theorem rank_unique (a : rankChange M r) (b : rankChange M s) : r = s := by
  obtain ⟨f,⟨F,hF⟩,h⟩ := a
  obtain ⟨v,⟨K,hK⟩,k⟩ := b
  exact h.symm.trans ((congrArg (fun z => d-z) (hF.unique hK)).trans k)

theorem coordinates (M : Mat R d) (r : Nat) : rankChange M r ↔ Nonempty (Change M r) := by
  obtain ⟨s,rank,⟨A⟩⟩ := rank_exists M
  constructor
  · intro h
    rw [rank_unique h rank]
    exact ⟨A⟩
  · rintro ⟨B⟩
    rw [B.unique A]
    exact rank

end

section
variable [DecidableEq R] {M : Mat R d} {L : Mat R b} {p : Fin n}

/-! ## Ranks of the paired action on invariant subquotients -/

/-- Lemma 3.20. The graph of the quotient map is restricted to its invariant
domain. The conjugating transformation only has to be linear. -/
theorem constituent_rank (lin : Linear (H.act p)) (act : Blocks H g M)
    (S : Section H (conjugate G p g) L)
    (a : rankChange M r) (w : rankChange L s) : s ≤ 2*r := by
  obtain ⟨A⟩ := (coordinates _ _).mp a
  obtain ⟨W⟩ := (coordinates _ _).mp w
  exact conjugate_bound lin act S A W

end

end SWP.Rank
