import SWP.S03GroupWords.Schreier.Quotients
import SWP.S03GroupWords.Classical.Pairing

/-! # Rectangular matrices over the scalar field -/

namespace SWP.Rank
open SWP.PositiveWalk SWP.Pairing
variable {R : Type} [Field R] {a b c d e k l m n p r s t u v : Nat} {G : FinGroup n} {g : Fin n}
  {H : Ambient G R d e}

abbrev Rows (R : Type) (a b : Nat) := Fin a → Vec R b
def mv (M : Rows R a b) (x : Vec R b) : Vec R a := fun i => dot (M i) x
def tr (M : Rows R a b) : Rows R b a := fun i j => M j i
def mm (M : Rows R a b) (N : Rows R b c) : Rows R a c :=
  fun i j => dot (M i) (tr N j)

theorem exchange (f : Fin a → Fin b → R) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction a with
  | zero => exact (total_zero (R:=R) (d:=b)).symm
  | succ k ih =>
    let z : Fin (k+1) := ⟨0,Nat.succ_pos _⟩
    let g := fun i : Fin k => f i.succ
    change total (f z)+total (fun i => total (g i)) =
      total (fun j => f z j+total (fun i => g i j))
    rw [ih g,total_add (f z) (fun j => total (fun i => g i j))]

theorem mv_congr (M : Rows R a b) {x y : Vec R b} (eq : ∀ i, x i = y i) (j) :
    mv M x j = mv M y j := dot_congr (fun _ => rfl) eq

theorem mv_unit (M : Rows R a b) (i j) : mv M (unit i) j = M j i := dot_unit _ _

theorem mv_eye (x : Vec R a) (j) : mv (eye R a) x j = x j := unit_dot _ _

theorem mv_zeros (M : Rows R a b) (i) : mv M (fun _ => 0) i = 0 :=
  (total_congr (f:=fun j => M i j*0) (g:=fun _ => 0) (fun _ => mul_zero _)).trans total_zero

theorem dot_sum (x : Vec R a) (y : Fin b → Vec R a) (w : Vec R b) :
    dot x (fun i => total (fun j => y j i*w j)) = total (fun j => dot x (y j)*w j) := by
  have eq (i) : x i * total (fun j => y j i*w j) =
      total (fun j => (x i*y j i)*w j) := by
    rw [← mul_total]
    exact total_congr (fun _ => (mul_assoc _ _ _).symm)
  exact (total_congr eq).trans ((exchange (fun i j => (x i*y j i)*w j)).trans
    (total_congr (fun j => total_mul (fun i => x i*y j i) _)))

theorem mv_mm (M : Rows R a b) (N : Rows R b c) (x : Vec R c) (i) :
    mv (mm M N) x i = mv M (mv N x) i := (dot_sum (M i) (tr N) x).symm

theorem tr_mm (M : Rows R a b) (N : Rows R b c) (i j) :
    tr (mm M N) i j = mm (tr N) (tr M) i j := dot_comm _ _

/-! ## Coordinatewise differences and linear combinations -/

def sub (x y : Vec R a) := fun i => x i + -(y i)
def diff (M : Mat R d) : Mat R d := fun i => sub (M i) (unit i)
def neg (x : Vec R a) := fun i => -(x i)

theorem sub_zero {x y : R} : x + -y = 0 ↔ x = y := by
  constructor
  · intro e
    exact add_left_cancel ((add_comm (-y) x).trans (e.trans (neg_add_cancel y).symm))
  · intro e
    rw [e,add_neg_cancel]

theorem total_neg (x : Vec R a) : total (fun i => -(x i)) = -(total x) := by
  have h (i) : -(x i) = (-1:R)*x i := by rw [neg_mul,one_mul]
  rw [total_congr h,mul_total,neg_mul,one_mul]

theorem dot_sub (x y z : Vec R a) : dot (sub x y) z = dot x z + -(dot y z) := by
  have h (i) : sub x y i*z i = x i*z i + -(y i*z i) := by
    rw [sub,add_mul,neg_mul]
  exact (total_congr h).trans ((total_add (fun i => x i*z i)
    (fun i => -(y i*z i))).trans (congrArg (fun s => dot x z+s)
      (total_neg (fun i => y i*z i))))

theorem dot_combine (s : R) (x y z : Vec R a) :
    dot (combine s x y) z = s*dot x z+dot y z := by
  have h (i) : combine s x y i*z i = s*(x i*z i)+y i*z i := by
    rw [combine,add_mul,mul_assoc]
  exact (total_congr h).trans ((total_add (fun i => s*(x i*z i)) (fun i => y i*z i)).trans
    (congrArg (fun t => t+dot y z) (mul_total s (fun i => x i*z i))))

theorem mv_linear (M : Rows R a b) (s : R) (x y : Vec R b) (i) :
    mv M (combine s x y) i = s*mv M x i+mv M y i := by
  unfold mv
  rw [dot_comm,dot_combine,dot_comm x,dot_comm y]

theorem mv_sub (M : Rows R a b) (x y : Vec R b) (i) :
    mv M (sub x y) i = mv M x i + -(mv M y i) := by
  unfold mv
  rw [dot_comm,dot_sub,dot_comm x,dot_comm y]

theorem mv_neg (M : Rows R a b) (x : Vec R b) (i) :
    mv M (neg x) i = -(mv M x i) := by
  unfold mv dot neg
  rw [total_congr (f:=fun j => M i j*(-x j)) (g:=fun j => -(M i j*x j))
    (fun _ => mul_neg _ _),total_neg (fun j => M i j*x j)]

theorem mv_diff (M : Mat R d) (x : Vec R d) (i) :
    mv (diff M) x i = mv M x i + -(x i) := by
  unfold mv diff
  rw [dot_sub,unit_dot]

theorem mv_tr_diff (M : Mat R d) (x : Vec R d) (i) :
    mv (tr (diff M)) x i = mv (tr M) x i + -(x i) := by
  apply Eq.trans _ (mv_diff (tr M) x i)
  exact dot_congr (fun j => by unfold tr diff sub; rw [show unit (R:=R) j i = unit i j from eye_at j i]) (fun _ => rfl)

/-! ## Removing one variable and one equation -/

def first (a : Nat) : Fin (a+1) := ⟨0,Nat.succ_pos _⟩
def tail (x : Vec R (a+1)) : Vec R a := fun i => x i.succ

def cons (s : R) (x : Vec R a) : Vec R (a+1)
  | ⟨0,_⟩ => s
  | ⟨i+1,h⟩ => x ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem dot_cons (x : Vec R (a+1)) (s : R) (y : Vec R a) :
    dot x (cons s y) = x (first a)*s + dot (tail x) y := rfl

def skip (p : Fin (a+1)) (i : Fin a) :=
  if i.succ = p then first a else i.succ

theorem skip_all {p j : Fin (a+1)} (ne : j ≠ p) : ∃ i, skip p i = j := by
  match j with
  | ⟨0,_⟩ =>
    match p with
    | ⟨0,_⟩ => exact (ne rfl).elim
    | ⟨u+1,h⟩ =>
      let i : Fin a := ⟨u,Nat.lt_of_succ_lt_succ h⟩
      exact ⟨i,ite_eq_left rfl⟩
  | ⟨u+1,h⟩ => exact ⟨⟨u,Nat.lt_of_succ_lt_succ h⟩,ite_eq_right ne⟩

def erase (x y : Vec R (a+1)) : Vec R (a+1) :=
  combine (-(y (first a)*(x (first a))⁻¹)) x y

theorem erase_head (x y : Vec R (a+1)) (ne : x (first a) ≠ 0) :
    erase x y (first a) = 0 := by
  rw [erase,combine,add_comm,clear_scalar _ _ ne]

theorem solve_one (x : Vec R (a+1)) (ne : x (first a) ≠ 0) (y : Vec R a) :
    ∃ s, dot x (cons s y) = 0 := by
  refine ⟨(x (first a))⁻¹ * (-(dot (tail x) y)),?_⟩
  rw [dot_cons,← mul_assoc,mul_inv_cancel₀ ne,one_mul,neg_add_cancel]

theorem solve_other (x y : Vec R (a+1)) (ne : x (first a) ≠ 0)
    (s : R) (w : Vec R a) (e : dot x (cons s w) = 0)
    (h : dot (tail (erase x y)) w = 0) : dot y (cons s w) = 0 := by
  have eq : dot (erase x y) (cons s w) = 0 := by
    rw [dot_cons,erase_head _ _ ne,zero_mul,zero_add,h]
  rwa [erase,dot_combine,e,mul_zero,zero_add] at eq

theorem finite {P : Fin a → Prop} (dec : ∀ i, P i ∨ ¬P i) :
    (∃ i, P i) ∨ ∀ i, ¬P i := by
  induction a with
  | zero => exact .inr (fun i => i.elim0)
  | succ k ih =>
    rcases dec (first k) with h|h
    · exact .inl ⟨_,h⟩
    rcases ih (P:=fun i => P i.succ) (fun i => dec _) with ⟨i,u⟩|u
    · exact .inl ⟨i.succ,u⟩
    · right
      intro i
      match i with
      | ⟨0,_⟩ => exact h
      | ⟨j+1,b⟩ => exact u ⟨j,Nat.lt_of_succ_lt_succ b⟩

section

/-! ## Independent columns have cardinality at most the row count -/

def Independent (M : Rows R a b) :=
  ∀ x : Vec R b, (∀ i, mv M x i = 0) → ∀ i, x i = 0

variable [DecidableEq R]

theorem null_vector (M : Rows R a b) (lt : a < b) :
    ∃ x : Vec R b, (∀ i, mv M x i = 0) ∧ ∃ j, x j ≠ 0 := by
  induction a generalizing b with
  | zero =>
    let i : Fin b := ⟨0,lt⟩
    exact ⟨unit i,fun j => j.elim0,i,fun h => zero_ne_one (h.symm.trans (unit_eq _))⟩
  | succ n ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ m =>
      rcases finite (P:=fun i => M i (first m) ≠ 0) (fun _ => Decidable.em _) with
        ⟨p,ne⟩|no
      · let L : Rows R n m := fun j => tail (erase (M p) (M (skip p j)))
        obtain ⟨w,ok,i,live⟩ := ih L (Nat.lt_of_succ_lt_succ lt)
        obtain ⟨s,eq⟩ := solve_one (M p) ne w
        refine ⟨cons s w,?_,i.succ,live⟩
        intro j
        by_cases e : j = p
        · rw [e]; exact eq
        · obtain ⟨k,rfl⟩ := skip_all e
          exact solve_other _ _ ne s w eq (ok k)
      · refine ⟨unit (first m),?_,first m,fun h => zero_ne_one (h.symm.trans (unit_eq _))⟩
        intro i
        rw [mv_unit]
        exact Decidable.byContradiction (no i)

theorem Independent.bound {M : Rows R a b} (h : Independent M) : b ≤ a := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,zero,i,ne⟩ := null_vector M lt
  exact ne (h x zero i)

end

section

/-! ## Fixed-space codimension in adapted coordinates -/

def FixedBy (M : Mat R d) (x : Vec R d) := ∀ i, mv M x i = x i

/- Quotient coordinates for the kernel of M-I. -/
set_option genInjectivity false in
structure Change (M : Mat R d) (r : Nat) where
  coord : Rows R r d
  lift : Rows R d r
  section_eq : ∀ x i, mv coord (mv lift x) i = x i
  kernel : ∀ x, FixedBy M x ↔ ∀ i, mv coord x i = 0

/- The first f coordinates in an adapted basis span precisely the fixed space.
The change in rank is consequently d-f. -/

variable {M : Mat R d}

theorem row_identity (C : Rows R r d) (Y : Rows R d r)
    (right : ∀ i j, mm C Y i j = unit i j) (x) (i) :
    mv C (mv Y x) i = x i := by
  rw [← mv_mm]
  exact (dot_congr (right i) (fun _ => rfl)).trans (unit_dot x i)

end

section
variable {M : Mat R d} (A : Change M r)

/-! ## Factoring the change through fixed-space quotient coordinates -/

theorem Change.remainder (x : Vec R d) :
    FixedBy M (sub x (mv A.lift (mv A.coord x))) := by
  apply (A.kernel _).mpr
  intro i
  rw [mv_sub,A.section_eq,add_neg_cancel]

include A in
theorem Change.compare [DecidableEq R] (B : Change M s) : r ≤ s := by
  apply Independent.bound (M:=mm B.coord A.lift)
  intro x h i
  have fixed : FixedBy M (mv A.lift x) := (B.kernel _).mpr (fun j =>
    (mv_mm _ _ _ _).symm.trans (h j))
  exact (A.section_eq x i).symm.trans ((A.kernel _).mp fixed i)

include A in
theorem Change.unique [DecidableEq R] (B : Change M s) : r = s :=
  Nat.le_antisymm (A.compare B) (B.compare A)

def Change.out := mm (diff M) A.lift

theorem Change.value (x : Vec R d) (i) :
    mv (diff M) x i = mv A.out (mv A.coord x) i := by
  let y := mv A.lift (mv A.coord x)
  have h : mv (diff M) (sub x y) i = 0 := by
    rw [mv_diff,(A.remainder x) i,add_neg_cancel]
  rw [mv_sub] at h
  exact (sub_zero.mp h).trans (mv_mm _ _ _ _).symm

theorem Change.factor (i j) : diff M i j = mm A.out A.coord i j :=
  (mv_unit (diff M) j i).symm.trans ((A.value (unit j) i).trans
    ((mv_mm A.out A.coord _ i).symm.trans (mv_unit _ j i)))

theorem Change.dual (x : Vec R d) (i) :
    mv (tr (diff M)) x i = mv (tr A.coord) (mv (tr A.out) x) i :=
  (dot_congr (fun j => (A.factor j i).trans (tr_mm A.out A.coord i j))
    (fun _ => rfl)).trans (mv_mm _ _ _ _)

theorem Change.first {g : Fin n} (act : Blocks H g M) (u : Space R d e) (i) :
    (H.act g u).x i + -(u.x i) = mv A.out (mv A.coord u.x) i := by
  rw [act.first,← A.value,mv_diff]
  rfl

theorem Change.second {g : Fin n} (act : Blocks H g M) (u : Space R d e) (i) :
    (H.act g u).y i + -(u.y i) =
      mv (tr A.coord) (neg (mv (tr A.out) (H.act g u).y)) i := by
  have eq : mv (tr M) (H.act g u).y i = u.y i := act.second _ _
  rw [mv_neg,← A.dual,mv_tr_diff,eq]
  apply add_left_cancel (a:=u.y i + -((H.act g u).y i))
  rw [add_neg_cancel,add_assoc,← add_assoc (-_),neg_add_cancel,zero_add,add_neg_cancel]

end

section

/-! ## Invariant subquotients as equivariant linear relations -/

def zeros (R : Type) [Field R] (a : Nat) : Vec R a := fun _ => 0

def origin (R : Type) [Field R] (d e : Nat) : Space R d e :=
  ⟨zeros R d,zeros R d,zeros R e⟩

/- The graph of a linear map on its invariant domain. The kernel is the
lower subspace of the subquotient. No choice of an invariant complement
is needed, including in positive characteristic. -/
set_option genInjectivity false in
structure Section (H : Ambient G R d e) (g : Fin n) (L : Mat R b) where
  rel : Space R d e → Vec R b → Prop
  onto : ∀ x, ∃ u, rel u x
  respect : ∀ {u v x}, Same u v → rel u x → rel v x
  single : ∀ {u x y}, rel u x → rel u y → ∀ j, x j = y j
  zero : rel (origin R d e) (zeros R b)
  add : ∀ {u v x y} s, rel u x → rel v y → rel (mix s u v) (combine s x y)
  equiv : ∀ {u x}, rel u x → rel (H.act g u) (mv L x)

variable {L : Mat R b} {T : Space R d e → Space R d e}

theorem mix_congr (s : R) {x y a b : Space R d e} (h : Same x a) (k : Same y b) :
    Same (mix s x y) (mix s a b) := by
  have p {m} {v w x y : Vec R m} (l : ∀ i, v i = x i) (r : ∀ i, w i = y i) (i) :
      combine s v w i = combine s x y i := by rw [combine,combine,l,r]
  exact ⟨p h.x k.x,p h.y k.y,p h.rest k.rest⟩

theorem zero_mix (x : Space R d e) : Same (mix (-1) x x) (origin R d e) := by
  have p {a} (y : Vec R a) (i) : combine (-1) y y i = 0 := by
    rw [combine,neg_mul,one_mul,neg_add_cancel]
  exact ⟨p _,p _,p _⟩

theorem zero_linear (lin : Linear T) : Same (origin R d e) (T (origin R d e)) := by
  let v := origin R d e
  exact ((lin.1 _ _ (zero_mix v)).symm.trans
    ((lin.2 (-1) v v).trans (zero_mix (T v)))).symm

omit [Field R] in
theorem conjugate_act (H : Ambient G R d e) (p g : Fin n) (v) :
    Same (H.act (conjugate G p g) (H.act p v)) (H.act p (H.act g v)) := by
  have h := (H.mul (conjugate G p g) p v).symm
  rw [conjugate,G.mul_assoc _ (G.inv p) p,G.inv_mul,G.mul_one] at h
  exact h.trans (H.mul p g v)

def pull {p : Fin n} (lin : Linear (H.act p))
    (S : Section H (conjugate G p g) L) : Section H g L where
  rel u x := S.rel (H.act p u) x
  onto x := by
    obtain ⟨u,h⟩ := S.onto x
    have a := H.mul p (G.inv p) u
    rw [G.mul_inv] at a
    exact ⟨H.act (G.inv p) u,S.respect ((H.one u).symm.trans a) h⟩
  respect e h := S.respect (lin.1 _ _ e) h
  single a b := S.single a b
  zero := S.respect (zero_linear lin) S.zero
  add s a b := S.respect (lin.2 s _ _).symm (S.add s a b)
  equiv h := S.respect (conjugate_act _ _ _ _) (S.equiv h)

end

section

/-! ## Linear combinations and their projections to the subquotient -/

def weighted (x : Fin a → Vec R b) (w : Vec R a) : Vec R b :=
  fun i => dot w (tr x i)

theorem weighted_mv (x : Fin a → Vec R b) (w : Vec R a) (i) :
    weighted x w i = mv (tr x) w i := dot_comm _ _

theorem weighted_congr {x y : Fin a → Vec R b} (eq : ∀ i j, x i j = y i j)
    (w : Vec R a) (j) : weighted x w j = weighted y w j :=
  dot_congr (fun _ => rfl) (fun i => eq i j)

theorem distribute (M : Rows R b c) (x : Fin a → Vec R c) (w : Vec R a) (i) :
    mv M (weighted x w) i = weighted (fun j => mv M (x j)) w i := by
  rw [mv_congr M (weighted_mv x w),← mv_mm,weighted_mv]
  exact dot_congr (fun _ => rfl) (fun _ => rfl)

def allSpace (x : Fin a → Space R d e) (w : Vec R a) : Space R d e :=
  ⟨weighted (fun j => (x j).x) w,weighted (fun j => (x j).y) w,weighted (fun j => (x j).rest) w⟩

variable {L : Mat R b}

theorem Section.sum (S : Section H g L) {x : Fin a → Space R d e} {y : Fin a → Vec R b}
    (rel : ∀ i, S.rel (x i) (y i)) (w : Vec R a) :
    S.rel (allSpace x w) (weighted y w) := by
  induction a with
  | zero => exact S.zero
  | succ k ih =>
    exact S.add (w (first k)) (rel (first k))
      (ih (x:=fun i => x i.succ) (y:=fun i => y i.succ) (fun i => rel i.succ) (tail w))

theorem Section.fixed (S : Section H g L) {x : Fin a → Space R d e} {y : Fin a → Vec R b}
    (rel : ∀ i, S.rel (x i) (y i)) {w : Vec R a}
    (eq : Same (allSpace (fun i => H.act g (x i)) w) (allSpace x w)) :
    FixedBy L (weighted y w) := by
  have q := S.sum (fun i => S.equiv (rel i)) w
  intro i
  exact (distribute _ _ _ _).trans (S.single (S.respect eq q) (S.sum rel w) i)

theorem weighted_sub (x y : Fin a → Vec R b) (w : Vec R a) (i) :
    weighted (fun j => sub (x j) (y j)) w i = weighted x w i + -(weighted y w i) := by
  rw [weighted_mv,weighted_mv,weighted_mv]
  exact dot_sub (tr x i) (tr y i) w

theorem through {x y : Fin a → Vec R b} {z : Fin a → Vec R r} {U : Rows R b r}
    (eq : ∀ i j, x i j + -(y i j) = mv U (z i) j)
    {w : Vec R a} (zero : ∀ i, mv (tr z) w i = 0) (j) :
    weighted x w j = weighted y w j := by
  apply sub_zero.mp
  rw [← weighted_sub,weighted_congr (x:=fun i => sub (x i) (y i))
    (y:=fun i => mv U (z i)) eq,← distribute]
  exact (mv_congr U (fun i => (weighted_mv _ _ i).trans (zero i)) _).trans (mv_zeros U j)

end

/-! ## Combining two rank bounds in disjoint sets of rows -/

def top (b : Nat) (i : Fin a) : Fin (a+b) :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

def bottom (a : Nat) (i : Fin b) : Fin (a+b) :=
  ⟨a+i.val,Nat.add_lt_add_left i.isLt a⟩

theorem offset_lt (i : Fin (a+b)) (h : a ≤ i.val) : i.val-a < b := by
  apply Nat.lt_of_not_ge
  intro no
  have le := Nat.add_le_add_right no a
  rw [Nat.sub_add_cancel h,Nat.add_comm b] at le
  exact Nat.not_le_of_lt i.isLt le

def stack (M : Rows R a c) (N : Rows R b c) : Rows R (a+b) c := fun i =>
  if h : i.val < a then M ⟨i.val,h⟩ else N ⟨i.val-a,offset_lt i (Nat.le_of_not_gt h)⟩

omit [Field R] in
theorem stack_top (M : Rows R a c) (N : Rows R b c) (i) : stack M N (top b i) = M i :=
  dite_eq_left i.isLt

omit [Field R] in
theorem stack_bottom (M : Rows R a c) (N : Rows R b c) (i) :
    stack M N (bottom a i) = N i := by
  have h : ¬(bottom a i).val < a := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  rw [stack,dite_eq_right h]
  apply congrArg N
  apply Fin.ext
  change a+i.val-a = i.val
  have eq : a+(a+i.val-a) = a+i.val := (Nat.add_comm _ _).trans
    (Nat.sub_add_cancel (Nat.le_add_right _ _))
  exact Nat.add_left_cancel eq

theorem combined [DecidableEq R] (M : Rows R a c) (N : Rows R b c)
    (inj : ∀ w, (∀ i, mv M w i = 0) → (∀ i, mv N w i = 0) → ∀ i, w i = 0) : c ≤ a+b := by
  apply Independent.bound (M:=stack M N)
  intro w zero
  apply inj w
  · exact fun i => by have e := zero (top b i); rwa [mv,stack_top] at e
  · exact fun i => by have e := zero (bottom a i); rwa [mv,stack_bottom] at e

section
variable {M : Mat R d} {L : Mat R b}

/-! ## Rank change on a subquotient of the paired action -/

def primary (A : Change M r) (x : Space R d e) := mv A.coord x.x
def secondary (A : Change M r) (H : Ambient G R d e) (g : Fin n) (x : Space R d e) :=
  neg (mv (tr A.out) (H.act g x).y)

theorem unchanged (act : Blocks H g M) (A : Change M r) (x : Fin s → Space R d e)
    (w : Vec R s) (first_zero : ∀ i, mv (tr (fun j => primary A (x j))) w i = 0)
    (second_zero : ∀ i, mv (tr (fun j => secondary A H g (x j))) w i = 0) :
    Same (allSpace (fun i => H.act g (x i)) w) (allSpace x w) := by
  refine ⟨?_,?_,?_⟩
  · exact through (x:=fun i => (H.act g (x i)).x) (y:=fun i => (x i).x)
      (U:=A.out) (fun i => A.first act (x i)) first_zero
  · exact through (x:=fun i => (H.act g (x i)).y) (y:=fun i => (x i).y)
      (U:=tr A.coord) (fun i => A.second act (x i)) second_zero
  · exact weighted_congr (x:=fun i => (H.act g (x i)).rest) (y:=fun i => (x i).rest)
      (fun i => act.rest (x i)) w

theorem section_bound [DecidableEq R] (act : Blocks H g M) (S : Section H g L)
    (A : Change M r) (W : Change L s) : s ≤ 2*r := by
  obtain ⟨x,rel⟩ := CosetWords.finite_selection _ (fun i => S.onto (tr W.lift i))
  rw [Nat.two_mul]
  apply combined (tr (fun i => primary A (x i))) (tr (fun i => secondary A H g (x i)))
  intro w y z
  have eq := unchanged act A x w y z
  have fixed := S.fixed (y:=tr W.lift) rel eq
  have zero := (W.kernel _).mp fixed
  intro i
  exact (W.section_eq w i).symm.trans
    ((mv_congr W.coord (fun j => (weighted_mv (tr W.lift) w j).symm) i).trans (zero i))

theorem conjugate_bound [DecidableEq R] {p : Fin n} (lin : Linear (H.act p))
    (act : Blocks H g M) (S : Section H (conjugate G p g) L)
    (A : Change M r) (W : Change L s) : s ≤ 2*r :=
  section_bound act (pull lin S) A W

end

end SWP.Rank
