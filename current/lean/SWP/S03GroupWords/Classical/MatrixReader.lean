import SWP.S03GroupWords.Classical.MatrixReaderSpan

/-! # Fixed coefficients for recovering a column of matrix units -/

namespace SWP.MatrixReader
open SWP.Pairing
open SWP.Rank (Rows tr mv mm zeros Independent)
open SWP.Restriction (Commute HasEigen Irreducible)
open SWP.CosetWords (Whole)
variable {a b c d e f h i j k l m n p q r s t u v w : Nat} {R : Type} [Field R] {A B C D : Mat R r}
  {X : Fin a → Mat R r} {x z : Vec R r}

section
variable {E : Type} [Field E] {ι : R → E} {L : Index r} {F : Rows R b d} {W : Fin d → List (Fin a)}

def weighted (M : Fin d → Mat R r) (z : Vec R d) : Mat R r :=
  fun i j => total (fun t => M t i j * z t)

theorem coefficients [DecidableEq R] {W : Fin (r*r) → List (Fin a)}
    (ind : Independent (Frame L X W)) (A : Mat R r) :
    ∃ z, Same (weighted (fun j => word X (W j)) z) A := by
  have v : Rank.Range (Frame L X W) (L.vec A) := by
    apply Restriction.range_closed ind
    intro no
    exact Nat.not_succ_le_self _ (Restriction.extend_indep ind no).bound
  obtain ⟨z,e⟩ := v
  refine ⟨z,?_⟩
  intro i j
  rw [← L.at A i j,← e]
  apply total_congr
  intro t
  exact congrArg (fun x => x * z t) (L.at (word X (W t)) i j).symm

set_option genInjectivity false in
structure Plan (X : Fin a → Mat R r) (j : Fin r) where
  products : Fin (r*r) → List (Fin a)
  length : ∀ l, (products l).length ≤ r*r
  coeff : Fin r → Vec R (r*r)
  units : ∀ i, Same (weighted (fun t => word X (products t)) (coeff i)) (matrixUnit R i j)

theorem plan [DecidableEq R] [DecidableEq E] (f : SimultaneousLinear.Embedding ι)
    (abs : Absolute (fun i => cast ι (X i))) (j : Fin r) : Nonempty (Plan X j) := by
  obtain ⟨L⟩ := numbered r
  obtain ⟨W,ind,sz⟩ := basis f abs L (Nat.le_refl _)
  obtain ⟨z,e⟩ := CosetWords.finite_selection _ (fun i => coefficients ind (matrixUnit R i j))
  exact ⟨⟨W,sz,z,e⟩⟩

omit [Field R] in
theorem Same.refl (A : Mat R r) : Same A A := fun _ _ => rfl

omit [Field R] in
theorem Same.symm (h : Same A B) : Same B A := fun i j => (h i j).symm

omit [Field R] in
theorem Same.trans (h : Same A B) (k : Same B C) : Same A C := fun i j => (h i j).trans (k i j)

theorem weighted_right (M : Fin d → Mat R r) (z : Vec R d) (A : Mat R r) :
    Same (mm A (weighted M z)) (weighted (fun i => mm A (M i)) z) :=
  fun i j => Rank.dot_sum (A i) (fun t => tr (M t) j) z

theorem weighted_left (M : Fin d → Mat R r) (z : Vec R d) (A : Mat R r) :
    Same (mm (weighted M z) A) (weighted (fun i => mm (M i) A) z) := by
  intro i j
  rw [mm,dot_comm]
  exact (Rank.dot_sum (tr A j) (fun t => M t i) z).trans
    (total_congr (fun t => congrArg (fun x => x*z t) (dot_comm _ _)))

theorem weighted_same {M N : Fin d → Mat R r} (h : ∀ i, Same (M i) (N i)) (z : Vec R d) :
    Same (weighted M z) (weighted N z) :=
  fun i j => total_congr (fun t => congrArg (fun x => x*z t) (h t i j))

end

section
variable {Y : Fin a → Mat R r} {g h' : Mat R r} {j' : Fin r}

/-! ## Conjugated matrix units and their common scalar factors -/

structure Inverse (g h : Mat R r) : Prop where
  left : Same (mm h g) (eye R r)
  right : Same (mm g h) (eye R r)

def Intertwines (g A B : Mat R r) := Same (mm B g) (mm g A)

def Data (g h : Mat R r) (X Y : Fin a → Mat R r) :=
  ∀ i, Same (Y i) (mm (mm g (X i)) h)

theorem Data.letter (p : Data g h' X Y) (inv : Inverse g h') (i) :
    Intertwines g (X i) (Y i) := by
  exact (same_mul (p i) (Same.refl g)).trans ((mm_assoc _ _ _).trans
    ((same_mul (Same.refl _) inv.left).trans (mm_right _)))

theorem Intertwines.mul (p : Intertwines g A B) (q : Intertwines g C D) :
    Intertwines g (mm A C) (mm B D) :=
  (mm_assoc _ _ _).trans ((same_mul (Same.refl _) q).trans ((mm_assoc _ _ _).symm.trans
    ((same_mul p (Same.refl _)).trans (mm_assoc _ _ _))))

theorem intertwine_word (p : ∀ i, Intertwines g (X i) (Y i)) (l) :
    Intertwines g (word X l) (word Y l) := by
  induction l with
  | nil => exact (mm_left g).trans (mm_right g).symm
  | cons i l ih => exact (p i).mul ih

theorem intertwine_sum {M N : Fin d → Mat R r} (p : ∀ i, Intertwines g (M i) (N i))
    (z : Vec R d) : Intertwines g (weighted M z) (weighted N z) :=
  (weighted_left _ _ _).trans ((weighted_same p z).trans (weighted_right _ _ _).symm)

def Plan.images (P : Plan X j') (Y : Fin a → Mat R r) (i) :=
  weighted (fun t => word Y (P.products t)) (P.coeff i)

theorem Plan.form (P : Plan X j') (p : Data g h' X Y) (inv : Inverse g h') (i) :
    Same (P.images Y i) (mm (mm g (matrixUnit R i j')) h') := by
  have e := intertwine_sum
    (fun t => intertwine_word (p.letter inv) (P.products t)) (P.coeff i)
  have a : Same (mm (P.images Y i) g) (mm g (matrixUnit R i j')) :=
    Same.trans e (same_mul (Same.refl _) (P.units i))
  exact (mm_right _).symm.trans ((same_mul (Same.refl _) inv.right.symm).trans
    ((mm_assoc _ _ _).symm.trans (same_mul a (Same.refl _))))

/-- At any fixed column t all the matrices give the same multiplier.
Consequently one live column of the pivot unit suffices for the whole output. -/
theorem Plan.entry (P : Plan X j') (p : Data g h' X Y) (inv : Inverse g h') (i l t) :
    P.images Y i l t = h' j' t * g l i := by
  apply (P.form p inv i l t).trans
  change mv (mm g (matrixUnit R i j')) (tr h' t) l = _
  rw [Rank.mv_mm]
  have e (k) : mv (matrixUnit R i j') (tr h' t) k =
      combine (h' j' t) (unit i) (zeros R r) k := by
    rw [unit_eval,combine,zeros,add_zero,mul_comm]
    rfl
  rw [Rank.mv_congr _ e,Rank.mv_linear,Rank.mv_unit,show mv g (zeros R r) l = 0 from Rank.mv_zeros g l,add_zero]

end

section
variable {Y : Fin a → Mat R r} {g h' : Mat R r} {j' : Fin r}

/-! ## Selecting a diagonal entry and recovering a scalar multiple -/

def First (P : Fin r → Prop) (t : Fin r) :=
  P t ∧ ∀ u : Fin r, u.val < t.val → ¬P u

instance firstDec (P : Fin r → Prop) [DecidablePred P] : DecidablePred (First P) :=
  fun _ => by unfold First; infer_instance

theorem least {P : Fin r → Prop} [DecidablePred P] {i} (ok : P i) :
    ∃ t, First P t := by
  suffices step : ∀ d, ∀ i : Fin r, i.val < d → P i → ∃ t, First P t from step _ i i.isLt ok
  intro d
  induction d with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ d ih =>
    intro t lt ht
    rcases Counting.casesOf (fun u : Fin r => u.val < t.val ∧ P u) with ⟨u,e,h⟩|no
    · exact ih u (Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ lt)) h
    exact ⟨t,ht,fun u e h => no u ⟨e,h⟩⟩

theorem First.unique {P : Fin r → Prop} {i j} (p : First P i) (q : First P j) :
    i = j := by
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact (q.2 _ lt p.1).elim
  · exact Fin.ext eq
  exact (p.2 _ gt q.1).elim

def Plan.pivot (P : Plan X j') (Y : Fin a → Mat R r) (t : Fin r) :=
  P.images Y j' t t ≠ 0

variable [DecidableEq R]

instance pivotDec (P : Plan X j') (Y : Fin a → Mat R r) : DecidablePred (P.pivot Y) :=
  fun _ => by unfold Plan.pivot; infer_instance

theorem Plan.exists_pivot (P : Plan X j') (p : Data g h' X Y) (inv : Inverse g h') :
    ∃ t, First (P.pivot Y) t := by
  have e : total (fun t => h' j' t * g t j') ≠ 0 :=
    fun no => zero_ne_one (no.symm.trans ((inv.left j' j').trans (unit_eq _)))
  obtain ⟨t,ne⟩ := total_nonzero e
  exact least (P:=P.pivot Y) (i:=t) (fun z => ne ((P.entry p inv _ _ _).symm.trans z))

def Plan.result (P : Plan X j') (Y : Fin a → Mat R r) : Mat R r :=
  fun l i => total (fun t => if First (P.pivot Y) t then P.images Y i l t else 0)

theorem Plan.select (P : Plan X j') {t} (ok : First (P.pivot Y) t) (l i) :
    P.result Y l i = P.images Y i l t := by
  rw [Plan.result,total_one t,ite_eq_left ok]
  exact fun u ne => ite_eq_right (fun h => ne (First.unique h ok))

theorem Plan.recover (P : Plan X j') (p : Data g h' X Y) (inv : Inverse g h') :
    ∃ z : R, z ≠ 0 ∧ ∀ i j, P.result Y i j = z * g i j := by
  obtain ⟨t,h⟩ := P.exists_pivot p inv
  refine ⟨h' j' t,?_,fun i j => (P.select h i j).trans (P.entry p inv _ _ _)⟩
  intro no
  apply h.1
  rw [P.entry p inv,no,zero_mul]

end

section
open SWP.CosetReader (Signal Wire Value Lookup Cover level)
variable {Ω ι α β : Type} {I : Ω → ι → Bool} {F H : Ω → R} {M N : Ω → Mat R r}
  {Y : Ω → Fin a → Mat R r} {j' : Fin r}

/-! ## Binary field operations and balanced scalar sums -/

def serial : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => Rank.first n :: (serial n).map Fin.succ

theorem serial_length (n : Nat) : (serial n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [serial,List.length_cons,List.length_map,ih]

def sum (f : α → R) : List α → R
  | [] => 0
  | i::l => f i + sum f l

theorem sum_map (f : β → R) (g : α → β) (l : List α) :
    sum f (l.map g) = sum (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change f (g i) + sum f (l.map g) = f (g i) + _
    rw [ih]

theorem sum_append (f : α → R) (l s) : sum f (l++s) = sum f l + sum f s := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons i l ih =>
    change f i + sum f (l++s) = f i + sum f l + sum f s
    rw [ih,add_assoc]

theorem as_sum (f : Vec R n) : sum f (serial n) = total f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [serial,sum,sum_map,ih]; rfl

set_option genInjectivity false in
structure FieldAlphabet (R : Type) (k : Nat) where
  q : Nat
  le : q ≤ 2^k
  enum : Fin q → R
  onto : ∀ z, ∃ i, enum i = z

variable [DecidableEq R]

omit [Field R] [DecidableEq R] in
theorem FieldAlphabet.cover (K : FieldAlphabet R k) (f : Ω → R) : Cover K.q f :=
  ⟨K.enum,fun _x => K.onto _⟩

omit [Field R] in
theorem FieldAlphabet.gate (K : FieldAlphabet R k) (p : Value I h F) (q : Value I h H) (op : R → R → R) :
    Value I (h+level k) (fun x => op (F x) (H x)) := by
  have r := (p.binary q (K.cover _) (K.cover _) K.le K.le op).value
  rwa [Nat.add_assoc h,Nat.add_assoc h,Nat.add_assoc h] at r

theorem FieldAlphabet.total_gate (K : FieldAlphabet R k) {f : Ω → Vec R n}
    (p : ∀ i, Value I h (fun x => f x i)) (fit : n ≤ 2^u) :
    Value I (h+u*level k) (fun x => total (f x)) := by
  have le : (serial n).length ≤ 2^u := by rw [serial_length]; exact fit
  have all : Value I (h+u*level k) (fun x => sum (f x) (serial n)) := by
    apply CosetReader.balanced (Ready:=fun l t => Value I t (fun x => sum (f x) l))
      _ _ _ (serial n) le
    · exact Value.const I _ 0
    · exact fun i => (p i).congr (fun _x => (add_zero _).symm)
    intro l s t a b
    exact (K.gate a b (·+·)).congr (fun _x => (sum_append _ _ _).symm)
  exact all.congr (fun _x => as_sum _)

end

section
open SWP.CosetReader (Signal Wire Value Lookup Cover level)
variable {Ω ι α β : Type} {I : Ω → ι → Bool} {F H : Ω → R} {M N : Ω → Mat R r}
  {Y : Ω → Fin a → Mat R r} {j' : Fin r}

/-! ## Balanced evaluation of matrix products and linear combinations -/

theorem word_append (X : Fin a → Mat R r) (l s) :
    Same (word X (l++s)) (mm (word X l) (word X s)) := by
  induction l with
  | nil => exact (mm_left _).symm
  | cons i l ih =>
    exact (same_mul (Same.refl (X i)) ih).trans (mm_assoc _ _ _).symm

def step (k u : Nat) := level k + u*level k
def productDepth (h k u : Nat) := h+(u+u)*step k u
def imageDepth (h k u : Nat) := productDepth h k u + level k + (u+u)*level k

omit [Field R] in
theorem equal_signal (p : Signal I h M) (e : ∀ x, Same (M x) (N x)) :
    Signal I h N := fun i j => (p i j).congr (fun x => e x i j)

variable [DecidableEq R]

theorem FieldAlphabet.matrix (K : FieldAlphabet R k) (fit : r ≤ 2^u)
    (p : Signal I h M) (q : Signal I h N) :
    Signal I (h+step k u) (fun x => mm (M x) (N x)) := by
  intro i j
  rw [step,← Nat.add_assoc]
  exact K.total_gate (f:=fun x t => M x i t * N x t j)
    (fun t => K.gate (p i t) (q t j) (·*·)) fit

theorem square (fit : r ≤ 2^u) : r*r ≤ 2^(u+u) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul fit fit

theorem FieldAlphabet.evaluate (K : FieldAlphabet R k) (fit : r ≤ 2^u)
    (read : ∀ i, Signal I h (fun x => Y x i)) (l : List (Fin a)) (le : l.length ≤ r*r) :
    Signal I (productDepth h k u) (fun x => word (Y x) l) := by
  apply CosetReader.balanced (Ready:=fun l t => Signal I t (fun x => word (Y x) l))
    _ _ _ l (Nat.le_trans le (square fit))
  · exact fun i j => Value.const _ _ _
  · exact fun i => equal_signal (read i) (fun x => (mm_right _).symm)
  intro l s t p q
  exact equal_signal (K.matrix fit p q) (fun x => (word_append _ _ _).symm)

theorem Plan.compute (P : Plan X j') (K : FieldAlphabet R k) (fit : r ≤ 2^u)
    (read : ∀ i, Signal I h (fun x => Y x i)) (i) :
    Signal I (imageDepth h k u) (fun x => P.images (Y x) i) := by
  intro j l
  apply K.total_gate (f:=fun x t => word (Y x) (P.products t) j l * P.coeff i t) _ (square fit)
  intro t
  exact K.gate (K.evaluate fit read _ (P.length t) j l) (Value.const _ _ _) (·*·)

end

section
open SWP.CosetReader (Signal Wire Value Lookup Cover level)
variable {Ω ι α β : Type} {I : Ω → ι → Bool} {F H : Ω → R} {M N : Ω → Mat R r}
  {Y : Ω → Fin a → Mat R r} {j' : Fin r}

/-! ## Parallel selection of a common live pivot -/

def firstDepth (h u : Nat) := h+1+u+1
def selectDepth (h u : Nat) := firstDepth h u+1+u

theorem first_wire {p : Ω → Fin r → Prop} (fit : r ≤ 2^u)
    (read : ∀ i, Wire I h (fun x => p x i)) (t) :
    Wire I (firstDepth h u) (fun x => First (p x) t) := by
  have lower (j : Fin r) : Wire I (h+1) (fun x => j.val < t.val → ¬p x j) := by
    by_cases lt : j.val < t.val
    · exact (read j).neg.congr (fun _ => ⟨fun a _ => a,fun a => a lt⟩)
    exact (Wire.constant _ _ True).congr (fun _ =>
      ⟨fun _ e => (lt e).elim,fun _ => trivial⟩)
  exact ((read t).mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))).both
    (CosetReader.all fit lower)

theorem Plan.select_wire [DecidableEq R] (P : Plan X j') (fit : r ≤ 2^u)
    (read : ∀ i, Signal I h (fun x => P.images (Y x) i))
    (valid : ∀ x, ∃ t, First (P.pivot (Y x)) t) :
    Signal I (selectDepth (h+1) u) (fun x => P.result (Y x)) := by
  have w (t) := first_wire (p:=fun x => P.pivot (Y x)) fit
    (fun i => (read j' i i 0).neg) t
  have up : h ≤ firstDepth (h+1) u := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
  intro i j z
  apply (CosetReader.any fit (fun t => (w t).both ((read j i t z).mono up))).congr
  intro x
  constructor
  · rintro ⟨t,ok,e⟩
    exact (P.select ok i j).trans e
  intro e
  obtain ⟨t,ok⟩ := valid x
  exact ⟨t,ok,(P.select ok i j).symm.trans e⟩

def bitDepth (h k u : Nat) := selectDepth (imageDepth (h+1+k) k u+1) u+1+k

theorem Plan.output [DecidableEq R] (P : Plan X j') (K : FieldAlphabet R k) (fit : r ≤ 2^u)
    {bits : R → Fin k → Bool} (sep : CosetReader.Separates bits)
    (read : ∀ i j l t, Wire I h (fun x => bits (Y x i j l) t = true))
    (valid : ∀ x, ∃ t, First (P.pivot (Y x)) t) (i j) :
    Lookup I (bitDepth h k u) (fun x => P.result (Y x) i j) := by
  have a (i) : Signal I (h+1+k) (fun x => Y x i) :=
    fun j l => CosetReader.from_bits sep (read i j l)
  have z := P.select_wire fit (P.compute K fit a) valid
  exact (z i j).lookup (K.cover _) K.le

end

section
open SWP.CosetReader (level add_cost unit_cost)

/-! ## A quadratic logarithmic bound on the Boolean depth -/

theorem cost_add {X : Nat} (a : i ≤ h + X*s) (b : j ≤ X*t) : i+j ≤ h + X*(s+t) := by
  have e := Nat.add_le_add a b
  rwa [Nat.add_assoc,← Nat.mul_add] at e

theorem gate_bound (p : 0 < k) : level k ≤ k*4 := by
  have t := unit_cost p
  have z := unit_cost (Nat.le_refl k)
  exact add_cost (add_cost (add_cost t z) t) z

theorem pair_bound (u : Nat) : u+u ≤ (u+1)*2 := by
  rw [Nat.mul_two]
  exact Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)

theorem pair_cost (z : i ≤ j*4) : (u+u)*i ≤ ((u+1)*j)*8 := by
  have e := Nat.mul_le_mul (pair_bound u) z
  rwa [← Nat.mul_assoc,Nat.mul_assoc _ 2,Nat.mul_comm 2 j,← Nat.mul_assoc,
    Nat.mul_assoc _ 2 4] at e

theorem step_cost (p : 0 < k) : step k u ≤ ((u+1)*k)*4 := by
  rw [step,Nat.add_comm,← Nat.succ_mul]
  have e := Nat.mul_le_mul_left (u+1) (gate_bound p)
  rwa [← Nat.mul_assoc] at e

def cost (h k u : Nat) := h + ((u+1)*((u+1)*k))*30

theorem depth (p : 0 < k) : bitDepth h k u ≤ cost h k u := by
  let X := (u+1)*((u+1)*k)
  have a : k ≤ (u+1)*k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have b : (u+1)*k ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have z := unit_cost (Nat.le_trans p (Nat.le_trans a b))
  have t := unit_cost (Nat.le_trans a b)
  have s := unit_cost (Nat.le_trans (Nat.le_succ u)
    (Nat.le_mul_of_pos_right (u+1) (Nat.mul_pos (Nat.succ_pos u) p)))
  have start : h + 1 + k ≤ h + X*2 := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (add_cost z t) h
  have prod := cost_add start (pair_cost (u:=u) (step_cost (u:=u) p))
  have g := Nat.le_trans (gate_bound p) (Nat.mul_le_mul_right 4 (Nat.le_trans a b))
  have m := Nat.le_trans (pair_cost (u:=u) (gate_bound p)) (Nat.mul_le_mul_right 8 b)
  have image := cost_add (cost_add prod g) m
  have first := cost_add (cost_add (cost_add (cost_add image z) z) s) z
  exact cost_add (cost_add (cost_add (cost_add first z) s) z) t

end

section
open SWP.CosetReader (Signal Wire Value Lookup Cover level)
variable {Ω ι α β : Type} {I : Ω → ι → Bool} {F H : Ω → R} {M N : Ω → Mat R r}
  {Y : Ω → Fin a → Mat R r} {j' : Fin r}
variable {E : Type} [Field E] {φ : R → E}

/-! ## Lemma 3.28, reading a matrix up to one nonzero scalar -/

set_option genInjectivity false in
/-- The only bits made available to the reader are those of the conjugates. -/
structure Instance (X : Fin a → Mat R r) where
  g : Mat R r
  back : Mat R r
  Y : Fin a → Mat R r
  inverse : Inverse g back
  data : Data g back X Y

def raw (X : Fin a → Mat R r) (bits : R → Fin k → Bool)
    (z : Instance X) (i : Fin a × Fin r × Fin r × Fin k) :=
  bits (z.Y i.1 i.2.1 i.2.2.1) i.2.2.2

variable [DecidableEq R] [DecidableEq E]

omit [DecidableEq E] in
theorem Plan.read (P : Plan X j') (K : FieldAlphabet R k) (fit : r ≤ 2^u) (pos : 0 < k)
    {bits : R → Fin k → Bool} (sep : CosetReader.Separates bits)
    (read : ∀ i j l t, Wire I h (fun x => bits (Y x i j l) t = true))
    (valid : ∀ x, ∃ g b, Inverse g b ∧ Data g b X (Y x)) (i j) :
    Lookup I (cost h k u) (fun x => P.result (Y x) i j) := by
  refine (P.output K fit sep read ?_ i j).mono (depth pos)
  intro x
  obtain ⟨g,b,inv,p⟩ := valid x
  exact P.exists_pivot p inv

/-- The list X acts irreducibly over the extension, in which every
commuting endomorphism has an eigenvalue. The unital matrix span
and the short products are derived. The same plan, scalar and input
encoding are used for all entries of each recovered matrix. -/
theorem recover {label : R → Fin q} (alpha : SimultaneousLinear.Alphabet R q label)
    (onto : ∀ i, ∃ z, label z = i) (width : q ≤ 2^k) (pos : 0 < r) (fit : r ≤ 2^u)
    (ext : SimultaneousLinear.Embedding φ)
    (irr : Irreducible (fun i => cast φ (X i)) Whole)
    (ev : ∀ B, (∀ i, Restriction.Commute B (cast φ (X i))) → HasEigen B) :
    ∃ bits : R → Fin k → Bool, CosetReader.Separates bits ∧
    ∃ P : Plan X ⟨0,pos⟩, (∀ z : Instance X, ∃ c : R, c ≠ 0 ∧
      ∀ i j, P.result z.Y i j = c * z.g i j) ∧
      ∀ i j, Lookup (raw X bits) (cost 0 k u) (fun z => P.result z.Y i j) := by
  obtain ⟨enum,he⟩ := CosetWords.finite_selection _ onto
  let K : FieldAlphabet R k := ⟨q,width,enum,fun z => ⟨label z,alpha.inj _ _ (he _)⟩⟩
  obtain ⟨bits,s⟩ := CosetReader.encoding alpha width
  obtain ⟨P⟩ := plan ext (schur irr ev) ⟨0,pos⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl|p
    · exact (Nat.not_succ_le_self _ (Nat.le_trans alpha.two width)).elim
    exact p
  refine ⟨bits,s,P,fun z => P.recover z.data z.inverse,?_⟩
  exact P.read K fit hk (Y:=fun z : Instance X => z.Y) s
    (fun i j l t => Wire.bit _ (i,j,l,t)) (fun z => ⟨_,_,z.inverse,z.data⟩)

end

end SWP.MatrixReader
