import SWP.S05SimpleGroups.Gate

/-! # Circuit size conventions and semantic predicates -/

namespace SWP.Wires
open SWP.PositiveWalk SWP.Sampling SWP.Gate
variable {l t h a b c d i j k m n u v w r : Nat} {Ω : Type} {P Q R : Ω → Prop} {U V W : Ω → Bool}
  {B : Test l}

section

set_option genInjectivity false in
structure Env (l : Nat) where
  n : Nat
  G : FinGroup n
  X : Fin l → Fin n

def Env.get (e : Env l) (p : SignedWord l) := evalWord e.G e.X p
def Env.TrueAt (e : Env l) (B : Test l) : Prop := B.Holds e.G e.X

def Env.dec (e : Env l) : (B : Test l) → Decidable (e.TrueAt B)
  | .eq p q => decEq (e.get p) (e.get q)
  | .neg p => by
    letI : Decidable (e.TrueAt p) := e.dec p
    exact inferInstanceAs (Decidable (¬e.TrueAt p))
  | .both p q => by
    letI : Decidable (e.TrueAt p) := e.dec p
    letI : Decidable (e.TrueAt q) := e.dec q
    exact inferInstanceAs (Decidable (e.TrueAt p ∧ e.TrueAt q))

theorem raise_depth (bound : Bounded t h B) (le : h ≤ k) : Bounded t k B := by
  induction bound generalizing k with
  | eq hp hq => exact .eq hp hq
  | neg _ ih =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ k => exact .neg (ih (Nat.le_of_succ_le_succ le))
  | both _ _ ih jh =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ k => exact .both (ih (Nat.le_of_succ_le_succ le)) (jh (Nat.le_of_succ_le_succ le))

theorem raise_cost (bound : Bounded t h B) (le : t ≤ u) : Bounded u h B := by
  induction bound with
  | eq hp hq => exact .eq (Nat.le_trans hp le) (Nat.le_trans hq le)
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh

def Wire (E : Ω → Env l) (t h : Nat) (P : Ω → Prop) : Prop :=
  ∃ B : Test l, Bounded t h B ∧ ∀ x, (E x).TrueAt B ↔ P x

variable {E : Ω → Env l}

theorem Wire.decisions (p : Wire E t h P) : Nonempty (DecidablePred P) := by
  obtain ⟨B,_,e⟩ := p
  refine ⟨fun x => ?_⟩
  letI := (E x).dec B
  exact decidable_of_iff _ (e x)

theorem Wire.cases (p : Wire E t h P) (x) : P x ∨ ¬P x := by
  obtain ⟨d⟩ := p.decisions
  exact @Decidable.em _ (d x)

theorem Wire.congr (p : Wire E t h P) (e : ∀ x, P x ↔ Q x) : Wire E t h Q := by
  obtain ⟨B,k,b⟩ := p
  exact ⟨B,k,fun x => (b x).trans (e x)⟩

theorem Wire.mono (p : Wire E t h P) (le : h ≤ k) : Wire E t k P := by
  obtain ⟨B,b,e⟩ := p
  exact ⟨B,raise_depth b le,e⟩

theorem Wire.cost (p : Wire E t h P) (le : t ≤ u) : Wire E u h P := by
  obtain ⟨B,b,e⟩ := p
  exact ⟨B,raise_cost b le,e⟩

theorem equal (E : Ω → Env l) {p q : SignedWord l} (hp : p.length ≤ t)
    (hq : q.length ≤ t) : Wire E t h (fun x => (E x).get p = (E x).get q) :=
  ⟨.eq p q,.eq hp hq,fun _ => Iff.rfl⟩

theorem yes (E : Ω → Env l) (t h : Nat) : Wire E t h (fun _ => True) :=
  ⟨.yes,.eq (Nat.zero_le _) (Nat.zero_le _),fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩

end

section
variable {E : Ω → Env l}

/-! ## Boolean operations on predicates with a common input -/

theorem Wire.bump (p : Wire E t h P) (k : Nat) : Wire E t (h+k) P :=
  p.mono (Nat.le_add_right _ _)

theorem Wire.neg (p : Wire E t h P) : Wire E t (h+1) (fun x => ¬P x) := by
  obtain ⟨B,k,b⟩ := p
  exact ⟨.neg B,.neg k,fun x =>
    ⟨fun f a => f ((b x).mpr a),fun f a => f ((b x).mp a)⟩⟩

theorem Wire.both (p : Wire E t h P) (q : Wire E t h Q) :
    Wire E t (h+1) (fun x => P x ∧ Q x) := by
  obtain ⟨A,a,e⟩ := p
  obtain ⟨B,b,f⟩ := q
  exact ⟨.both A B,.both a b,fun x =>
    ⟨fun h => ⟨(e _).mp h.1,(f _).mp h.2⟩,fun h => ⟨(e _).mpr h.1,(f _).mpr h.2⟩⟩⟩

theorem Wire.either (p : Wire E t h P) (q : Wire E t h Q) :
    Wire E t (h+3) (fun x => P x ∨ Q x) := by
  apply (p.neg.both q.neg).neg.congr
  intro x
  constructor
  · intro h
    rcases p.cases x with a|a
    · exact .inl a
    rcases q.cases x with b|b
    · exact .inr b
    · exact (h ⟨a,b⟩).elim
  · intro h f
    exact h.elim f.1 f.2

theorem Wire.imp (p : Wire E t h P) (q : Wire E t h Q) :
    Wire E t (h+3) (fun x => P x → Q x) := by
  apply ((p.bump 1).both q.neg).neg.congr
  intro x
  constructor
  · intro h a
    rcases q.cases x with b|b
    · exact b
    · exact (h ⟨a,b⟩).elim
  · exact fun h f => f.2 (h f.1)

theorem fixed (E : Ω → Env l) (t h : Nat) (D : Prop) [Decidable D] :
    Wire E t (h+1) (fun _ => D) := by
  by_cases e : D
  · exact (yes E t _).congr (fun _ => ⟨fun _ => e,fun _ => trivial⟩)
  exact (yes E t h).neg.congr (fun _ => ⟨fun f => (f trivial).elim,fun d _ => e d⟩)

theorem Wire.and3 (p : Wire E t h P) (q : Wire E t h Q) (r : Wire E t h R) :
    Wire E t (h+2) (fun x => P x ∧ Q x ∧ R x) :=
  (p.bump 1).both (q.both r)

/-! ## Balanced conjunction and disjunction on finite index sets -/

theorem all_list {α : Type} {F : α → Ω → Prop} (p : ∀ i, Wire E t h (F i))
    (xs : List α) (fit : xs.length ≤ 2^k) : Wire E t (h+k) (fun x => ∀ i ∈ xs, F i x) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      exact (yes E t _).congr (fun _ => ⟨fun _ _ a => (nomatch a),fun _ => trivial⟩)
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        apply (p i).congr
        intro x
        constructor
        · intro e j hj
          cases hj with
          | head => exact e
          | tail _ a => cases a
        · exact fun f => f i (.head _)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    apply ((ih ys le).both (ih zs ri)).congr
    intro x
    constructor
    · intro both i hi
      exact (List.mem_append.mp hi).elim (both.1 i) (both.2 i)
    · exact fun f => ⟨fun i a => f i (Sampling.mem_append_left a _),
        fun i a => f i (Sampling.mem_append_right _ a)⟩

theorem all {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Wire E t h (F i)) :
    Wire E t (h+k) (fun x => ∀ i, F i x) := by
  have le : (Catalog.points a).length ≤ 2^k := by rw [catalog_points_length]; exact fit
  exact (all_list p _ le).congr (fun _ => ⟨fun f i => f i (Catalog.point i),fun f i _ => f i⟩)

theorem any {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Wire E t h (F i)) :
    Wire E t (h+k+2) (fun x => ∃ i, F i x) := by
  have s := all (F:=fun i x => ¬F i x) fit (fun i => (p i).neg)
  rw [Nat.add_right_comm h 1 k] at s
  apply s.neg.congr
  intro x
  constructor
  · intro e
    rcases Coord.finite_cases (fun i => F i x) (fun i => (p i).cases x) with ex|no
    · exact ex
    · exact (e no).elim
  · rintro ⟨i,hi⟩ no
    exact no i hi

/-! ## One-bit full adders built out of bounded fan-in gates -/

def Bit (E : Ω → Env l) (t h : Nat) (U : Ω → Bool) :=
  Wire E t h (fun x => U x = true)

theorem Bit.bump (p : Bit E t h U) (k : Nat) : Bit E t (h+k) U := Wire.bump p k

theorem Bit.const (E : Ω → Env l) (t h : Nat) (b : Bool) : Bit E t (h+1) (fun _ => b) :=
  fixed _ _ _ (b = true)

theorem Bit.xor (p : Bit E t h U) (q : Bit E t h V) :
    Bit E t (h+5) (fun x => Bool.xor (U x) (V x)) := by
  have a := (Wire.bump p 1).both (Wire.neg q)
  have b := (Wire.neg p).both (Wire.bump q 1)
  apply (a.either b).congr
  intro x
  dsimp only
  cases U x <;> cases V x <;> decide

def odd (u v w : Bool) := Bool.xor (Bool.xor u v) w
def maj (u v w : Bool) := (u && v) || (u && w) || (v && w)

theorem Bit.low (p : Bit E t h U) (q : Bit E t h V) (r : Bit E t h W) :
    Bit E t (h+10) (fun x => odd (U x) (V x) (W x)) :=
  (p.xor q).xor (r.bump 5)

theorem Bit.high (p : Bit E t h U) (q : Bit E t h V) (r : Bit E t h W) :
    Bit E t (h+10) (fun x => maj (U x) (V x) (W x)) := by
  have a := (Wire.both p q).either (Wire.both p r)
  have b := (Wire.both q r).bump 3
  apply ((a.either b).bump 3).congr
  intro x
  dsimp only
  cases U x <;> cases V x <;> cases W x <;> decide

theorem Bit.compare (p : Bit E t h U) (k : Nat) :
    Wire E t (h+1) (fun x => (U x).toNat = k) := by
  cases k with
  | zero =>
    apply (Wire.neg p).congr
    intro x; cases U x <;> decide
  | succ k =>
    cases k with
    | zero =>
      apply (Wire.bump p 1).congr
      intro x; cases U x <;> decide
    | succ k =>
      apply (fixed E t h False).congr
      intro x
      exact ⟨False.elim,fun e => by
        cases u : U x <;> rw [u] at e
        · exact Nat.noConfusion e
        · exact Nat.noConfusion (Nat.succ.inj e)⟩

theorem addition (u v w : Bool) : u.toNat + v.toNat + w.toNat =
    (odd u v w).toNat + 2*(maj u v w).toNat := by
  cases u <;> cases v <;> cases w <;> rfl

end

section
variable {E : Ω → Env l}

/-! ## Binary rows with an explicit zero tail -/

abbrev Row (Ω : Type) := Nat → Ω → Bool
variable {p q s : Row Ω}

def tail (p : Row Ω) : Row Ω := fun i => p (i+1)

def value (p : Row Ω) (x : Ω) : Nat → Nat
  | 0 => 0
  | w+1 => (p 0 x).toNat + 2*value (tail p) x w

def shift (p : Row Ω) : Row Ω
  | 0 => fun _ => false
  | i+1 => p i

def low (p q s : Row Ω) : Row Ω := fun i x => odd (p i x) (q i x) (s i x)
def high (p q s : Row Ω) : Row Ω := fun i x => maj (p i x) (q i x) (s i x)

structure Ready (E : Ω → Env l) (t h w : Nat) (p : Row Ω) : Prop where
  bits : ∀ i, Bit E t h (p i)
  zero : ∀ i, w ≤ i → ∀ x, p i x = false

theorem Ready.bump (a : Ready E t h w p) (k) : Ready E t (h+k) w p :=
  ⟨fun i => (a.bits i).bump k,a.zero⟩

theorem Ready.widen (a : Ready E t h w p) : Ready E t h (w+1) p :=
  ⟨a.bits,fun i le => a.zero i (Nat.le_trans (Nat.le_succ _) le)⟩

theorem Ready.tail (a : Ready E t h (w+1) p) : Ready E t h w (tail p) :=
  ⟨fun i => a.bits (i+1),fun i le => a.zero (i+1) (Nat.succ_le_succ le)⟩

theorem Ready.low (a : Ready E t h w p) (b : Ready E t h w q) (c : Ready E t h w s) :
    Ready E t (h+10) w (low p q s) := by
  refine ⟨fun i => (a.bits i).low (b.bits i) (c.bits i),?_⟩
  intro i le x
  rw [Wires.low,a.zero _ le,b.zero _ le,c.zero _ le]
  rfl

theorem Ready.high (a : Ready E t h w p) (b : Ready E t h w q) (c : Ready E t h w s) :
    Ready E t (h+10) (w+1) (shift (high p q s)) := by
  constructor
  · intro i
    cases i with
    | zero => exact Bit.const E t (h+9) false
    | succ i => exact (a.bits i).high (b.bits i) (c.bits i)
  · intro i le x
    cases i with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ i =>
      have f := Nat.le_of_succ_le_succ le
      rw [shift,Wires.high,a.zero _ f,b.zero _ f,c.zero _ f]
      rfl

theorem value_next (p : Row Ω) (x : Ω) (w) :
    value p x (w+1) = (p 0 x).toNat + 2*value (tail p) x w := rfl

theorem Ready.pad (a : Ready E t h w p) (x : Ω) : value p x (w+1) = value p x w := by
  induction w generalizing p with
  | zero =>
    rw [value_next,a.zero 0 (Nat.le_refl 0)]
    rfl
  | succ w ih => rw [value_next,value_next p x w,ih a.tail]

end

section
variable {E : Ω → Env l}
variable {p q s z : Row Ω}

/-! ## Two carry-save steps reduce four summands to two -/

theorem shuffle (i j k m : Nat) : (i+j)+(k+m) = (i+k)+(j+m) := by
  rw [← Nat.add_assoc,Nat.add_right_comm i j k,Nat.add_assoc (i+k)]

theorem split_sum (a b c i j k : Nat) :
    (a+2*i)+(b+2*j)+(c+2*k) = (a+b+c)+2*(i+j+k) := by
  rw [shuffle a,shuffle (a+b),Nat.mul_add,Nat.mul_add 2 i]

theorem combine (a b i j : Nat) :
    (a+2*b)+2*(i+2*j) = (a+2*i)+2*(b+2*j) := by
  rw [Nat.mul_add 2 i,shuffle,Nat.mul_add 2 b]

theorem total (p q s : Row Ω) (x : Ω) (w) :
    value p x w+value q x w+value s x w = value (low p q s) x w+2*value (high p q s) x w := by
  induction w generalizing p q s with
  | zero => rfl
  | succ w ih =>
    rw [value_next p,value_next q,value_next s,split_sum,addition,ih,
      value_next (low _ _ _),value_next (high _ _ _),combine]
    rfl

theorem saved (a : Ready E t h w p) (b : Ready E t h w q) (c : Ready E t h w s) (x : Ω) :
    value p x w+value q x w+value s x w =
      value (low p q s) x (w+1)+value (shift (high p q s)) x (w+1) := by
  rw [total,(a.low b c).pad,value_next (shift _),shift,show Bool.toNat false = 0 from rfl,Nat.zero_add]
  rfl

theorem merge (a : Ready E t h w p) (b : Ready E t h w q)
    (c : Ready E t h w s) (d : Ready E t h w z) :
    ∃ p' q', Ready E t (h+20) (w+2) p' ∧ Ready E t (h+20) (w+2) q' ∧
      ∀ x, (value p x w+value q x w)+(value s x w+value z x w) =
        value p' x (w+2)+value q' x (w+2) := by
  have first := (a.low b c).widen
  have second := a.high b c
  have last := (d.bump 10).widen
  refine ⟨_,_,(first.low second last).widen,first.high second last,fun x => ?_⟩
  rw [← Nat.add_assoc,saved a b c,← d.pad x]
  exact saved first second last x

end

section
variable {E : Ω → Env l}
variable {p q s z : Row Ω}

/-! ## A balanced tree of carry-save operations -/

def digit (b : Ω → Bool) : Row Ω
  | 0 => b
  | _+1 => fun _ => false

theorem digit_ready (b : Bit E t (h+1) U) : Ready E t (h+1) 1 (digit U) := by
  constructor
  · intro i
    cases i with
    | zero => exact b
    | succ i => exact Bit.const E _ _ _
  · intro i le x
    cases i with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ i => rfl

variable {α : Type} {D : α → Ω → Bool}

def ones (D : α → Ω → Bool) (x : Ω) : List α → Nat
  | [] => 0
  | i::is => (D i x).toNat + ones D x is

theorem ones_add (D : α → Ω → Bool) (x : Ω) (xs ys : List α) :
    ones D x (xs++ys) = ones D x xs + ones D x ys := by
  induction xs with
  | nil => rw [List.nil_append,ones,Nat.zero_add]
  | cons a xs ih => rw [List.cons_append,ones,ih,ones,Nat.add_assoc]

theorem balanced (bits : ∀ i, Bit E t h (D i)) (xs : List α) (fit : xs.length ≤ 2^k) :
    ∃ p q, Ready E t (h+1+20*k) (1+2*k) p ∧ Ready E t (h+1+20*k) (1+2*k) q ∧
      ∀ x, ones D x xs = value p x (1+2*k)+value q x (1+2*k) := by
  induction k generalizing xs with
  | zero =>
    have off := digit_ready (Bit.const E t h false)
    cases xs with
    | nil => exact ⟨_,_,off,off,fun _ => rfl⟩
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil => exact ⟨_,_,digit_ready ((bits i).bump 1),off,fun _ => rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    obtain ⟨p,q,a,b,left⟩ := ih ys le
    obtain ⟨s,z,c,d,right⟩ := ih zs ri
    obtain ⟨p',q',f,g,e⟩ := merge a b c d
    rw [Nat.mul_succ 20,Nat.mul_succ 2,← Nat.add_assoc (h+1),← Nat.add_assoc 1]
    exact ⟨_,_,f,g,fun x => by rw [ones_add,left,right,e]⟩

end

section
variable {E : Ω → Env l}
variable {p q s z : Row Ω}

/-! ## The low digit of a two-row addition -/

theorem bool_lt (x : Bool) : x.toNat < 2 := by cases x <;> decide

theorem earlier (lt : i < j) (le : a < 2) (b : Nat) : 2*i+a < 2*j+b := by
  have step := Nat.mul_le_mul_left 2 lt
  rw [Nat.mul_succ] at step
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left le (2*i))
    (Nat.le_trans step (Nat.le_add_right _ _))

theorem binary (la : a < 2) (lb : b < 2) (i j : Nat) :
    a + 2*i = 2*j+b ↔ a = b ∧ i = j := by
  rw [Nat.add_comm a]
  constructor
  · intro h
    have eq := Nat.le_antisymm
      (Nat.le_of_not_gt (fun e => (Nat.ne_of_lt (earlier e lb a)) h.symm))
      (Nat.le_of_not_gt (fun e => (Nat.ne_of_lt (earlier e la b)) h))
    subst j
    exact ⟨Nat.add_left_cancel h,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem next_digit (a b c : Bool) (i j : Nat) :
    (a.toNat+2*i)+(b.toNat+2*j)+c.toNat =
    (odd a b c).toNat + 2*(i+j+(maj a b c).toNat) := by
  rw [shuffle a.toNat,Nat.add_right_comm _ _ c.toNat,addition,← Nat.mul_add,
    Nat.add_assoc,← Nat.mul_add,Nat.add_comm (maj _ _ _).toNat]

theorem carry_at (p q : Row Ω) (c : Ω → Bool) (x : Ω) (w k : Nat)
    (lt : b < 2) :
    value p x (w+1)+value q x (w+1)+(c x).toNat = 2*k+b ↔
      (odd (p 0 x) (q 0 x) (c x)).toNat = b ∧
      value (tail p) x w + value (tail q) x w + (maj (p 0 x) (q 0 x) (c x)).toNat = k := by
  rw [value_next p,value_next q,next_digit]
  exact binary (bool_lt _) lt _ _

/-! ## Reading an exact count by propagating the final carry -/

theorem check (a : Ready E t h w p) (b : Ready E t h w q) (c : Bit E t h U) (k : Nat) :
    Wire E t (h+11*w+1) (fun x => value p x w+value q x w+(U x).toNat = k) := by
  induction w generalizing h p q U k with
  | zero =>
    apply (c.compare k).congr
    intro x
    change (U x).toNat = k ↔ 0+0+(U x).toNat = k
    rw [Nat.zero_add]
  | succ w ih =>
    obtain ⟨j,i,rfl,lt⟩ := Affine.remainder (by decide : 0 < 2) k
    have d := ((a.bits 0).low (b.bits 0) c).compare i
    have f := (a.bits 0).high (b.bits 0) c
    have rest := ih (a.tail.bump 10) (b.tail.bump 10) f j
    have hd : h+10+1 ≤ h+10+11*w+1 := Nat.succ_le_succ (Nat.le_add_right _ _)
    have depth : h+11*(w+1)+1 = h+10+11*w+1+1 := by
      rw [Nat.mul_succ,← Nat.add_assoc h,Nat.add_right_comm h 10]
    rw [depth]
    exact ((d.mono hd).both rest).congr (fun x => (carry_at p q U x w j lt).symm)

def depth (h k : Nat) := h+1+20*k+11*(1+2*k)+1

theorem count_list {α : Type} {D : α → Ω → Bool} (bits : ∀ i, Bit E t h (D i))
    (xs : List α) (fit : xs.length ≤ 2^k) (j : Nat) :
    Wire E t (depth h k) (fun x => ones D x xs = j) := by
  obtain ⟨p,q,a,b,eq⟩ := balanced bits xs fit
  have z := (Bit.const E t h false).bump (20*k)
  exact (check a b z j).congr (fun x => by rw [eq]; exact Iff.rfl)

end

end SWP.Wires
