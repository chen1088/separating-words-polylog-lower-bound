import SWP.S03GroupWords.Classical.CosetReader
import SWP.S05SimpleGroups.Signature

/-! # Fixed-width concatenation and arrays of Boolean input bits -/

namespace SWP.OrbitCodes
open SWP.Signature (Vec Matrix Perfect)
open SWP.CosetReader (Separates digits)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {a b c d e h i j k m r s t u v w L Q : Nat}

def rest {i : Fin (a+b)} (h : ¬i.val < a) : Fin b :=
  ⟨i.val-a,by
    apply Nat.lt_of_not_le
    intro bad
    have e := Nat.add_le_add_left bad a
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at e
    exact Nat.not_le_of_gt i.isLt e⟩

def cat (x : Vec a) (y : Vec b) : Vec (a+b) :=
  fun i => if h : i.val < a then x ⟨i.val,h⟩ else y (rest h)

def EqBits (x y : Vec a) := ∀ i, x i = y i

theorem cat_iff {x y : Vec a} {s t : Vec b} :
    EqBits (cat x s) (cat y t) ↔ EqBits x y ∧ EqBits s t := by
  constructor
  · intro h
    constructor
    · intro i
      have e := h ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      unfold cat at e
      rw [dite_eq_left i.isLt,dite_eq_left i.isLt] at e
      exact e
    intro i
    let j : Fin (a+b) := ⟨a+i.val,Nat.add_lt_add_left i.isLt _⟩
    have above : ¬j.val < a := Nat.not_lt_of_le (Nat.le_add_right _ _)
    have r : rest above = i := Fin.ext (by
      change a+i.val-a = i.val
      rw [Nat.add_comm,Nat.add_sub_cancel])
    have e := h j
    unfold cat at e
    rw [dite_eq_right above,dite_eq_right above,r] at e
    exact e
  rintro ⟨e,f⟩ i
  unfold cat
  split
  · exact e _
  exact f _

def stack (w : Nat) : (a : Nat) → (Fin a → Vec w) → Vec (w*a)
  | 0, _ => Fin.elim0
  | a+1, f => cat (stack w a (fun i => f i.castSucc)) (f (Fin.last a))

theorem stack_iff {f g : Fin a → Vec w} :
    EqBits (stack w a f) (stack w a g) ↔ ∀ i, EqBits (f i) (g i) := by
  induction a with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ a ih =>
    rw [stack,stack]
    apply Iff.trans cat_iff
    constructor
    · rintro ⟨init,last⟩ i
      rcases Coord.split i with rfl | ⟨j,rfl⟩
      · exact last
      exact (ih.mp init) j
    exact fun h => ⟨ih.mpr (fun i => h _),h _⟩

def lift (le : d ≤ k) (i : Fin d) : Fin k := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩

def pad (_le : d ≤ k) (f : Fin d → Fin d) (i j : Fin k) : Bool :=
  if hi : i.val < d then decide ((f ⟨i.val,hi⟩).val = j.val) else false

theorem pad_iff (le : d ≤ k) {f g : Fin d → Fin d} :
    (∀ i j, pad le f i j = pad le g i j) ↔ (∀ i, f i = g i) := by
  constructor
  · intro h i
    have e := h (lift le i) (lift le (f i))
    have lt : (lift le i).val < d := i.isLt
    unfold pad at e
    rw [dite_eq_left lt,dite_eq_left lt] at e
    have eq : (g i).val = (f i).val := of_decide_eq_true
      (e.symm.trans (decide_eq_true (Eq.refl (f i).val)))
    exact Fin.ext eq.symm
  intro h i j
  unfold pad
  split
  · rw [h]
  rfl

/-! ## A common input width for models, order labels and natural labels -/

def width (a k u w : Nat) := u + (1 + (w*a + k*k*a))

/-! ## Polynomial input width and explicit logarithmic depth -/

def exponent (b : Nat) := b+2+b+2

theorem double (big : 2 ≤ k) (one : u ≤ k^b) (two : v ≤ k^b) : u+v ≤ k^(b+1) := by
  rw [Nat.pow_succ]
  have le := Nat.add_le_add one two
  rw [← Nat.mul_two] at le
  exact Nat.le_trans le (Nat.mul_le_mul_left _ big)

theorem bound (big : 2 ≤ k) (models : m ≤ k^b) (generators : a ≤ k^b)
    (orders : Q ≤ 2^(b*(ceilLog k)^2)) :
    width a k (ceilLog m) (ceilLog Q) ≤ k^(exponent b) := by
  have pk := Nat.lt_of_lt_of_le (show 0 < 2 from by decide) big
  have lg : ceilLog k ≤ k := DyadicCalendar.ceilLog_le.mpr (Growth.le_two_pow k)
  have c : b ≤ k^b := Nat.le_trans (Growth.le_two_pow b) (Nat.pow_le_pow_left big _)
  have val : ceilLog Q ≤ k^(b+2) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (DyadicCalendar.ceilLog_le.mpr orders)
      (Nat.mul_le_mul c (Nat.pow_le_pow_left lg 2))
  have model : ceilLog m ≤ k^(b+2+b) :=
    Nat.le_trans (DyadicCalendar.ceilLog_le.mpr (Growth.le_two_pow m))
      (Nat.le_trans models (Nat.pow_le_pow_right pk (Nat.le_add_left _ _)))
  have first : ceilLog Q * a ≤ k^(b+2+b) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul val generators
  have last : k*k*a ≤ k^(b+2+b) := by
    rw [Nat.pow_add,← Nat.pow_two]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right pk (Nat.le_add_left _ _)) generators
  unfold width exponent
  rw [← Nat.add_assoc]
  exact double big (double big model (Nat.pow_pos pk)) (double big first last)

theorem sharp (fit : k ≤ 2^t) (near : 2^t < 2*k) : t = ceilLog k := by
  refine Nat.le_antisymm (Nat.le_of_lt_succ ?_) (DyadicCalendar.ceilLog_le.mpr fit)
  apply Nat.lt_of_not_le
  intro high
  have le := Nat.pow_le_pow_right (show 0 < 2 from by decide) high
  rw [Nat.pow_succ,Nat.mul_comm] at le
  exact Nat.not_le_of_gt near (Nat.le_trans (Nat.mul_le_mul_left 2 (ceilLog_spec k).1) le)

section

/-! ## Lemma 7.9, simultaneous separation of orbit signatures -/

abbrev inputs (m a Q k : Nat) := width a k (ceilLog m) (ceilLog Q)
abbrev Map (m a Q k : Nat) := Matrix (inputs m a Q k)

structure Table (a k b d : Nat) (model : Fin m → Vec (ceilLog m))
    (value : Fin Q → Vec (ceilLog Q)) (L : List (Map m a Q k)) : Prop where
  mo : Separates model
  vo : Separates value
  size : inputs m a Q k ≤ k^(exponent b)
  count : L.length ≤ k^(exponent b+4)
  bits : d ≤ 6+4*ceilLog k
  output : 2^d < 80*k^4
  perfect : Perfect L (2*k^2) d (ceilLog k * exponent b)

variable {model : Fin m → Vec (ceilLog m)} {value : Fin Q → Vec (ceilLog Q)}
  {maps : List (Map m a Q k)}

/-- The choice of linear maps, their balanced XOR circuits and both
binary alphabets precedes every set of coordinates. -/
theorem signatures (big : 2 ≤ k) (models : m ≤ k^b) (generators : a ≤ k^b)
    (orders : Q ≤ 2^(b*(ceilLog k)^2)) :
    ∃ model value d maps, Table (m:=m) (Q:=Q) a k b d model value maps := by
  obtain ⟨model,mo⟩ := digits (ceilLog_spec m).1
  obtain ⟨value,vo⟩ := digits (ceilLog_spec Q).1
  have size := bound big models generators orders
  obtain ⟨t,d,fit,near,bits,_,out,L,_,count,perfect⟩ := Signature.signature_maps big size
  have eq := sharp fit near
  subst t
  exact ⟨model,value,d,L,mo,vo,size,count,bits,out,perfect⟩

end

end SWP.OrbitCodes
