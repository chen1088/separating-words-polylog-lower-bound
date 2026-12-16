import DFA.ClassicalOrders

/-!
# The order formulas in exceptional type
-/

/-! The factors away from the defining characteristic in the orders
of the exceptional groups. -/
namespace DFA.Verification.Catalogue
variable {q : ℕ}

inductive Factor
  | sub (i : ℕ)
  | add (i : ℕ)
  | triality

def Factor.eval (q : ℕ) : Factor → ℕ
  | .sub i => q^i-1
  | .add i => q^i+1
  | .triality => q^8+q^4+1

def Factor.exponent : Factor → ℕ
  | .sub i => i
  | .add i => i+1
  | .triality => 9

lemma Factor.bounds (h : 2≤q) (x : Factor) :
    x.eval 2 ≤ x.eval q ∧ x.eval q ≤ q^x.exponent := by
  cases x with
  | sub i => exact ⟨Nat.sub_le_sub_right (Nat.pow_le_pow_left h i) _, Nat.sub_le _ _⟩
  | add i => exact ⟨Nat.add_le_add_right (Nat.pow_le_pow_left h i) _,power_plus h _⟩
  | triality =>
    constructor
    · exact Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left h 8)
        (Nat.pow_le_pow_left h 4)) _
    have le := (power_plus h 4).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 4+1≤8))
    change q^8+q^4+1 ≤ q^(8+1)
    rw [pow_succ]
    exact (show q^8+q^4+1≤q^8*2 by omega).trans (Nat.mul_le_mul_left _ h)

def value (q : ℕ) (l : List Factor) := (l.map (Factor.eval q)).prod
def total (l : List Factor) := (l.map Factor.exponent).sum

lemma factor_bounds (h : 2≤q) (l : List Factor) :
    value 2 l ≤ value q l ∧ value q l ≤ q^total l := by
  induction l with
  | nil => simp [value,total]
  | cons a l ih =>
    obtain ⟨u,v⟩ := a.bounds h
    change a.eval 2*value 2 l ≤ a.eval q*value q l ∧
      a.eval q*value q l ≤ q^(a.exponent+total l)
    rw [pow_add]
    exact ⟨Nat.mul_le_mul u ih.1,Nat.mul_le_mul v ih.2⟩

end DFA.Verification.Catalogue

/-! The exceptional Lie types with characteristic part at least
q^6, followed by the small Ree and Suzuki formulas. -/
namespace DFA.Verification.Catalogue
variable {q f o b : ℕ}

inductive Exceptional
  | G2 | triality | largeRee | F4 | E6 | twistedE6 | E7 | E8

namespace Exceptional

def characteristic : Exceptional → ℕ
  | G2 => 6
  | triality | largeRee => 12
  | F4 => 24
  | E6 | twistedE6 => 36
  | E7 => 63
  | E8 => 120

def factors : Exceptional → List Factor
  | G2 => [.sub 2,.sub 6]
  | triality => [.sub 2,.sub 6,.triality]
  | largeRee => [.sub 1,.add 3,.sub 4,.add 6]
  | F4 => [.sub 2,.sub 6,.sub 8,.sub 12]
  | E6 => [.sub 2,.sub 5,.sub 6,.sub 8,.sub 9,.sub 12]
  | twistedE6 => [.sub 2,.add 5,.sub 6,.sub 8,.add 9,.sub 12]
  | E7 => [.sub 2,.sub 6,.sub 8,.sub 10,.sub 12,.sub 14,.sub 18]
  | E8 => [.sub 2,.sub 8,.sub 12,.sub 14,.sub 18,.sub 20,.sub 24,.sub 30]

def center (q : ℕ) : Exceptional → ℕ
  | E6 => Nat.gcd 3 (q-1)
  | twistedE6 => Nat.gcd 3 (q+1)
  | E7 => Nat.gcd 2 (q-1)
  | _ => 1

/-- The outer order divided by the diagonal factor and by f.
In the twisted D4 and E6 cases the field has size q^3 and q^2,
respectively. -/
def multiplier (q : ℕ) : Exceptional → ℕ
  | G2 => if 3∣q then 2 else 1
  | triality => 3
  | largeRee => 1
  | F4 => if 2∣q then 2 else 1
  | E6 | twistedE6 => 2
  | E7 | E8 => 1

theorem exponents (e : Exceptional) :
    6 ≤ e.characteristic ∧ 3 < value 2 e.factors ∧
    e.characteristic+total e.factors ≤ 249 := by
  cases e <;> decide

lemma constants (e : Exceptional) (q : ℕ) :
    0<e.center q ∧ e.center q ≤ 3 ∧ e.center q * e.multiplier q ≤ 6 := by
  have a := Nat.gcd_pos_of_pos_left (q-1) (by decide : 0<3)
  have b := Nat.gcd_pos_of_pos_left (q+1) (by decide : 0<3)
  have c := Nat.gcd_pos_of_pos_left (q-1) (by decide : 0<2)
  have d := Nat.gcd_le_left (q-1) (by decide : 0<3)
  have f := Nat.gcd_le_left (q+1) (by decide : 0<3)
  have g := Nat.gcd_le_left (q-1) (by decide : 0<2)
  cases e <;> simp only [center,multiplier] <;> (try split_ifs) <;> omega

theorem orders (e : Exceptional) (pp : primePower q f)
    (size : e.center q*o=q^e.characteristic*value q e.factors)
    (out : b=e.center q*e.multiplier q*f) : OrderData o b ∧ o≤q^249 := by
  have q2 := pp.field.two
  obtain ⟨pos,small,outer⟩ := e.constants q
  obtain ⟨lower,big,upper⟩ := e.exponents
  obtain ⟨lo,hi⟩ := factor_bounds q2 e.factors
  have l := order_lower q2 size lower (small.trans_lt (big.trans_le lo))
  exact ⟨.exceptionalType q f pp.field (.inr ⟨out.le.trans (Nat.mul_le_mul_right _ outer),l⟩),
    order_upper q2 size pos hi upper⟩

end Exceptional

theorem rank_one_orders {n : ℕ} (pos : 1≤n) (pp : primePower q f)
    (size : o=q^n*(q^n+1)*(q-1)) (out : b=f) :
    OrderData o b ∧ o≤q^(n+(n+1)) := by
  have q2 := pp.field.two
  have a : q≤q^n := Nat.le_self_pow (by omega) _
  have low : q<o := by
    rw [size]
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by omega))
    exact a.trans_lt (by simpa using
      Nat.mul_lt_mul_of_pos_left (by omega : 1<q^n+1) (by omega : 0<q^n))
  refine ⟨.exceptionalType q f pp.field (.inl ⟨out.le,low⟩),?_⟩
  rw [size,Nat.mul_assoc,pow_add]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul,←pow_succ]
  omega

end DFA.Verification.Catalogue
