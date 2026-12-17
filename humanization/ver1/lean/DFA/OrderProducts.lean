import DFA.ClassicalOrders

/-!
# Tight order estimates for the primitive action comparison

For unitary groups the factor at an even index pays for the
following odd index. For binary linear groups we retain the first
two factors of the product, giving the constant 21/32 after including
the graph automorphism.
-/

namespace DFA.Verification.Catalogue
open Finset

variable {q d f t : ℕ} {tw : Bool}

lemma primePower.twice (p : primePower q f) : 2*f ≤ q := by
  apply le_trans _ p.field.2
  have h := p.1
  clear p
  induction f, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

def linearProduct (q : ℕ) (tw : Bool) (d : ℕ) :=
  q^(d*(d-1)/2)*linearPart q tw d

private lemma step_exponent (d : ℕ) (p : 1≤d) :
    (d+1)*d/2 = d*(d-1)/2+d := by
  have le : d ≤ d*d := Nat.le_mul_of_pos_right _ p
  rw [Nat.mul_sub_left_distrib,mul_one,Nat.add_mul,one_mul]
  omega

lemma product_step (q : ℕ) (tw : Bool) (p : 1≤d) :
    linearProduct q tw (d+1) =
    linearProduct q tw d * q^d * linearFactor q tw (d+1) := by
  have s : linearPart q tw (d+1) = linearPart q tw d * linearFactor q tw (d+1) := by
    unfold linearPart
    rw [show d+1-1=d-1+1 by omega,prod_range_succ,show d-1+2=d+1 by omega]
  rw [linearProduct,linearProduct,s,Nat.add_sub_cancel,step_exponent _ p,pow_add]
  ring

lemma exponent_step (p : 1≤d) :
    d^2-1+d+(d+1) = (d+1)^2-1 := by
  have sq : 1 ≤ d^2 := Nat.one_le_pow _ _ p
  rw [show (d+1)^2=d^2+2*d+1 by ring]
  omega

lemma factor_pair (q2 : 2≤q) (tw : Bool) (even : d%2=0) :
    linearFactor q tw d * linearFactor q tw (d+1) ≤ q^d * q^(d+1) := by
  have lo : 1 ≤ q^d := Nat.one_le_pow _ _ (by omega)
  have step : q^d ≤ q^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : linearFactor q tw (d+1) ≤ q^(d+1)+1 := by unfold linearFactor; split <;> omega
  apply (Nat.mul_le_mul_left _ h).trans
  rw [linearFactor, if_neg (by omega), Nat.sub_mul,one_mul,Nat.mul_add,mul_one]
  omega

private lemma even_step (p : 1≤d) (even : (d+1)%2=0)
    (prev : linearProduct q tw d ≤ q^(d^2-1)) :
    linearProduct q tw (d+1) ≤ q^((d+1)^2-1) := by
  rw [product_step q tw p, ← exponent_step p, pow_add, pow_add]
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ prev)
  rw [linearFactor, if_neg (by omega)]
  exact Nat.sub_le _ _

private lemma double_step (q2 : 2≤q) (p : 1≤d) (even : (d+1)%2=0)
    (prev : linearProduct q tw d ≤ q^(d^2-1)) :
    linearProduct q tw (d+1+1) ≤ q^((d+1+1)^2-1) := by
  rw [product_step _ _ (Nat.succ_pos d),product_step _ _ p]
  have e : (d+1+1)^2-1=(d^2-1+d+(d+1)) + ((d+1)+(d+1+1)) := by
    rw [exponent_step p,← exponent_step (Nat.succ_pos d), Nat.add_assoc]
  calc
    _ = (linearProduct q tw d * q^d * q^(d+1)) *
        (linearFactor q tw (d+1) * linearFactor q tw (d+1+1)) := by
      change linearProduct q tw d * q^d * linearFactor q tw (d+1) * q^(d+1) *
        linearFactor q tw (d+1+1) = _
      ac_rfl
    _ ≤ (q^(d^2-1) * q^d * q^(d+1)) * (q^(d+1) * q^(d+1+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ prev))
        (factor_pair q2 tw even)
    _ = _ := by rw [e]; simp only [pow_add]

theorem product_bound (q2 : 2≤q) (tw : Bool) (p : 1≤d) :
    linearProduct q tw d ≤ q^(d^2-1) := by
  induction d using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [linearProduct,linearPart]
      | succ d =>
        by_cases even : (d+1+1)%2=0
        · exact even_step (by omega) even (ih _ (by omega) (by omega))
        exact double_step q2 (by omega) (by omega) (ih _ (by omega) (by omega))

theorem binary_bound (p : 3≤d) : 64*linearProduct 2 false d ≤ 21*2^(d^2) := by
  induction d, p using Nat.le_induction with
  | base =>
    norm_num [linearProduct,linearPart,linearFactor,prod_range_succ]
  | succ n hn ih =>
    have e : n^2+n+(n+1)=(n+1)^2 := by ring
    rw [product_step _ _ (show 1≤n by omega),← Nat.mul_assoc,← Nat.mul_assoc,
      ← e,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ ih)
    simp [linearFactor]

lemma even_product (q t : ℕ) : evenPart q t ≤ q^(t*(t+1)) := by
  induction t with
  | zero => simp [evenPart]
  | succ t ih =>
    have s : evenPart q (t+1) = evenPart q t * (q^(2*(t+1))-1) := by
      rw [evenPart,evenPart,prod_range_succ]
    rw [s,show (t+1)*(t+1+1)=t*(t+1)+2*(t+1) by ring,pow_add]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

end DFA.Verification.Catalogue
