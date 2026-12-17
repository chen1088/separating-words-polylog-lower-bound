import DFA.FiniteRows

/-!
# Checking types B, C and D

The order and automorphism formulas are used with the central
denominator cleared. It cancels the diagonal outer factor in type D,
including in the triality case.
-/

namespace DFA.Verification.Indices
open Catalogue

variable {q f t o b i : ℕ} {minus odd : Bool}

theorem symplectic_checked (p : primePower q f) (rank : 2≤t)
    (size : Nat.gcd 2 (q-1)*o=q^(t^2)*evenPart q t)
    (out : b=sympOuter q f t) (data : (Family.symplectic q f t odd).indices o b i) :
    Checked o b i := by
  obtain ⟨special,idx⟩ := data
  have q2 := p.field.two
  have a := even_part_lo q2 (show 1≤t by omega)
  have z := Nat.gcd_le_left (q-1) (by decide : 0<2)
  have lo := order_lower q2 size le_rfl (by omega)
  have hi : o≤q^(2*t^2+t) := order_upper q2 size
    (Nat.gcd_pos_of_pos_left _ (by decide)) (even_product q t) (by nlinarith)
  by_cases eq : q=2
  · subst q
    have start := special rfl
    have five : 5≤t^2 := by nlinarith
    have big := (pow_five q2 five).trans lo.le
    have f1 := prime_field p (by decide)
    subst f
    have one : b=1 := by
      rw [out,sympOuter,if_neg (by omega)]
      decide
    have low : 2^(2*t-2) ≤ i := by
      apply (binary_symp rank).trans
      simpa [symplectic] using idx
    refine ⟨big,?_,.binarySymplectic t start (by rwa [one,mul_one]) low⟩
    by_cases small : t=3
    · subst t
      exact .small (hi.trans (by decide)) (.inl ⟨by omega,by omega⟩)
    exact .binarySymplectic t (by omega) ⟨by omega,hi⟩ (by omega) low
  have q3 : 3≤q := by omega
  have four : 4 ≤ t^2 := by nlinarith
  have big : 32 ≤ o := (show 32≤3^4 by decide).trans
    (((Nat.pow_le_pow_left q3 _).trans (Nat.pow_le_pow_right (by omega) four)).trans lo.le)
  have ob := out.le.trans (symp_outer_le q2 t f)
  have low := (symplectic_lower q3 rank odd).trans idx
  exact ⟨big,.symplectic q f t p.field rank q3 ⟨lo,hi⟩ ob low,
    .symplectic q t q3 rank (by rw [pow_succ]; exact Nat.mul_le_mul hi (ob.trans p.twice)) low⟩

lemma twelve (p : primePower q f) : 12*f ≤ q^4 := by
  have q2 := p.field.two
  have high : 8 ≤ q^3 := Nat.pow_le_pow_left q2 3
  rw [show 12*f=6*(2*f) by ring,show (4:ℕ)=3+1 by decide,pow_succ]
  exact Nat.mul_le_mul (by omega) p.twice

lemma orth_product (q2 : 2≤q) (rank : 4≤t)
    (size : orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1))) :
    orthCenter q t minus*o ≤ 2*q^(2*t^2-t) := by
  have fact : orthFactor q t minus ≤ 2*q^t := by
    have p := power_two q2 (show 1≤t by omega)
    unfold orthFactor
    split <;> omega
  have exp : 2*t^2-t = t*(t-1)+(t+(t-1)*(t-1+1)) := by
    rw [Nat.sub_add_cancel (by omega),Nat.mul_sub_left_distrib,Nat.sub_mul,
      mul_one,one_mul,pow_two]
    have le : t≤t*t := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [size]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul fact (even_product q (t-1)))).trans
  rw [exp,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem orthogonal_checked (p : primePower q f) (rank : 4≤t)
    (size : orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)))
    (out : b=orthOuter q f t minus) (data : (Family.orthogonal q f t minus).indices o b i) :
    Checked o b i := by
  have base := p.field.two
  obtain ⟨lo,up⟩ := orth_conditions p rank size out
  have low := (orthogonal_lower base rank minus).trans data
  have prod := orth_product base rank size
  have z : 0<orthCenter q t minus := Nat.gcd_pos_of_pos_left _ (by decide)
  have big := (pow_five base (show 5 ≤ t*(t-1) by
    have := Nat.mul_le_mul rank (show 3≤t-1 by omega); omega)).trans lo.le
  have hi : o ≤ q^(2*t^2-t+1) := by
    rw [pow_succ',Nat.mul_comm q]
    exact (Nat.le_mul_of_pos_left _ z).trans
      (prod.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ base))
  refine ⟨big,.orthogonal q f t p.field rank ⟨lo,hi⟩ up low,
    .orthogonal q t base rank ?_ low⟩
  let g := if t=4 ∧ minus=false then 6 else 2
  have graph : g≤6 := by unfold g; split <;> decide
  calc
    _ = orthCenter q t minus*o*(g*f) := by rw [out,orthOuter]; unfold g; ring
    _ ≤ 2*q^(2*t^2-t)*(6*f) := Nat.mul_le_mul prod (Nat.mul_le_mul_right _ graph)
    _ = q^(2*t^2-t)*(12*f) := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (twelve p)

end DFA.Verification.Indices
