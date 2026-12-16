import DFA.ClassicalIndices
import DFA.OrderProducts

/-!
# The finite entries and the projective line

The finite comparison is reduced inside the kernel on the list of
orders and the list of degrees, in the same order as Appendix A.
-/

namespace DFA.Verification.Indices
open Catalogue

def Checked (o b i : ℕ) := 32≤o ∧ Row o b i ∧ ActionRow (o*b) i

variable {o b i q f : ℕ}

private abbrev finiteTest (A m : ℕ) :=
  (A≤1440 ∧ 5≤m) ∨ (A≤40320 ∧ 7≤m) ∨ (A≤2^18 ∧ 11≤m) ∨
  (A≤2^24 ∧ 22≤m) ∨ (A≤2^28 ∧ 24≤m) ∨ (A≤2^48 ∧ 256≤m) ∨
  (A≤2^181 ∧ 2^14≤m)

theorem finite_checked (data : Family.finite.indices o b i) : Checked o b i := by
  have all : ∀ x ∈ finiteCases.zip finiteMinima, 32≤x.1.1 ∧ x.1.1≤2^256 ∧ x.1.2≤4 ∧
      finiteTest (x.1.1*x.1.2) x.2 := by decide
  obtain ⟨m,item,le⟩ := data
  obtain ⟨lo,hi,out,price⟩ := all _ item
  change 32 ≤ o at lo
  refine ⟨lo,.small hi (.inl ⟨by omega,out⟩),.finite ?_⟩
  change finiteTest (o*b) m at price
  unfold finiteTest at price
  omega

lemma prime_field (p : primePower q f) (prime : q.Prime) : f=1 := by
  obtain ⟨pos,a,h,e⟩ := p
  have dv : a ∣ q := by rw [e]; exact dvd_pow_self _ pos.ne'
  have eq := (Nat.prime_dvd_prime_iff_eq h prime).mp dv
  rw [eq] at e
  exact (Nat.pow_right_injective prime.two_le) (e.symm.trans (pow_one _).symm)

lemma pow_five (q2 : 2≤q) {n : ℕ} (big : 5≤n) : 32 ≤ q^n :=
  (show 32≤2^5 by decide).trans
    ((Nat.pow_le_pow_left q2 5).trans (Nat.pow_le_pow_right (by omega) big))

theorem line_checked (p : primePower q f) (start : 8≤q)
    (size : Nat.gcd 2 (q-1)*o=q*(q^2-1)) (out : b=Nat.gcd 2 (q-1)*f)
    (data : (Family.line q f).indices o b i) : Checked o b i := by
  have le := Nat.gcd_le_left (q-1) (by decide : 0<2)
  have lo := size.ge.trans (Nat.mul_le_mul_right o le)
  have up := out.le.trans (Nat.mul_le_mul_right _ le)
  have hi : o≤q^3 := order_upper p.field.two (u:=1) (m:=q^2-1)
    (by simpa using size) (Nat.gcd_pos_of_pos_left _ (by decide))
    (by omega : q^2-1≤q^2) (by decide)
  have a : q≤ i := by
    obtain ⟨_,deg⟩ := data
    split at deg <;> omega
  have high : 64≤q^2 := Nat.pow_le_pow_left start 2
  have big := projective_lower start lo
  refine ⟨by omega,.projectiveLine q f p.field start ⟨lo,hi⟩ up a,
    .projective q (by omega) ?_ a⟩
  rw [show (4:ℕ)=3+1 by decide,pow_succ]
  exact Nat.mul_le_mul hi (up.trans p.twice)

end DFA.Verification.Indices
