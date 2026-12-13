import DFA.ExceptionalIndices

/-!
# Checking the exceptional action and order rows
-/

namespace DFA.Verification.Indices
open Catalogue
variable {q f o b i n w : ℕ}

lemma exceptional_checked (p : primePower q f) (big : 32≤o) (row : exceptional q n w)
    (upper : o≤q^w) (out : (b≤f ∧ q<o) ∨ (b≤6*f ∧ q^6<o))
    (deg : q^n ≤ i) : Checked o b i := by
  have base := p.field.two
  have bound : b≤6*f := by omega
  have sq : 4 ≤ q^2 := Nat.pow_le_pow_left base 2
  have high : b ≤ q^3 := by
    apply bound.trans
    rw [show 6*f=3*(2*f) by ring,show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul (by omega) p.twice
  exact ⟨big,.exceptionalType q f n w p.field row upper out deg,
    .exceptionalType q n w base row (by rw [pow_add]; exact Nat.mul_le_mul upper high) deg⟩

theorem lie_checked (p : primePower q f) (e : Exceptional)
    (size : e.center q*o=q^e.characteristic*value q e.factors)
    (out : b=e.center q*e.multiplier q*f) (data : lie q e ≤ i) : Checked o b i := by
  have base := p.field.two
  obtain ⟨_,center,outer⟩ := e.constants q
  obtain ⟨exp,lo,_⟩ := e.exponents
  have low := order_lower base size exp (center.trans_lt (lo.trans_le (factor_bounds base _).1))
  have big := (pow_five base (by decide : 5≤6)).trans low.le
  exact exceptional_checked p big (column e q) (lie_order base e size)
    (.inr ⟨out.le.trans (Nat.mul_le_mul_right _ outer),low⟩) ((lie_lower base e).trans data)

lemma rank_one_checked (p : primePower q f) (base : 8≤q) (pow : 2≤n)
    (size : o=q^n*(q^n+1)*(q-1)) (out : b=f)
    (row : exceptional q n w) (high : n+(n+1)≤w)
    (data : q^n+1 ≤ i) : Checked o b i := by
  have first : 64 ≤ q^n := (Nat.pow_le_pow_left base 2).trans
    (Nat.pow_le_pow_right (by omega) pow)
  have lower : q^n ≤ o := by
    rw [size]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have strong : q<q^n := by
    have : q^2≤q^n := Nat.pow_le_pow_right (by omega) pow
    exact lt_of_lt_of_le (by nlinarith) this
  have upper := (rank_one_orders (by omega : 1≤n) p size out).2.trans
    (Nat.pow_le_pow_right (by omega) high)
  exact exceptional_checked p (by omega) row upper (.inl ⟨out.le,strong.trans_le lower⟩)
    (by omega)

theorem suzuki_checked (p : primePower q f)
    (size : o=q^2*(q^2+1)*(q-1)) (out : b=f) (base : 8≤q) (idx : q^2+1 ≤ i) :
    Checked o b i :=
  rank_one_checked p base le_rfl size out (w:=6) (.inl ⟨rfl,rfl,base⟩) (by decide) idx

theorem ree_checked (p : primePower q f)
    (size : o=q^3*(q^3+1)*(q-1)) (out : b=f) (base : 27≤q) (idx : q^3+1 ≤ i) :
    Checked o b i :=
  rank_one_checked p (by omega) (by decide : 2≤3) size out (w:=8)
    (.inr (.inl ⟨rfl,rfl⟩)) (by decide) idx

end DFA.Verification.Indices
