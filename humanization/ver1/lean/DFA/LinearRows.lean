import DFA.FiniteRows

/-!
# Checking the linear and unitary rows from their order polynomials
-/

namespace DFA.Verification.Indices
open Catalogue

variable {q f d o b i : ℕ} {tw : Bool}

lemma linear_high (base : 2≤q) (rank : 3≤d) (lo : linearLower q d o) :
    32≤o ∧ (3≤q → 256<o) := by
  by_cases hd : d=3
  · obtain ⟨q3,bound⟩ := lo.2.1 hd
    have x : 27≤q^3 := Nat.pow_le_pow_left q3 3
    have y : 9≤q^2 := Nat.pow_le_pow_left q3 2
    have e := (Nat.mul_le_mul (Nat.mul_le_mul x (show 8≤q^2-1 by omega))
      (show 26≤q^3-1 by omega)).trans bound
    exact ⟨by omega,fun _ => by omega⟩
  have sq := Nat.mul_le_mul (show 4≤d by omega) (show 3≤d-1 by omega)
  have degree : 6≤d*(d-1)/2 := by omega
  have h := lo.1
  refine ⟨(pow_five base (show 5≤d*(d-1)/2 by omega)).trans h.le,?_⟩
  intro q3
  exact ((show 256 ≤ 3^6 by decide).trans ((Nat.pow_le_pow_left q3 _).trans
    (Nat.pow_le_pow_right (by omega) degree))).trans_lt h

lemma linear_ceilings (p : primePower q f) (rank : 3≤d)
    (size : linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d)
    (out : b=2*linearCenter q tw d*f) : o≤q^(d^2-1) ∧ o*b≤q^(d^2) := by
  have bound := size.le.trans (product_bound p.field.two tw (show 1≤d by omega))
  have pos := (linear_center_bounds p.field.two tw rank).1
  refine ⟨(Nat.le_mul_of_pos_left _ pos).trans bound,?_⟩
  calc
    _ = linearCenter q tw d*o*(2*f) := by rw [out]; ring
    _ ≤ q^(d^2-1)*q := Nat.mul_le_mul bound p.twice
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

lemma binary_checked (rank : 5≤d) (big : 32≤o)
    (size : linearCenter 2 false d*o=2^(d*(d-1)/2)*linearPart 2 false d)
    (out : b=2*linearCenter 2 false d*1) (idx : points 2 d ≤ i) :
    Checked o b i := by
  have c : linearCenter 2 false d=1 := by simp [linearCenter,linearFactor]
  rw [c,one_mul] at size
  rw [c,mul_one,mul_one] at out
  have bound := binary_bound (show 3≤d by omega)
  change 64*(2^(d*(d-1)/2)*linearPart 2 false d) ≤ _ at bound
  rw [← size] at bound
  have degree : 2^d ≤ i+1 := by simp [points] at idx; omega
  refine ⟨big,.binaryLinear d rank ⟨by omega,by omega⟩ out.le degree,
    .binary d rank ?_ degree⟩
  rw [out]
  omega

theorem linear_checked (p : primePower q f) (rank : 3≤d) (start : d=3 → 3≤q)
    (size : linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d)
    (out : b=2*linearCenter q tw d*f) (data : (Family.linear q f d tw).indices o b i) :
    Checked o b i := by
  have base := p.field.two
  obtain ⟨lo,up⟩ := linear_conditions p rank start size out
  obtain ⟨big,bigger⟩ := linear_high base rank lo
  obtain ⟨hi,aut⟩ := linear_ceilings p rank size out
  cases tw with
  | false =>
    obtain ⟨normal,idx⟩ := data
    by_cases q2 : q=2
    · subst q
      have f1 := prime_field p (by decide)
      subst f
      exact binary_checked (normal rfl) big size out idx
    have q3 : 3≤q := by omega
    have low := (points_lower base (show 1≤d by omega)).trans idx
    refine ⟨big,?_,.linear q d q3 rank aut low⟩
    by_cases usual : 4≤q ∨ 5≤d
    · exact .linear q f d p.field (by omega) ⟨lo,hi⟩ up low
    have strong := bigger q3
    have eq : q=3 := by omega
    subst q
    have f1 := prime_field p (by decide)
    subst f
    have sq := Nat.pow_le_pow_left (show d≤4 by omega) 2
    have bound : o≤3^15 := hi.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact .small (bound.trans (by decide)) (.inr ⟨strong,by omega⟩)
  | true =>
    change unitary q d ≤ i at data
    by_cases rare : d=3 ∧ q=5
    · obtain ⟨rfl,rfl⟩ := rare
      have f1 := prime_field p (by decide)
      subst f
      have strong := bigger (by decide)
      change 50 ≤ i at data
      exact ⟨big,.small (hi.trans (by decide)) (.inr ⟨strong,by omega⟩),
        .finite (.inr (.inr (.inr (.inl ⟨aut.trans (by decide),by omega⟩))))⟩
    have low := (unitary_lower base rank rare).trans data
    have upper := hi.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    exact ⟨big,.unitary q f d p.field rank ⟨lo,upper⟩ up low,
      .unitary q d base rank aut low⟩

end DFA.Verification.Indices
