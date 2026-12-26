import SWP.S02Identities.AllTables

/-! # A.17 and the permutation bound in Theorem 2.1 -/

namespace SWP
open PositiveWalk DyadicCalendar

/-- A.17 (Bucić, He and Kučerák, Theorem 1, https://hexagonmath.org/pdf/2612.04299v2).
The action identifies the table with the full alternating group on d points.
CosetWords.diam maximizes signed word length over generating lists.
We round the uniform exponent up to a positive integer. -/
def PolynomialAlternatingDiameter : Prop :=
  ∃ c : Nat, 0 < c ∧ ∀ {n d : Nat} {G : FinGroup n} (A : Support.Action G d),
    3 ≤ d → Pure.Alternating A → CosetWords.diam G ≤ d ^ c

/-- For groups of degree at most 2^r the diameter contributes at most c*r
to the binary logarithm. The cutoff 10 comes from Corollary 2.6. -/
theorem PolynomialAlternatingDiameter.upper (h : PolynomialAlternatingDiameter) :
    ∃ c : Nat, ∀ r : Nat, AllTables.Upper (2 ^ r) (c * r) := by
  obtain ⟨c, _, bound⟩ := h
  refine ⟨c, ?_⟩
  intro r n d G A low le alt
  apply ceilLog_le.mpr
  rw [Nat.mul_comm c r, Nat.pow_mul]
  exact Nat.le_trans (bound A (Nat.le_trans (by decide : 3 ≤ 10) low) alt)
    (Nat.pow_le_pow_left le c)

/-- The two terms in Corollary 2.6 are quadratic and linear in r. -/
theorem PolynomialAlternatingDiameter.short (h : PolynomialAlternatingDiameter)
    {C : Nat} (input : Series.ProductInput) (tables : AllTables.Uniform C) :
    ShortPermutationIdentities := by
  obtain ⟨c, upper⟩ := h.upper
  refine ⟨(2 * (90 + C)) * (1 + c), 1, ?_⟩
  intro r hr
  have big : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have le := AllTables.via_upper big (ceilLog_spec _).1 (upper r) input (tables _ big)
  have fit : ceilLog (2 ^ r) ≤ r := ceilLog_le.mpr (Nat.le_refl _)
  have sq : r ≤ r * r := Nat.le_mul_of_pos_right _ hr
  have size := Nat.add_le_add (Nat.mul_le_mul fit fit) (Nat.mul_le_mul_left c sq)
  have cost := Nat.le_trans le (Nat.mul_le_mul_left _ size)
  have coeff : (2 * (90 + C)) * (r * r + c * (r * r)) =
      (2 * (90 + C)) * (1 + c) * (r * r) := by
    rw [Nat.mul_assoc (2 * (90 + C)), Nat.add_mul, Nat.one_mul]
  rw [coeff] at cost
  obtain ⟨u, v, id, hu, hv⟩ := (hS_spec (2 ^ r)).1
  exact ⟨u, v, id, hu.trans hv.symm, Nat.le_trans (Nat.le_of_eq hu) (ceilLog_le.mp cost)⟩

end SWP
