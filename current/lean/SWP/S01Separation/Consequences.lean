import SWP.S08OrbitComparisons.Root.Length
import SWP.AppendixA.AlternatingDiameter

/-! # Corollary 2.6 and Theorems 2.1 and 1.1 from the root solution -/
namespace SWP.RootCitations.Inputs

open SWP.DyadicCalendar SWP.External
variable {p : Parameters}

/-- The diameter-input bound uses no bound on the diameter of an
alternating group. -/
theorem diameter_input (inp : Inputs p) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k → ∃ L : ℝ, AllTables.LogMaximum k L ∧
      Real.log (hS k) ≤ M * ((Real.logb 2 k)^2 + L) := by
  obtain ⟨_,tables⟩ := inp.tables
  exact AllTables.diameter_input_real generalized_palfy_wolf tables

theorem permutations (inp : Inputs p) (bhk : PolynomialAlternatingDiameter) : ShortPermutationIdentities := by
  obtain ⟨_,tables⟩ := inp.tables
  exact bhk.short generalized_palfy_wolf tables

theorem identity_lengths (inp : Inputs p) (bhk : PolynomialAlternatingDiameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Nat, 2 ≤ k →
      max (Real.log (hS k)) (Real.log (hT k)) ≤ C * (Real.log k)^2 :=
  identity_lengths_of_permutations (inp.permutations bhk)

theorem separation (inp : Inputs p) (bhk : PolynomialAlternatingDiameter) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ x y : Word, x.length = n ∧ y.length = n ∧ x ≠ y ∧ Balanced x y ∧
        Real.exp (C * Real.sqrt (Real.log n)) ≤ (sep x y : ℝ) :=
  separation_of_permutations (inp.permutations bhk)

end SWP.RootCitations.Inputs
