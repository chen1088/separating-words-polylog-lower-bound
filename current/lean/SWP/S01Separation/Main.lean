import SWP.S01Separation.Consequences
import SWP.S05SimpleGroups.RealLieScales
import SWP.S03GroupWords.SimpleGroups.NormalProducts
import SWP.AppendixA.Solvability

/-! # The root and separation bounds with the external inputs listed individually -/
namespace SWP.RootCitations.Appendix

open SWP.PositiveWalk SWP.DyadicCalendar
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.ClassicalGeometry

/- A.1–A.5, before taking integer widths or passing to even order. -/
variable (F : Degree.Family) (two : ∀ {n} (T : FinGroup n), NonabelianSimple T → Readout.Two T)
  (ore : ∀ {n} (T : FinGroup n), NonabelianSimple T → Mixed.Ore T) (width : NormalProducts)
  (schreier : OuterSolvable) (odd : OddOrder)

/- A.6–A.8. The classical names in the A.6 list use the coordinates
of A.11. A.9 and A.10 are the named declarations used in the proof. -/
variable (list : ∃ M E, ModelBounds.ListInput (classicalList F) ModelList.Alt M E)
  (orders : Degree.OrderEstimate F) (degrees : Degree.DegreeEstimate F)

/- A.13–A.16. Each model is already simple by the list convention.
A.17 enters only in the identity lengths and separation theorems. -/
variable (indices : IsometryIndices) (witt : WittExtension) (outer : OuterOrders)
  (classes : ClassNumbers F)

include F two ore width schreier odd list orders degrees indices witt outer classes

theorem inputs : ∃ p : Parameters, @Eq Degree.Family p.lie F ∧ Inputs p := by
  obtain ⟨w,h⟩ := width.integer
  obtain ⟨M,E,l⟩ := list
  obtain ⟨C,o⟩ := orders.integer
  obtain ⟨K,d⟩ := degrees.integer orders.field_size
  exact ⟨⟨F,M,E,K,C,w⟩,rfl,⟨⟨two,ore,h,schreier.schreier,odd.even ore⟩,⟨l,o,d⟩,indices,witt,outer,classes⟩⟩

/-- Lemma 8.24, with all choices before the scale and generating pair. -/
theorem root_length :
    ∃ (p : Parameters) (D : Nat), @Eq Degree.Family p.lie F ∧ Uniform p D ∧
      ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k →
        Real.log (RootWords.limit k D) ≤ M * (Real.logb 2 k)^2 := by
  obtain ⟨p,e,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  obtain ⟨D,h⟩ := a.root_length
  exact ⟨p,D,e,h⟩

/-- Lemma 6.20 with the exponent chosen before the group and scale. -/
theorem models :
    ∃ c, ∀ k m (T : FinGroup m), NonabelianSimple T →
      (∃ d, Section.Degree T d ∧ d ≤ k) →
        ∃ b, ∃ Y : Fin b → Fin m, ModelProbes.Ready T k c Y := by
  obtain ⟨_,_,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  exact a.models

/-- Theorem 6.1 for any collection, measured using its own diameter. -/
theorem reduction :
    ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k → ∀ C : ∀ d, Table (Fin d) → Prop,
      Reduce.Small k C → (∀ d t, C d t → PermTable t) →
      ∃ Δ, Reduce.Diameter C Δ ∧ ∃ u v : Word,
        u ≠ v ∧ Balanced u v ∧ u.length = v.length ∧ 0 < u.length ∧
        (∀ d t, C d t → ∀ x, run t x u = run t x v) ∧
        Real.log u.length ≤ M * ((Real.logb 2 k)^2 + Real.log Δ) := by
  obtain ⟨_,_,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  exact a.reduction

/-- Corollary 2.6 before applying the alternating diameter estimate. -/
theorem diameter_input :
    ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k → ∃ L : ℝ, AllTables.LogMaximum k L ∧
      Real.log (hS k) ≤ M * ((Real.logb 2 k)^2 + L) := by
  obtain ⟨_,_,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  exact a.diameter_input

/-- Theorem 2.1, applying A.17 to Corollary 2.6. -/
theorem identity_lengths (bhk : PolynomialAlternatingDiameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Nat, 2 ≤ k →
      max (Real.log (hS k)) (Real.log (hT k)) ≤ C * (Real.log k)^2 := by
  obtain ⟨_,_,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  exact a.identity_lengths bhk

/-- Theorem 1.1 for every sufficiently large length, measured by the
minimum number of states in a separating DFA. -/
theorem separation (bhk : PolynomialAlternatingDiameter) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ x y : Word, x.length = n ∧ y.length = n ∧ x ≠ y ∧ Balanced x y ∧
        Real.exp (C * Real.sqrt (Real.log n)) ≤ (sep x y : ℝ) := by
  obtain ⟨_,_,a⟩ :=
    inputs F two ore width schreier odd list orders degrees indices witt outer classes
  exact a.separation bhk

end SWP.RootCitations.Appendix
