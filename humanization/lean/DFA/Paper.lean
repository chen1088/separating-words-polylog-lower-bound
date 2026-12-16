import DFA.Structure
import DFA.Cited
import DFA.SmallImage
/-!
# Statements of the paper

These theorems have no group-theoretic arguments. All mathematical
imports from outside Lean used here are listed in DFA.Cited.
The direction from the classification to the order and diameter
estimates is proved in the modules imported by DFA.Structure.
-/

namespace DFA
noncomputable section
open Real Filter Verification
universe u

/-- The group note, Proposition on the degree of a faithful action. -/
theorem simple_degree : DegreeBound 16 :=
  Cited.finiteSimpleGroups.standard.degree

/-- The form of S. Kohl's Theorem 1 (2003) used here. -/
theorem kohl : Reference.Kohl :=
  Cited.finiteSimpleGroups.standard.kohl

/-- The transitive estimate used in the diameter recursion, proved
from the same models and classification data. -/
theorem transitive_diameter : DiameterProof.TransitiveEstimate :=
  DiameterProof.transitive_estimate kohl simple_degree

/-- The alternating-group case of Helfgott and Seress (2014), with
signed generators. The deduction uses no minimum-index tables. -/
theorem helfgott_seress : Reference.HelfgottSeress :=
  helfgott_seress_from_structure Cited.finiteSimpleGroups.standard

/-- The positive permutation identity at powers of two. -/
theorem permutation_bound : SharpInput 4 :=
  from_structure Cited.finiteSimpleGroups.standard

/-- Theorem 1.2, for both shortest lengths. The explicit transfer
inequalities at every degree at least two are in pair_shortest_transfer. -/
theorem identity_lengths :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
      hS k ≤ hT k ∧ (hT k : ℝ) ≤ exp (C * log k ^ 4 * log (log k)) :=
  permutation_bound.real_lengths

/-- One pair works from every start in every automaton of at most k states. -/
theorem balanced_identities :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      (x.length:ℝ) ≤ exp (C * log k ^ 4 * log (log k)) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y :=
  permutation_bound.real_identities

/-- Integral form of the estimate in Section 15.2. -/
theorem integer_separation : SharpConclusion 4 :=
  sharp_inverse (by decide) permutation_bound

/-- Theorem 1.1, with the usual acceptance predicate of Mathlib's DFA. -/
theorem separation_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  permutation_bound.witnesses

/-- The same estimate for the fixed computable sequence Search.pair.
Search.bounds and Search.le_card relate its price to the exact maximum
and to every separating automaton. -/
theorem family_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Search.states n:ℝ) ∧
      Search.states n ≤ separationNumber n := by
  obtain ⟨c,pos,N,h⟩ := real_lower_bound (f:=Search.states)
    (Search.states_sharp integer_separation)
  exact ⟨c,pos,N+2,fun n hn => ⟨h n (by omega),(Search.bounds (by omega : 2≤n)).2⟩⟩

/-- One sequence of balanced pairs works for every fixed real exponent. -/
theorem family_superpolylog (a : ℝ) :
    Tendsto (fun n : ℕ => (Search.states n:ℝ)/(log n)^a) atTop atTop :=
  (permutation_bound.ratios a).1

/-- Theorem 1.1, divergence for the exact-length maximum. -/
theorem superpolylog (a : ℝ) :
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop :=
  (permutation_bound.ratios a).2

/-- For any fixed positive integer a, all words through the indicated
length have large rank in every separator of one balanced pair. -/
theorem short_word_ranks (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, z.length ≤ a * (Nat.log 2 n / (a+2)) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (wordRank A z : ℝ) :=
  permutation_bound.large_images a ha

end
end DFA
