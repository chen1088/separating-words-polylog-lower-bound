import DFA.OrderLists
import DFA.ScaledCalendar
import DFA.CubicDiameter
import DFA.RankQuotient
import DFA.PrefixImages

/-!
# Shorter positive identities and separation of binary words

All external group data are ordinary hypotheses. The main statements
are theorems of the form "given these inputs, ...". No extension of
the Lean environment by additional axioms is needed.
-/

namespace DFA.Cubic
noncomputable section
open Real Filter Verification Assembly DiameterProof.Cubic
universe u

structure Inputs : Prop where
  tables : Tables
  products : Linear.TwoClasses
  length : Descent.PrimitiveLength

theorem simple_degree (h : Coverage) : DegreeBound 16 := h.standard.degree

theorem kohl (h : Coverage) : Reference.Kohl := h.standard.kohl

theorem order_count (h : OrderCoverage) : Assembly.OrderList := h.orders

theorem alternating (h : Coverage) (len : Descent.PrimitiveLength) :
    ∃ c : ℕ, AlternatingDiameter c :=
  alternating_diameter (kohl h) (simple_degree h) len.weaken (alternating_quotients (kohl h))

/-- The transitive bound needs neither the conjugacy class theorem
nor the extra order formulas used in the list of inverse candidates. -/
theorem transitive_groups (h : Coverage) (len : Descent.PrimitiveLength) :
    ∃ C : ℕ, ∀ (F : Type) [Fintype F] [DecidableEq F] (P : Set (Equiv.Perm F)),
      DiameterProof.Connects P → DiameterProof.Within P (2^(C*DiameterProof.bits (Fintype.card F)^3)) :=
  transitive_diameter (kohl h) (simple_degree h) len.weaken (alternating_quotients (kohl h))

theorem diameter_input (h : Coverage) (len : Descent.PrimitiveLength) :
    ∃ c : ℕ, Assembly.CubeBound c := by
  obtain ⟨c,d⟩ := alternating h len
  exact ⟨c,fun j n lo up => d n j (by omega) up⟩

variable (h : Inputs)
include h

/-- Dyadic permutation bound. Word length has a cubic logarithm. -/
theorem permutation_bound : SharpInput 3 := by
  obtain ⟨c,d⟩ := diameter_input h.tables.blocks h.length
  -- The revised simultaneous gate also applies to this earlier estimate.
  letI : Fact OrderList := ⟨order_count h.tables.numbers⟩
  exact scaled_input (simple_degree h.tables.blocks)
    (Reference.outer_of_kohl (kohl h.tables.blocks)) d

/-- Theorem 1.2, for both shortest lengths. The explicit transfer
inequalities at every degree at least two are in pair_shortest_transfer. -/
theorem identity_lengths :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
      hS k ≤ hT k ∧ (hT k : ℝ) ≤ exp (C * log k ^ 3) :=
  (permutation_bound h).real_lengths

/-- One pair works from every start in every automaton of at most k states. -/
theorem balanced_identities :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      (x.length:ℝ) ≤ exp (C * log k ^ 3) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y :=
  (permutation_bound h).real_identities

/-- Integral form of the estimate in Section 15.2. -/
theorem integer_separation : SharpConclusion 3 :=
  sharp_inverse (by decide) (permutation_bound h)

/-- Theorem 1.1, with the usual acceptance predicate of Mathlib's DFA. -/
theorem separation_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n)^(1/3:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  (permutation_bound h).witnesses

/-- The same estimate for the fixed computable sequence Search.pair.
Search.bounds and Search.le_card relate its price to the exact maximum
and to every separating automaton. -/
theorem family_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (c * (log n)^(1/3:ℝ)) ≤ (Search.states n:ℝ) ∧
      Search.states n ≤ separationNumber n := by
  obtain ⟨c,pos,N,h⟩ := real_lower_bound (f:=Search.states)
    (Search.states_sharp (integer_separation h))
  exact ⟨c,pos,N+2,fun n hn => ⟨h n (by omega),(Search.bounds (by omega : 2≤n)).2⟩⟩

/-- One sequence of balanced pairs works for every fixed real exponent. -/
theorem family_superpolylog (a : ℝ) :
    Tendsto (fun n : ℕ => (Search.states n:ℝ)/(log n)^a) atTop atTop :=
  ((permutation_bound h).ratios a).1

/-- Theorem 1.1, divergence for the exact-length maximum. -/
theorem superpolylog (a : ℝ) :
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop :=
  ((permutation_bound h).ratios a).2

/-- For any fixed positive integer a, all words through the indicated
length have large rank in every separator of one balanced pair. -/
theorem short_word_ranks (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, z.length ≤ a * (Nat.log 2 n / (a+2)) →
        exp (c * (log n)^(1/3:ℝ)) ≤ (wordRank A z : ℝ) :=
  (permutation_bound h).large_images a ha

end
end DFA.Cubic
