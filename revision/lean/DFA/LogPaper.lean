import DFA.ClassicalRegistry
import DFA.LengthPrimitive

/-!
# A logarithmic saving in the identity length

The only mathematical hypothesis in the main theorems is the
classification data in Verification.Tables. The estimates for
primitive groups and the probabilistic gates are proved here.
-/
namespace DFA.Revision.Paper
noncomputable section
open Real Filter
universe u

variable (h : Verification.Tables)
include h

/-- The saving is already present for permutation identities. -/
theorem permutation_bound : Short hS := by
  let E := ClassicalData.registry h
  have out := Reference.outer_of_kohl (Cubic.kohl h.blocks)
  have series : Descent.CoarseLength := Composition.primitive_series (Cubic.kohl h.blocks)
  exact High.shorter E natural_seeds series (natural_rows series out)

/-- Includes the factor two for balancing. -/
theorem transformation_bound : Short (fun k => 2*hT k) := transfer (permutation_bound h)

/-- Theorem 1.2. The estimate comparing the two minima for every
degree at least two is DFA.pair_shortest_transfer. -/
theorem identity_lengths :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N,
      hS k ≤ hT k ∧ (hT k : ℝ) ≤ exp (C * log k ^ 3 / log (log k)) :=
  Revision.identity_lengths (permutation_bound h)

/-- A single balanced pair gives the same state from every start. -/
theorem balanced_identities :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      (x.length:ℝ) ≤ exp (C * log k ^ 3 / log (log k)) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y :=
  Revision.balanced_identities (permutation_bound h)

theorem integer_separation : Inverted Search.states :=
  invert (transformation_bound h)

/-- Theorem 1.1. The choice of the pair precedes the quantifier
over all complete deterministic binary automata. -/
theorem separation_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  witnesses (permutation_bound h)

/-- One computable sequence and the exact-length extremum. -/
theorem family_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (Search.states n:ℝ) ∧
      Search.states n ≤ separationNumber n := by
  obtain ⟨c,pos,N,p⟩ := (integer_separation h).real_bound
  exact ⟨c,pos,N+2,fun n hn => ⟨p n (by omega),(Search.bounds (by omega : 2≤n)).2⟩⟩

theorem superpolylog (a : ℝ) :
    Tendsto (fun n : ℕ => (Search.states n:ℝ)/(log n)^a) atTop atTop ∧
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop := by
  have weak : SharpInput 3 := by
    obtain ⟨C,N,H⟩ := permutation_bound h
    refine ⟨C,N,fun r hr => ?_⟩
    obtain ⟨b,len,price⟩ := H r hr
    exact len.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right b (gain_pos r)).trans price))
  exact weak.ratios a

/-- The fixed-fraction case of the rank corollary. The same
separator and every short word are covered simultaneously. -/
theorem rank_fraction (α : ℝ) (lo : 0≤α) (hi : α<1) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b=y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, (z.length:ℝ) ≤ α*(log n/log 2) →
        exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (wordRank A z:ℝ) :=
  ranks (permutation_bound h) α lo hi

end
end DFA.Revision.Paper
