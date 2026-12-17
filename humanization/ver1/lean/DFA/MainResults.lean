import DFA.Automata
import DFA.GrowthLimits
import DFA.IdentityBounds
import DFA.TableChecks
import DFA.DiameterReference

/-!
# Positive identities and separation by finite automata
-/

/-! End-to-end statements in terms of ordinary real logarithms and
Mathlib's definition of acceptance by a deterministic finite automaton. -/
namespace DFA
noncomputable section
open Real Filter
universe u

/-- A single sequence of pairs works for all fixed real exponents. -/
theorem SharpInput.ratios (h : SharpInput 4) (a : ℝ) :
    Tendsto (fun n : ℕ => (Search.states n:ℝ)/(log n)^a) atTop atTop ∧
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop := by
  have growth := lower_bound_of_permutation_input h.qualitative
  exact ⟨(Search.states_growth growth).tendsto a,growth.tendsto a⟩

theorem SharpInput.witnesses (h : SharpInput 4) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Fintype.card σ:ℝ) := by
  obtain ⟨c,p,N,large⟩ := real_lower_bound (f:=Search.states)
    (Search.states_sharp (sharp_inverse (by decide) h))
  refine ⟨c,p,N+2,?_⟩
  intro n hn
  have two : 2 ≤ n := by omega
  obtain ⟨d,l,r,same⟩ := Search.pair_valid two
  refine ⟨_,_,d,l,r,same,?_⟩
  intro σ _ A sep
  exact (large n (by omega)).trans (by exact_mod_cast Search.le_card A two sep)

/-- Maróti, Kohl and Helfgott–Seress, with their constants and the
quantification over actions and generating sets made explicit. -/
theorem from_references (m : Reference.Maroti) (k : Reference.Kohl)
    (h : Reference.HelfgottSeress) : SharpInput 4 := by
  obtain ⟨_,d⟩ := Reference.diameter_of_helfgott_seress h
  exact direct_input (Reference.primitive_of_maroti m) (Reference.outer_of_kohl k) d

/-- The second proof replaces the first two references with numerical
data on the families of finite simple groups. -/
theorem from_tables (data : Verification.SimpleGroupData)
    (h : Reference.HelfgottSeress) : SharpInput 4 := by
  obtain ⟨_,d⟩ := Reference.diameter_of_helfgott_seress h
  exact Verification.input_from_tables data d

/-- Both shortest lengths of Theorem 1.2, at all sufficiently large degrees. -/
theorem SharpInput.real_lengths (h : SharpInput 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
      hS k ≤ hT k ∧ (hT k : ℝ) ≤ exp (C * log k ^ 4 * log (log k)) := by
  classical
  obtain ⟨C, pos, N, all⟩ := SharpInput.real_identities.{0} h
  refine ⟨C, pos, N+2, ?_⟩
  intro k hk
  obtain ⟨x, y, ne, len, _, size, acts⟩ := all k (by omega)
  have law : TransformationLaw k x y := by
    apply law_iff_automata.mpr
    intro M
    rw [mem_accepts, mem_accepts, acts (Fin k) M (Fintype.card_fin k).le]
  have least : hT k ≤ x.length :=
    Nat.find_min' (transformation_exists k) ⟨x, y, ne, rfl, len.symm, law⟩
  exact ⟨(shortest_transfer (k := k) (by omega)).1,
    le_trans (by exact_mod_cast least : (hT k : ℝ) ≤ (x.length : ℝ)) size⟩

theorem separation_of_references (m : Reference.Maroti) (k : Reference.Kohl)
    (h : Reference.HelfgottSeress) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  (from_references m k h).witnesses

theorem superpolylog_of_references (m : Reference.Maroti) (k : Reference.Kohl)
    (h : Reference.HelfgottSeress) (a : ℝ) :
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop :=
  ((from_references m k h).ratios a).2

end
end DFA
