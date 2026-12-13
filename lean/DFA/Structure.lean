import DFA.Catalogue
import DFA.Classification
import DFA.ScaledCalendar

/-!
# From standard subgroups and the order formulas to word separation
-/

/-! The full proof from group orders, automorphism orders and standard
subgroups. This version dispenses with minimum permutation degrees. -/
namespace DFA
noncomputable section
open Real Filter Verification
universe u

theorem diameter_from_structure (data : StandardData) : ∃ c, Assembly.DiameterBound c :=
  diameter_from_estimates data.kohl data.degree

theorem helfgott_seress_from_structure (data : StandardData) : Reference.HelfgottSeress :=
  helfgott_seress_of_diameter (diameter_from_structure data)

theorem from_structure (data : StandardData) : SharpInput 4 := by
  obtain ⟨_,d⟩ := diameter_from_structure data
  exact scaled_input data.degree (Reference.outer_of_kohl data.kohl) d

theorem separation_from_structure (data : StandardData) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  (from_structure data).witnesses

theorem superpolylog_from_structure (data : StandardData) (a : ℝ) :
    Tendsto (fun n : ℕ => (Search.states n:ℝ)/(log n)^a) atTop atTop ∧
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop :=
  (from_structure data).ratios a

end
end DFA
