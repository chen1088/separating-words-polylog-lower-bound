import DFA.MainResults
import DFA.TransitiveDiameter

/-!
# From finite simple group data to the DFA lower bound
-/

/-! A route from the simple group data alone. In particular the
alternating-group diameter estimate is now a conclusion. -/
namespace DFA
noncomputable section
open Real Filter DiameterProof Verification
universe u

theorem diameter_from_estimates (order : Reference.Kohl) (degrees : DegreeBound 16) :
    ∃ c, Assembly.DiameterBound c :=
  diameter_of_transitive (transitive_estimate order degrees)

theorem helfgott_seress_of_diameter (h : ∃ c, Assembly.DiameterBound c) :
    Reference.HelfgottSeress := by
  obtain ⟨c,d⟩ := h
  refine ⟨3^4*7*((c:ℝ)+1),by positivity,256,?_⟩
  intro n big X gen g
  obtain ⟨w,eq,len,letters⟩ := d (Nat.clog 2 n) n (by omega)
    (Nat.le_pow_clog (by decide) _) X gen g
  exact ⟨w,eq,length_bound big len,letters⟩

theorem diameter_from_data (data : SimpleGroupData) : ∃ c, Assembly.DiameterBound c :=
  diameter_from_estimates data.kohl (data.degree.weaken (by decide))

theorem helfgott_seress_from_data (data : SimpleGroupData) : Reference.HelfgottSeress :=
  helfgott_seress_of_diameter (diameter_from_data data)

theorem from_classification (data : SimpleGroupData) : SharpInput 4 := by
  obtain ⟨_,d⟩ := diameter_from_data data
  exact input_from_tables data d

theorem separation_from_classification (data : SimpleGroupData) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (Fintype.card σ:ℝ) :=
  (from_classification data).witnesses

theorem superpolylog_from_classification (data : SimpleGroupData) (a : ℝ) :
    Tendsto (fun n : ℕ => (separationNumber n:ℝ)/(log n)^a) atTop atTop :=
  ((from_classification data).ratios a).2

end
end DFA
