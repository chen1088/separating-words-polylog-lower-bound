import DFA.MatrixSpan

/-!
# Short linear combinations for the matrix units

A choice of basis in the linear span leaves at most d² terms.
This matters for the depth of the subsequent summation.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Submodule Finset
variable {F I K : Type} [Field F] [Fintype I] [DecidableEq I] [Group K]
  {ρ : K →* Square I F}

def unitMatrix (F : Type) [Field F] (i j : I) : Square I F :=
  Matrix.of fun r s => if s=j then (Pi.single i 1 : I → F) r else 0

lemma unit_eval (i j : I) (v : I → F) :
    unitMatrix F i j *ᵥ v = (v j) • (Pi.single i 1 : I → F) := by
  funext r
  simp only [mulVec,dotProduct,unitMatrix,Matrix.of_apply,ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq',
    mem_univ,↓reduceIte,Pi.smul_apply,smul_eq_mul,mul_comm]

namespace Absolute

theorem onto (abs : Absolute ρ) (S : Finset I) (v : I → F)
    (active : ∃ i∉S, v i≠0) : Surjective (atVec ρ S v) := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    refine (abs.dichotomy ∅ v).resolve_left ?_
    intro kills
    have one : (1 : Square I F)∈zeroOn ρ ∅ :=
      ⟨subset_span (Set.mem_range.mpr ⟨1,map_one _⟩),by simp⟩
    have e := kills ⟨1,one⟩
    change (1 : Square I F) *ᵥ v=0 at e
    rw [one_mulVec] at e
    obtain ⟨i,_,hi⟩ := active
    exact hi (congrFun e i)
  | @insert i S hi ih =>
    refine (abs.dichotomy (insert i S) v).resolve_left ?_
    intro kills
    let u : I → F := Pi.single i 1
    have live : Surjective (atVec ρ S u) := ih u ⟨i,hi,by simp [u]⟩
    have drop (M : zeroOn ρ S) (eq : atVec ρ S u M=0) : atVec ρ S v M=0 := by
      have mem : M.val∈zeroOn ρ (insert i S) := by
        refine ⟨M.property.1,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|h
        · exact eq
        exact M.property.2 _ h
      exact kills ⟨M.val,mem⟩
    obtain ⟨c,sc⟩ := abs.dependent u v live drop
    obtain ⟨j,hj,hv⟩ := active
    have ne : j≠i := fun e => hj (mem_insert.mpr (.inl e))
    have nz : (v-c • u) j≠0 := by
      simpa only [Pi.sub_apply,Pi.smul_apply,u,Pi.single_eq_of_ne ne,smul_zero,sub_zero] using hv
    obtain ⟨M,h⟩ := ih (v-c • u) ⟨j,fun m => hj (mem_insert_of_mem m),nz⟩ (v-c • u)
    have zero : atVec ρ S (v-c • u) M=0 := by
      rw [atVec_val,mulVec_sub,mulVec_smul,← atVec_val,← atVec_val,sc,sub_self]
    exact nz (congrFun (h.symm.trans zero) j)

lemma unit_mem (abs : Absolute ρ) (i j : I) : unitMatrix F i j∈algebra ρ := by
  obtain ⟨M,h⟩ := abs.onto (univ.erase j) (Pi.single j 1) ⟨j,by simp,by simp⟩ (Pi.single i 1)
  have eq : M.val=unitMatrix F i j := by
    ext r s
    rw [unitMatrix,Matrix.of_apply]
    by_cases same : s=j
    · subst s
      rw [if_pos rfl]
      rw [atVec_val,mulVec_single_one] at h
      exact congrFun h r
    have e := M.property.2 s (by simp [same])
    rw [imageAt_apply,mulVec_single_one] at e
    rw [if_neg same]
    exact congrFun e r
  exact eq ▸ M.property.1

theorem express [Fintype K] (abs : Absolute ρ) (i j : I) :
    ∃ X : Type, ∃ (_ : Fintype X), ∃ (f : X → K) (c : X → F),
      Fintype.card X ≤ Fintype.card I * Fintype.card I ∧
      ∑ k, c k • ρ (f k) = unitMatrix F i j := by
  obtain ⟨X,f,inj,eq,indep⟩ := exists_linearIndependent' F ρ
  letI : Fintype X := Fintype.ofInjective _ inj
  have mem : unitMatrix F i j ∈ span F (Set.range (ρ ∘ f)) := by rw [eq]; exact abs.unit_mem i j
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun F).mp mem
  refine ⟨X,inferInstance,f,c,indep.fintype_card_le_finrank.trans ?_,hc⟩
  simp [Square,Module.finrank_matrix]

end Absolute
end
end DFA.Revision.MatrixGroup
