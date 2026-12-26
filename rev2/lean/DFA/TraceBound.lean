import DFA.ClassTrace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# A trace estimate from the characteristic polynomial

Over the complex numbers the trace is the sum of the roots,
counted with multiplicity. No diagonalizability is required.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module Polynomial

variable {H : Type} [Fintype H] {z : ℂ}

lemma spectrum_root [DecidableEq H] (A : Matrix H H ℂ) (h : z∈A.charpoly.roots) :
    z ∈ spectrum ℂ A := by
  have root : eval z A.charmatrix.det = 0 := (mem_roots A.charpoly_monic.ne_zero).mp h
  rw [← coe_evalRingHom,RingHom.map_det] at root
  have e : (evalRingHom z).mapMatrix A.charmatrix = algebraMap ℂ (Matrix H H ℂ) z-A := by
    rw [RingHom.mapMatrix_apply,Matrix.algebraMap_eq_diagonal]
    ext i j
    by_cases hi : i=j
    · subst j
      simp [Matrix.charmatrix_apply]
    simp [Matrix.charmatrix_apply,Matrix.diagonal_apply_ne _ hi]
  rw [e] at root
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,root]
  exact not_isUnit_zero

lemma trace_bound (A : Op H) (b : ℝ) (pos : 0≤b)
    (h : ∀ z, A.HasEigenvalue z → ‖z‖≤b) :
    ‖LinearMap.trace ℂ (Space H) A‖ ≤ (Fintype.card H:ℝ)*b := by
  let B := Pi.basisFun ℂ H
  let M := LinearMap.toMatrix B B A
  rw [LinearMap.trace_eq_matrix_trace ℂ B,Matrix.trace_eq_sum_roots_charpoly]
  apply (norm_multiset_sum_le M.charpoly.roots).trans
  refine (Multiset.sum_le_card_nsmul _ b ?_).trans ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    apply h
    rw [End.hasEigenvalue_iff_mem_spectrum,← AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv B)]
    exact spectrum_root M hz
  rw [Multiset.card_map,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast (M.charpoly.card_roots'.trans M.charpoly_natDegree_eq_dim.le)

lemma diagonal (A : Op H) : LinearMap.trace ℂ (Space H) A =
    ∑ i, A (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ H),Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]

end
end DFA.CommWidth
