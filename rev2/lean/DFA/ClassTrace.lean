import DFA.ClassProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace

/-!
# Spectral bound for the commutator average

On a minimal invariant space inside a nonzero eigenspace the
conjugacy projection has trace one. Its average over translations
has the same trace. The uniform projection vanishes there, so
the eigenvalue is the reciprocal of the dimension of this space.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H] [Fintype H] {W : Submodule ℂ (Space H)} {z : ℂ}

omit [Group H] in
lemma restricted (live : W≠⊥) (a : Op H) (h : ∀ v∈W, a v∈W) :
    ∃ u : ℂ, ∃ v : W, v≠0 ∧ a v.val=u • v.val := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr live
  obtain ⟨u,hu⟩ := End.exists_eigenvalue (a.restrict h)
  obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
  exact ⟨u,v,hv.2,congrArg Subtype.val hv.apply_eq_smul⟩

lemma trace_projection (w : Invariant W) (live : W≠⊥) (only : Least W) :
    LinearMap.trace ℂ W ((center H).restrict w.center_mem)=1 := by
  obtain ⟨b,h,k⟩ := rank_one w live (fun x => scalar_row w only x
    (restricted live _ (w.move.row_mem x)))
  rw [h,LinearMap.trace_comp_comm',k,LinearMap.trace_one]
  simp

def tilted (w : Invariant W) (g : H) :=
  w.move.action g * (center H).restrict w.center_mem * w.move.action g⁻¹

lemma tilted_trace (w : Invariant W) (live : W≠⊥) (only : Least W) (g : H) :
    LinearMap.trace ℂ W (tilted w g)=1 := by
  rw [tilted,LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  exact trace_projection w live only

lemma tilted_eq (w : Invariant W) (inside : Inside W z) (nz : z≠0) :
    invSize H • ∑ g, tilted w g = z • (1 : Module.End ℂ W) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have f := inside v.val v.property
  rw [error,LinearMap.sub_apply,inside.average_zero nz v,sub_zero] at f
  change W.subtype ((invSize H • ∑ g, tilted w g) v) = z • v.val
  rw [← f,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,jump,average,
    LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

lemma trace_eq_one (w : Invariant W) (live : W≠⊥) (only : Least W)
    (inside : Inside W z) (nz : z≠0) : z*(finrank ℂ W:ℂ)=1 := by
  have h := congrArg (LinearMap.trace ℂ W) (tilted_eq w inside nz)
  simp only [map_smul,map_sum,tilted_trace w live only,avg_const,LinearMap.trace_one] at h
  exact h.symm

lemma half (pf : commutator H=⊤) (h : (error H).HasEigenvalue z) :
    ‖z‖≤1/2 := by
  by_cases nz : z=0
  · rw [nz,norm_zero]; positivity
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  have live : acts (error H) z≠⊥ := by
    intro eq
    have m := acts_iff.mpr hv.apply_eq_smul
    rw [eq,Submodule.mem_bot] at m
    exact hv.2 m
  obtain ⟨U,inc,ne,w,mn⟩ := minimal live (acts_stable left_error turn_error)
  have inside : Inside U z := fun _ hv => acts_iff.mp (inc hv)
  have f := inside.dim nz w.move pf ne
  have eq := congrArg norm (trace_eq_one w ne mn inside nz)
  rw [norm_mul,Complex.norm_natCast,norm_one] at eq
  have le : (2:ℝ)≤finrank ℂ U := by exact_mod_cast f
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans eq.le)

end
end DFA.CommWidth
