import DFA.CommSupport
import DFA.TraceBound

/-!
# Logarithmic commutator width in finite perfect groups

If the order is at most 2^r, every element is a product of at most
r+1 commutators. For every translation the trace of the translated
error after r+1 steps has modulus less than one. Thus the translated
walk has nonzero trace and some diagonal entry witnesses the product.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H] [Fintype H] {r k : ℕ} {z : ℂ}

omit [Group H] in
lemma simultaneous {A B : Op H} (comm : A * B = B * A) (h : B.HasEigenvalue z) :
    ∃ v : Space H, ∃ u : ℂ, A.HasEigenvector u v ∧ B v=z • v := by
  have live : acts B z≠⊥ := by
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    intro eq
    have m := acts_iff.mpr hv.apply_eq_smul
    rw [eq,Submodule.mem_bot] at m
    exact hv.2 m
  have inc : ∀ v∈acts B z, A v∈acts B z := by
    intro v m
    rw [acts_iff,← End.mul_apply,← comm,End.mul_apply,acts_iff.mp m,map_smul]
  obtain ⟨u,v,nz,e⟩ := restricted live A inc
  exact ⟨v.val,u,⟨End.mem_eigenspace_iff.mpr e,fun eq => nz (Subtype.ext eq)⟩,
    acts_iff.mp v.property⟩

lemma translated (pf : commutator H=⊤) (t : H)
    (h : (left t * error H^k).HasEigenvalue z) : ‖z‖≤(1/2:ℝ)^k := by
  have comm : error H*(left t*error H^k)=left t*error H^k*error H := by
    rw [← mul_assoc,← left_error,mul_assoc,← pow_succ',pow_succ,mul_assoc]
  obtain ⟨v,u,hv,e⟩ := simultaneous comm h
  have low := half pf (End.hasEigenvalue_of_hasEigenvector hv)
  obtain ⟨x,_,great⟩ := exists_max_image univ (fun y => ‖v y‖) univ_nonempty
  have pos : 0<‖v x‖ := by
    by_contra! bad
    apply hv.2
    exact funext fun y => norm_le_zero_iff.mp ((great y (mem_univ _)).trans bad)
  rw [End.mul_apply,hv.pow_apply,map_smul] at e
  have eq := congrArg norm (congrFun e x)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,norm_mul,norm_mul,
    norm_pow,left_apply] at eq
  apply le_of_mul_le_mul_right _ pos
  rw [← eq]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) low k) (great _ (mem_univ _))
    (norm_nonneg _) (by positivity)

lemma mean_trace (H : Type) [Group H] [Fintype H] :
    LinearMap.trace ℂ (Space H) (mean H)=1 := by
  rw [diagonal]
  have e (i : H) : (∑ g, Pi.single i (1:ℂ) g) = 1 := by simp [Pi.single_apply]
  simp only [mean_apply,e]
  rw [← Finset.mul_sum]
  exact avg_const H (1:ℂ)

lemma trace_small (pf : commutator H=⊤) (size : Fintype.card H≤2^r) (t : H) :
    ‖LinearMap.trace ℂ (Space H) (left t * error H^(r+1))‖ < 1 := by
  apply lt_of_le_of_lt (trace_bound _ ((1/2:ℝ)^(r+1)) (by positivity) (fun _ => translated pf t))
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact_mod_cast size.trans_lt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (Nat.lt_succ_self _))

theorem commutator_diameter (pf : commutator H=⊤) (size : Fintype.card H≤2^r) :
    Sampling.Diameter (commutatorSet H) (r+1) := by
  intro t
  have live : LinearMap.trace ℂ (Space H) (left t * jump H^(r+1))≠0 := by
    intro zero
    have bad := trace_small pf size t
    rw [pow_error H (Nat.succ_pos _),mul_sub,left_mean,map_sub,zero,mean_trace,
      zero_sub,norm_neg,norm_one] at bad
    exact lt_irrefl _ bad
  rw [diagonal] at live
  obtain ⟨x,_,h⟩ := exists_ne_zero_of_sum_ne_zero live
  exact from_diagonal t x h

end
end DFA.CommWidth
