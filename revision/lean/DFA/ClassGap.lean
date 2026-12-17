import DFA.SmallShift

/-!
# A gap controlled by class size

For a nontrivial conjugacy class of size D the error eigenvalues
of the lazy walk have modulus at most 1 minus 1/(128D). Thus
128D steps suffice to halve the error used in the trace bound.
-/
namespace DFA.ClassWalk
noncomputable section
open Classical Function Module Finset CommWidth Sampling
variable {H : Type} [Group H] [Fintype H] {a : H} {n r : ℕ} {z : ℂ}

def interval (a : H) := 128*Fintype.card (conjugates a)

lemma interval_pos (a : H) : 0 < interval a := by
  letI : Nonempty (conjugates a) := ⟨a,base a⟩
  unfold interval
  positivity

def ratio (n : ℕ) : ℝ := 1-1/(n:ℝ)

lemma nonnegative (pos : 0<n) : 0≤ratio n := by
  have le : 1≤(n:ℝ) := by exact_mod_cast pos
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0<(n:ℝ))).mpr le)

lemma decay (pos : 0<n) : ratio n^n ≤ 1/2 := by
  have low : 0<(n:ℝ) := by exact_mod_cast pos
  have h := one_add_mul_le_pow (by linarith [show 0<1/(n:ℝ) by positivity] : -2≤1/(n:ℝ)) n
  rw [mul_one_div,div_self low.ne'] at h
  have b : ratio n*(1+1/(n:ℝ))≤1 := by
    unfold ratio
    nlinarith [sq_nonneg (1/(n:ℝ))]
  have e := pow_le_pow_left₀ (mul_nonneg (nonnegative pos) (by positivity)) b n
  rw [mul_pow,one_pow] at e
  have := (mul_le_mul_of_nonneg_left h (pow_nonneg (nonnegative pos) n)).trans e
  linarith

lemma price {D : ℕ} (pos : 0<128*D) (big : ratio (128*D)<‖z‖) :
    4*(D:ℝ)*(1-‖z‖^2)≤(1/2:ℝ)^4 := by
  have u : 0<128*(D:ℝ) := by exact_mod_cast pos
  unfold ratio at big
  push_cast at big
  have e := (lt_div_iff₀ u).mp (show 1-‖z‖<1/(128*(D:ℝ)) by linarith)
  have f := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sq_nonneg (1-‖z‖))
  nlinarith

variable [IsSimpleGroup H]

theorem gap (na : Nonabelian H) (ne : a≠1) (h : (diff a).HasEigenvalue z) :
    ‖z‖≤ratio (interval a) := by
  by_contra! big
  have nz : z≠0 := norm_pos_iff.mp ((nonnegative (interval_pos a)).trans_lt big)
  apply obstruct na ne nz h
  intro x hx v e
  exact (difference (centered nz e).2 ⟨x,hx⟩).trans
    (mul_le_mul_of_nonneg_right (price (interval_pos a) big) (positive v))

lemma translated_gap (na : Nonabelian H) (ne : a≠1) (t : H)
    (h : (left t*diff a^(interval a*n)).HasEigenvalue z) : ‖z‖≤(1/2:ℝ)^n := by
  have comm : diff a*(left t*diff a^(interval a*n))=left t*diff a^(interval a*n)*diff a := by
    rw [← mul_assoc,← commute_diff,mul_assoc,← pow_succ',pow_succ,mul_assoc]
  obtain ⟨v,u,hv,e⟩ := simultaneous comm h
  have low := gap na ne (End.hasEigenvalue_of_hasEigenvector hv)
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
  rw [← eq,pow_mul]
  have b := (pow_le_pow_left₀ (norm_nonneg _) low _).trans (decay (interval_pos a))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) b n) (great _ (mem_univ _))
    (norm_nonneg _) (by positivity)

theorem hit (na : Nonabelian H) (ne : a≠1) (size : Fintype.card H≤2^r) (t : H) :
    ∃ x, (left t*walk a^(interval a*(r+1))) (Pi.single x 1) x≠0 := by
  have small : ‖LinearMap.trace ℂ (Space H) (left t*diff a^(interval a*(r+1)))‖<1 := by
    apply lt_of_le_of_lt (trace_bound _ ((1/2:ℝ)^(r+1)) (by positivity)
      (fun _ => translated_gap na ne t))
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact_mod_cast size.trans_lt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (Nat.lt_succ_self _))
  have live : LinearMap.trace ℂ (Space H) (left t*walk a^(interval a*(r+1)))≠0 := by
    intro zero
    rw [pow_diff a (Nat.mul_pos (interval_pos a) (Nat.succ_pos _)),mul_sub,left_mean,map_sub,
      zero,mean_trace,zero_sub,norm_neg,norm_one] at small
    exact lt_irrefl _ small
  rw [diagonal] at live
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero live
  exact ⟨x,hx⟩

end
end DFA.ClassWalk
