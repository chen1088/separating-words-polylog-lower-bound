import DFA.LazyWalk

/-!
# Energy of one step

The parallelogram identity for each shift and Cauchy--Schwarz
for the average give a bound on each individual difference of
an eigenvector, uniformly over the entire eigenspace.
-/
namespace DFA.ClassWalk
noncomputable section
open Classical Function Module Finset CommWidth Sampling
variable {H I : Type} [Fintype H] [Fintype I] {v : Space H}

def energy (v : Space H) : ℝ := ∑ x, ‖v x‖^2

lemma positive (v : Space H) : 0≤energy v :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma strict (nz : v≠0) : 0<energy v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,pow_pos (norm_pos_iff.mpr hx) _⟩

lemma scale_energy (z : ℂ) (v : Space H) : energy (z • v)=‖z‖^2*energy v := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

lemma parallelogram (v w : Space H) :
    energy (v+w)+energy (v-w)=2*(energy v+energy w) := by
  rw [energy,energy,energy,energy,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Pi.add_apply,Pi.sub_apply,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  ring

lemma triangle (v w : Space H) : energy (v-w)≤2*(energy v+energy w) := by
  rw [← parallelogram]
  exact le_add_of_nonneg_left (positive _)

lemma sum_bound (f : I → Space H) :
    energy (∑ i, f i)≤Fintype.card I * ∑ i, energy (f i) := by
  unfold energy
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x => ‖f i x‖^2),mul_sum]
  apply sum_le_sum
  intro x _
  rw [Finset.sum_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖f i x‖)
  simpa using h

variable [Group H] {a : H} {z : ℂ}

lemma shift (g : H) (v : Space H) : energy (left g v)=energy v :=
  Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => ‖v x‖^2)

lemma coin_energy (g : H) (v : Space H) :
    4*energy (coin g v)+energy (left g v-v)=4*energy v := by
  rw [coin,LinearMap.smul_apply,LinearMap.add_apply,End.one_apply,scale_energy,add_comm v]
  have h := parallelogram (left g v) v
  rw [shift] at h
  norm_num
  linarith

lemma average_bound (a : H) (v : Space H) :
    Fintype.card (conjugates a)*energy (walk a v) ≤ ∑ x : conjugates a, energy (coin x.val v) := by
  letI : Nonempty (conjugates a) := ⟨a,base a⟩
  have live : 0<(Fintype.card (conjugates a):ℝ) := by positivity
  have eq : (Fintype.card (conjugates a):ℂ) • walk a v=∑ x : conjugates a, coin x.val v := by
    rw [walk,LinearMap.smul_apply,smul_smul,invSize,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      one_smul,LinearMap.sum_apply]
  have h := sum_bound (fun x : conjugates a => coin x.val v)
  rw [← eq,scale_energy,Complex.norm_natCast,sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h live

lemma difference (wv : walk a v=z • v) (x : conjugates a) :
    energy (left x.val v-v) ≤
      4*Fintype.card (conjugates a)*(1-‖z‖^2)*energy v := by
  have all := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun y (_ : y∈(univ : Finset (conjugates a))) => coin_energy y.val v)
  have bound := average_bound a v
  rw [wv,scale_energy] at bound
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at all
  refine (single_le_sum (f:=fun y : conjugates a => energy (left y.val v-v))
    (fun _ _ => positive _) (mem_univ x)).trans ?_
  linarith

end
end DFA.ClassWalk
