import DFA.WalkEnergy

/-!
# No uniformly small generating class

If every shift in the class is sufficiently close to the
identity on one invariant space, commutation makes the error
strictly smaller. Simplicity lets us keep the commutator
nontrivial at every step. Finiteness rules this out.
-/
namespace DFA.ClassWalk
noncomputable section
open Classical Function Module Finset CommWidth Sampling
variable {H : Type} [Group H] [Fintype H] {a x y : H} {v : Space H} {z : ℂ} {n : ℕ}

lemma moved (h : diff a v=z • v) (g : H) :
    diff a (left g v)=z • left g v := by
  rw [← End.mul_apply,← commute_diff,End.mul_apply,h,map_smul]

lemma moved_sub (h : diff a v=z • v) (g : H) :
    diff a (left g v-v)=z • (left g v-v) := by
  rw [map_sub,moved h,h,smul_sub]

def Tiny (a : H) (z : ℂ) (x : H) (n : ℕ) :=
  ∀ v : Space H, diff a v=z • v → energy (left x v-v)≤(1/2:ℝ)^n*energy v

lemma Tiny.earlier {m : ℕ} (h : Tiny a z x n) (le : m≤n) : Tiny a z x m :=
  fun v e => (h v e).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) le) (positive _))

lemma Tiny.bracket (u : Tiny a z x n) (w : Tiny a z y 4) :
    Tiny a z ⁅x,y⁆ (n+1) := by
  intro v hv
  let t := left x⁻¹ (left y⁻¹ v)
  have ht : diff a t=z • t := moved (moved hv _) _
  have et : energy t=energy v := by unfold t; rw [shift,shift]
  have first := (u _ (moved_sub ht y)).trans
    (mul_le_mul_of_nonneg_left (w t ht) (by positivity))
  have second := (w _ (moved_sub ht x)).trans
    (mul_le_mul_of_nonneg_left (u t ht) (by positivity))
  have eq : left ⁅x,y⁆ v-v =
      (left x (left y t-t)-(left y t-t))-(left y (left x t-t)-(left x t-t)) := by
    have e : left y (left x t)=v := by
      unfold t
      rw [← End.mul_apply (left x),← map_mul,mul_inv_cancel,map_one,End.one_apply,
        ← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    have l : left ⁅x,y⁆ v=left x (left y t) := by
      simp only [commutatorElement_def,map_mul,End.mul_apply,t]
    rw [map_sub,map_sub,l,← e]
    abel
  rw [eq]
  refine (triangle _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add first second)
    (by norm_num : (0:ℝ)≤2)).trans ?_)
  rw [et,pow_succ (1/2:ℝ) n]
  nlinarith [show 0≤(1/2:ℝ)^n*energy v from mul_nonneg (by positivity) (positive _)]

variable [IsSimpleGroup H]

lemma partner (na : Nonabelian H) (nz : a≠1) (nx : x≠1) :
    ∃ c∈conjugates a, ⁅x,c⁆≠1 := by
  by_contra! bad
  have le : Subgroup.closure (conjugates a)≤Subgroup.centralizer {x} := by
    apply (Subgroup.closure_le _).mpr
    intro c hc
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    exact commutatorElement_eq_one_iff_mul_comm.mp (bad c hc)
  rw [class_generates a nz] at le
  apply nx
  apply Phases.faithful_conjugation na
  apply MulEquiv.ext
  intro u
  have h := Subgroup.mem_centralizer_iff.mp (le (Subgroup.mem_top u)) x (Set.mem_singleton _)
  rw [MulAut.conj_apply,h,mul_inv_cancel_right,map_one,MulAut.one_apply]

lemma detect (nz : z≠0) (live : (diff a).HasEigenvalue z) (nx : x≠1) :
    ∃ v : Space H, diff a v=z • v ∧ left x v≠v := by
  by_contra! no
  obtain ⟨v,hv⟩ := live.exists_hasEigenvector
  have eq := hv.apply_eq_smul
  have all (t : H) : left t v=v := by
    have mem := (class_generates x nx).ge (Subgroup.mem_top t)
    induction mem using Subgroup.closure_induction with
    | mem c hc =>
      obtain ⟨g,rfl⟩ := hc
      rw [map_mul,map_mul,End.mul_apply,End.mul_apply,no _ (moved eq _),
        ← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    | one => rw [map_one,End.one_apply]
    | mul _ _ _ _ h k => rw [map_mul,End.mul_apply,k,h]
    | inv g _ h =>
      have e := congrArg (left g⁻¹) h
      rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at e
  have zero := (centered nz eq).1
  simp only [mean,LinearMap.smul_apply,LinearMap.sum_apply,all,avg_const] at zero
  exact hv.2 zero

theorem obstruct (na : Nonabelian H) (ne : a≠1) (nz : z≠0)
    (live : (diff a).HasEigenvalue z) (small : ∀ x∈conjugates a, Tiny a z x 4) : False := by
  have eventual (x : H) : ∃ k, x≠1 → ¬Tiny a z x k := by
    by_cases e : x=1
    · exact ⟨0,fun nx => False.elim (nx e)⟩
    obtain ⟨v,hv,bad⟩ := detect nz live e
    have p := strict (sub_ne_zero.mpr bad)
    have q := strict (show v≠0 by intro h; rw [h,map_zero] at bad; exact bad rfl)
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos p q) (by norm_num : (1/2:ℝ)<1)
    exact ⟨k,fun _ h => not_le.mpr ((lt_div_iff₀ q).mp hk) (h _ hv)⟩
  choose k stop using eventual
  have more (n : ℕ) : ∃ x, x≠1 ∧ Tiny a z x n := by
    induction n with
    | zero => exact ⟨a,ne,(small a (base a)).earlier (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨x,nx,h⟩ := ih
      obtain ⟨c,hc,nc⟩ := partner na ne nx
      exact ⟨_,nc,h.bracket (small _ hc)⟩
  obtain ⟨x,nx,h⟩ := more (univ.sup k)
  exact stop x nx (h.earlier (Finset.le_sup (mem_univ x)))

end
end DFA.ClassWalk
