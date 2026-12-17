import DFA.CommutatorWidth

/-!
# A lazy walk on a conjugacy class

The transition is half the identity plus half the average of
the left shifts in the class. It commutes with all left shifts.
The error operator subtracts the uniform average.
-/
namespace DFA.ClassWalk
noncomputable section
open Classical Function Module Finset CommWidth Sampling
variable {H : Type} [Group H] {a x : H}

def coin (g : H) : Op H := (1/2 : ℂ) • (1 + left g)

lemma coin_apply (g : H) (v : Space H) (x : H) :
    coin g v x=(v x+v (g⁻¹*x))/2 := by
  rw [coin,LinearMap.smul_apply,LinearMap.add_apply,End.one_apply,Pi.smul_apply,Pi.add_apply,
    left_apply,smul_eq_mul]
  ring

lemma base (a : H) : a∈conjugates a := ⟨1,by simp⟩

lemma conj (g : H) (h : x∈conjugates a) : g*x*g⁻¹∈conjugates a := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨g*y,by simp only [mul_inv_rev,mul_assoc]⟩

def perm (a g : H) : Equiv.Perm (conjugates a) where
  toFun x := ⟨g*x.val*g⁻¹,conj g x.property⟩
  invFun x := ⟨g⁻¹*x.val*g,by simpa only [inv_inv] using conj g⁻¹ x.property⟩
  left_inv x := Subtype.ext (by dsimp; simp [mul_assoc])
  right_inv x := Subtype.ext (by dsimp; simp [mul_assoc])

variable [Fintype H]

def walk (a : H) : Op H :=
  invSize (conjugates a) • ∑ x : conjugates a, coin x.val

def diff (a : H) := walk a-mean H

lemma commute (g a : H) : left g * walk a=walk a * left g := by
  simp only [walk,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul]
  congr 1
  rw [← Equiv.sum_comp (perm a g) (fun x => coin x.val*left g)]
  apply sum_congr rfl
  intro x _
  change left g * coin x.val=coin (g*x.val*g⁻¹)*left g
  simp only [coin,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,← map_mul,
    inv_mul_cancel_right]

lemma commute_diff (g a : H) : left g*diff a=diff a*left g := by
  rw [diff,mul_sub,sub_mul,commute,left_mean,mean_left]

lemma hold (g : H) : mean H*coin g=mean H := by
  rw [coin,mul_smul_comm,mul_add,mul_one,mean_left,← two_smul ℂ,smul_smul,
    one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ)≠0),one_smul]

lemma mean_walk (a : H) : mean H*walk a=mean H := by
  letI : Nonempty (conjugates a) := ⟨a,base a⟩
  simp only [walk,mul_smul_comm,mul_sum,hold,avg_const]

lemma walk_mean (a : H) : walk a*mean H=mean H := by
  suffices h : walk a*mean H=mean H*walk a by rw [h,mean_walk]
  simp only [mean,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul,commute]

lemma pow_diff (a : H) {n : ℕ} (pos : 0<n) : diff a^n=walk a^n-mean H := by
  induction n, pos using Nat.le_induction with
  | base => rw [pow_one,pow_one,diff]
  | succ n hn ih =>
    rw [pow_succ',ih,diff,sub_mul,mul_sub,walk_mean,mul_sub,mean_mean,pow_succ']
    have eq : mean H*walk a^n=mean H := by
      clear ih hn
      induction n with
      | zero => rw [pow_zero,mul_one]
      | succ n ih => rw [pow_succ',← mul_assoc,mean_walk,ih]
    rw [eq,sub_self,sub_zero]

lemma centered {z : ℂ} {v : Space H} (nz : z≠0) (eq : diff a v=z • v) :
    mean H v=0 ∧ walk a v=z • v := by
  have h := congrArg (mean H) eq
  rw [← End.mul_apply,diff,mul_sub,mean_walk,mean_mean,sub_self,LinearMap.zero_apply,map_smul] at h
  have zero := (smul_eq_zero.mp h.symm).resolve_left nz
  rw [diff,LinearMap.sub_apply,zero,sub_zero] at eq
  exact ⟨zero,eq⟩

end
end DFA.ClassWalk
