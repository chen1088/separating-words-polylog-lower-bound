import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Averages on functions on a finite group

Averaging the conjugacy projection over its translates gives the
transition operator for one random commutator. We use the regular
action on functions with complex coefficients. All sums are finite.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H]

abbrev Space (H : Type) := H → ℂ
abbrev Op (H : Type) := Module.End ℂ (Space H)

def pull (e : H → H) : Op H where
  toFun v x := v (e x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def left : H →* Op H where
  toFun g := pull (fun x => g⁻¹*x)
  map_one' := by ext v x; change v (1⁻¹*x)=v x; rw [inv_one,one_mul]
  map_mul' g h := by
    ext v x
    change v ((g*h)⁻¹*x)=v (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

lemma left_apply (g : H) (v : Space H) (x : H) : left g v x = v (g⁻¹*x) := rfl

variable [Fintype H]

def invSize (H : Type) [Fintype H] : ℂ := (Fintype.card H : ℂ)⁻¹

lemma avg_const (H : Type) [Fintype H] [Nonempty H] {V : Type} [AddCommGroup V]
    [Module ℂ V] (v : V) : invSize H • (∑ _g : H, v) = v := by
  have ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,invSize,inv_mul_cancel₀ ne,one_smul]

def mean (H : Type) [Group H] [Fintype H] : Op H :=
  invSize H • ∑ g : H, left g

def center (H : Type) [Group H] [Fintype H] : Op H :=
  invSize H • ∑ g : H, pull (fun x => g⁻¹*x*g)

def row (x : H) : Op H := invSize H • ∑ g : H, left ((g⁻¹*x*g)⁻¹)

def average (T : Op H) : Op H :=
  invSize H • ∑ g : H, left g * T * left g⁻¹

def jump (H : Type) [Group H] [Fintype H] : Op H := average (center H)
def error (H : Type) [Group H] [Fintype H] : Op H := jump H - mean H

lemma project (f : Space H) (x : H) :
    center H f x = invSize H * ∑ g, f (g⁻¹*x*g) := by
  simp only [center,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul]
  rfl

lemma at_one (f : Space H) (x : H) : row x f 1 = center H f x := by
  simp only [row,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,project,left_apply,inv_inv,mul_one]

lemma mean_left (g : H) : mean H * left g = mean H := by
  simp only [mean,smul_mul_assoc,sum_mul,← map_mul]
  exact congrArg (fun z : Op H => invSize H • z) (Equiv.sum_comp (Equiv.mulRight g) left)

lemma left_mean (g : H) : left g * mean H = mean H := by
  simp only [mean,mul_smul_comm,mul_sum,← map_mul]
  exact congrArg (fun z : Op H => invSize H • z) (Equiv.sum_comp (Equiv.mulLeft g) left)

lemma mean_apply (v : Space H) (x : H) :
    mean H v x = invSize H * ∑ g, v g := by
  simp only [mean,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,left_apply]
  exact congrArg (fun z : ℂ => invSize H*z)
    (((Equiv.inv H).trans (Equiv.mulRight x)).sum_comp v)

lemma left_average (x : H) (T : Op H) : left x * average T=average T * left x := by
  simp only [average,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun g : H => left g*T*left g⁻¹*left x)]
  apply sum_congr rfl
  intro y _
  change _ = left (x*y)*T*left (x*y)⁻¹*left x
  simp only [map_mul,mul_inv_rev,mul_assoc,← map_mul left (x⁻¹) x,inv_mul_cancel,map_one,mul_one]

lemma row_left (x g : H) : row x * left g = left g * row x := by
  simp only [row,smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun h : H => left ((h⁻¹*x*h)⁻¹)*left g)]
  apply sum_congr rfl
  intro a _
  simp only [show (Equiv.mulRight g⁻¹) a=a*g⁻¹ by rfl,← map_mul]
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

lemma left_error (g : H) : left g * error H=error H * left g := by
  rw [error,mul_sub,sub_mul,left_mean,mean_left,jump,left_average]

lemma center_mean (H : Type) [Group H] [Fintype H] : center H * mean H=mean H := by
  apply LinearMap.ext
  intro v
  funext x
  rw [Module.End.mul_apply,project]
  simp only [mean_apply]
  exact avg_const H _

lemma mean_center (H : Type) [Group H] [Fintype H] : mean H * center H=mean H := by
  apply LinearMap.ext
  intro v
  funext x
  rw [Module.End.mul_apply,mean_apply,mean_apply]
  simp only [project,← mul_sum]
  rw [sum_comm]
  have eq (y : H) : ∑ g, v (y⁻¹*g*y)=∑ g, v g := by
    have h := Equiv.sum_comp (MulAut.conj y⁻¹).toEquiv v
    change (∑ g, v (y⁻¹*g*(y⁻¹)⁻¹))=_ at h
    rwa [inv_inv] at h
  simp only [eq]
  rw [show invSize H * (∑ _x : H, ∑ g, v g) = ∑ g, v g from avg_const H _]

lemma jump_mean (H : Type) [Group H] [Fintype H] : jump H * mean H=mean H := by
  simp only [jump,average,smul_mul_assoc,sum_mul,mul_assoc,left_mean,center_mean]
  exact avg_const H _

lemma mean_jump (H : Type) [Group H] [Fintype H] : mean H * jump H=mean H := by
  simp only [jump,average,mul_smul_comm,mul_sum,← mul_assoc,mean_left,mean_center]
  exact avg_const H _

lemma mean_mean (H : Type) [Group H] [Fintype H] : mean H * mean H=mean H := by
  conv_lhs => lhs; unfold mean
  rw [smul_mul_assoc,sum_mul]
  simp only [left_mean]
  exact avg_const H _

lemma pow_error (H : Type) [Group H] [Fintype H] {k : ℕ} (pos : 0<k) :
    error H^k = jump H^k-mean H := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one,pow_one]; rfl
    | succ k =>
      rw [pow_succ' (error H),ih (Nat.succ_pos _),error,sub_mul,mul_sub,mul_sub,
        jump_mean,mean_mean,← pow_succ']
      have t (i : ℕ) : mean H*jump H^i=mean H := by
        induction i with
        | zero => rw [pow_zero,mul_one]
        | succ i ih => rw [pow_succ,← mul_assoc,ih,mean_jump]
      rw [t,sub_self,sub_zero]

end
end DFA.CommWidth
