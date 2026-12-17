import DFA.ClassAverage
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.GroupTheory.Abelianization

/-!
# Translation-invariant subspaces in the regular representation

On a perfect group a one-dimensional invariant subspace consists
of constants. Any nonzero eigenspace for the difference between
one step and the uniform average contains no such line.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H] {W : Submodule ℂ (Space H)}

def Stable (W : Submodule ℂ (Space H)) := ∀ g : H, ∀ f∈W, left g f∈W

def Stable.action (w : Stable W) : H →* Module.End ℂ W where
  toFun g := (left g).restrict (w g)
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (by change left (1:H) v.val=v.val; rw [map_one,End.one_apply])
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (by change left (g*h) v.val=left g (left h v.val); rw [map_mul,End.mul_apply])

lemma Stable.action_val (w : Stable W) (g : H) (v : W) :
    (w.action g v).val = left g v.val := rfl

lemma Stable.line (w : Stable W) (pf : commutator H=⊤) (one : finrank ℂ W=1) (g : H) :
    w.action g = 1 := by
  have commute (a b : Module.End ℂ W) : a*b=b*a := by
    apply LinearMap.ext
    intro v
    by_cases hz : v=0
    · rw [hz,map_zero,map_zero]
    have span := (finrank_eq_one_iff_of_nonzero' v hz).mp one
    obtain ⟨x,hx⟩ := span (a v)
    obtain ⟨y,hy⟩ := span (b v)
    rw [End.mul_apply,End.mul_apply,← hx,← hy,map_smul,map_smul,← hx,← hy,smul_comm]
  have m : g∈Subgroup.closure (commutatorSet H) := by
    rw [← commutator_eq_closure,pf]; exact Subgroup.mem_top _
  induction m using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    rw [commutatorElement_def,map_mul,map_mul,map_mul,commute (w.action x),mul_assoc _ _ (w.action x⁻¹),
      ← map_mul w.action x x⁻¹,mul_inv_cancel,map_one,mul_one,← map_mul,mul_inv_cancel,map_one]
  | one => exact map_one _
  | mul a b _ _ ha hb => rw [map_mul,ha,hb,mul_one]
  | inv a _ ha =>
    have e := map_mul w.action a a⁻¹
    rwa [mul_inv_cancel,map_one,ha,one_mul,eq_comm] at e

variable [Fintype H] {z : ℂ}

lemma Stable.mean_mem (w : Stable W) (v : W) : mean H v.val ∈ W := by
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply]
  exact W.smul_mem _ (W.sum_mem fun g _ => w g _ v.property)

lemma Stable.row_mem (w : Stable W) (x : H) : ∀ v∈W, row x v ∈ W := by
  intro v hv
  rw [row,LinearMap.smul_apply,LinearMap.sum_apply]
  exact W.smul_mem _ (W.sum_mem fun g _ => w _ _ hv)

def Inside (W : Submodule ℂ (Space H)) (z : ℂ) :=
  ∀ v∈W, error H v=z • v

lemma Inside.average_zero (inside : Inside W z) (nz : z≠0) (v : W) : mean H v.val=0 := by
  have k := congrArg (mean H) (inside _ v.property)
  rw [← Module.End.mul_apply,error,mul_sub,mean_jump,mean_mean,sub_self,
    LinearMap.zero_apply,map_smul] at k
  exact (smul_eq_zero.mp k.symm).resolve_left nz

lemma Inside.dim (inside : Inside W z) (nz : z≠0) (w : Stable W)
    (pf : commutator H=⊤) (live : W≠⊥) : 2≤finrank ℂ W := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr live
  have l : 0<finrank ℂ W := finrank_pos
  by_contra! low
  have one : finrank ℂ W=1 := by omega
  obtain ⟨v,hv⟩ := exists_ne (0:W)
  have fix (g : H) : left g v.val=v.val := by
    rw [← w.action_val,w.line pf one,End.one_apply]
  have e := inside.average_zero nz v
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply] at e
  simp only [fix,avg_const] at e
  exact hv (Subtype.ext e)

end
end DFA.CommWidth
