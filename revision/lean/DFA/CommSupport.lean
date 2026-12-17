import DFA.ClassAverage
import DFA.Queries

/-!
# Reading the support of the averaging operator

A nonzero contribution in a translated diagonal entry gives a
product of commutators of the specified length. The argument uses
only the implication from a nonzero finite sum to a nonzero term.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module Sampling

variable {H : Type} [Group H] [Fintype H]

lemma jump_apply (v : Space H) (x : H) : jump H v x =
    invSize H * ∑ g : H, invSize H * ∑ y : H, v (x * ⁅x⁻¹*g,y⁻¹⁆) := by
  simp only [jump,average,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,Module.End.mul_apply,left_apply,project]
  congr 1
  apply sum_congr rfl
  intro g _
  congr 1
  apply sum_congr rfl
  intro y _
  simp only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
    inv_mul_cancel_left]

lemma powered {k : ℕ} {v : Space H} {x : H} (h : (jump H ^ k) v x≠0) :
    ∃ y, v y≠0 ∧ Sampling.Cost (commutatorSet H) k (x⁻¹*y) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at h
    exact ⟨x,h,by rw [inv_mul_cancel]; exact .one _ _⟩
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,jump_apply] at h
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hg)
    obtain ⟨y,hy,e⟩ := ih ha
    let z := ⁅x⁻¹*g,a⁻¹⁆
    have c : Sampling.Cost (commutatorSet H) 1 z :=
      .letter ⟨_,_,rfl⟩
    refine ⟨y,hy,?_⟩
    have ok : z*((x*z)⁻¹*y)=x⁻¹*y := by rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left]
    rw [← ok,Nat.add_comm]
    exact c.mul e

lemma from_diagonal (t x : H) {k : ℕ}
    (nz : (left t * jump H ^ k) (Pi.single x 1) x ≠ 0) :
    Sampling.Cost (commutatorSet H) k t := by
  rw [Module.End.mul_apply,left_apply] at nz
  obtain ⟨y,hy,short⟩ := powered nz
  have same : y=x := by
    by_contra ne
    exact hy (Pi.single_eq_of_ne ne _)
  subst y
  let e := (MulAut.conj x).toMonoidHom
  have val : e ((t⁻¹*x)⁻¹*x)=t := by
    change x*((t⁻¹*x)⁻¹*x)*x⁻¹=t
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_left,mul_one]
  have step := short.project e
  rw [val] at step
  apply step.mono
  rintro _ ⟨_,⟨a,b,rfl⟩,rfl⟩
  exact ⟨e a,e b,(map_commutatorElement _ _ _).symm⟩

end
end DFA.CommWidth
