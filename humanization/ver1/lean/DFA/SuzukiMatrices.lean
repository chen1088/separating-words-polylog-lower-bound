import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The four-dimensional Suzuki matrices

We use column vectors, so our R is the transpose of the displayed
matrix in R. A. Wilson, *On the simple groups of Suzuki and Ree*,
§6.1. The torus is from §4.2, with parameter u = 1/τ⁻¹(v).
-/

namespace DFA.Verification.Suzuki
noncomputable section
open Matrix Function

abbrev Four := Fin 2 ⊕ Fin 2
abbrev Mat (K : Type) := Matrix Four Four K

variable {K : Type} [Field K] (τ : K ≃+* K)

def root (K : Type) [Field K] : Mat K :=
  fromBlocks !![1,1;0,1] !![0,1;1,1] 0 !![1,1;0,1]

def translation (b : K) : Mat K :=
  fromBlocks 1 !![b,τ b;0,b] 0 1

def torus (v : Kˣ) : Mat K :=
  let w := τ.symm v
  fromBlocks !![w,0;0,(v:K)/w] 0 0 !![w/(v:K),0;0,w⁻¹]

private lemma zero_two : (!![0,0;0,0] : Matrix (Fin 2) (Fin 2) K) = 0 :=
  (eta_fin_two (0 : Matrix (Fin 2) (Fin 2) K)).symm

private lemma add_two (a b c d x y z w : K) :
    !![a,b;c,d] + !![x,y;z,w] = !![a+x,b+y;c+z,d+w] :=
  eta_fin_two _

lemma root_square (two : (1:K)+1=0) : root K * root K = translation τ 1 := by
  simp only [root,translation,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,mul_fin_two,mul_one,one_mul,mul_zero,zero_mul,
    add_two,two,zero_add,add_zero,map_one,one_fin_two]

lemma translation_zero : translation τ 0 = 1 := by
  rw [translation,map_zero,zero_two,fromBlocks_one]

lemma translation_add (b d : K) :
    translation τ (b+d) = translation τ b * translation τ d := by
  simp only [translation,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    Matrix.mul_one,zero_add,add_zero,add_two,map_add,add_comm]

lemma translation_injective : Injective (translation τ) := by
  intro x y e
  exact congrArg (fun A : Mat K => A (Sum.inl 0) (Sum.inr 0)) e

lemma torus_one : torus τ 1 = 1 := by
  simp only [torus,Units.val_one,map_one,div_one,inv_one,← one_fin_two,fromBlocks_one]

lemma torus_mul (u v : Kˣ) : torus τ (u*v) = torus τ u * torus τ v := by
  simp only [torus,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    mul_fin_two,zero_mul,mul_zero,add_zero,zero_add, Units.val_mul,map_mul,mul_inv,
    div_mul_div_comm]

lemma commute (frob : ∀ x, τ (τ x)=x^2) (v : Kˣ) (b : K) :
    torus τ v * translation τ b = translation τ ((v:K)*b) * torus τ v := by
  have nz : τ.symm v ≠ 0 := (map_ne_zero τ.symm).mpr v.ne_zero
  have tv : τ v = (τ.symm v)^2 := by simpa using frob (τ.symm v)
  have p : τ.symm v*b = (v:K)*b*(τ.symm v/(v:K)) := by field_simp; ring
  have r : τ.symm v*τ b = (τ.symm v)^2*τ b*(τ.symm v)⁻¹ := by field_simp; ring
  have s : (v:K)/τ.symm v*b = (v:K)*b*(τ.symm v)⁻¹ := by field_simp
  simp only [torus,translation,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,mul_fin_two,mul_zero,zero_mul,
    zero_add,add_zero,map_mul,tv,p,r,s]

lemma faithful (x y : K) (u v : Kˣ)
    (h : translation τ x * torus τ u = translation τ y * torus τ v) :
    x=y ∧ u=v := by
  have eq : τ.symm u = τ.symm v := by
    have diag := congrArg (fun A : Mat K => A (Sum.inl 0) (Sum.inl 0)) h
    simpa [translation,torus,fromBlocks_multiply] using diag
  have uv := Units.ext (τ.symm.injective eq)
  subst v
  apply And.intro _ rfl
  apply translation_injective τ
  have back := congrArg (fun A => A * torus τ u⁻¹) h
  simpa only [Matrix.mul_assoc,← torus_mul,mul_inv_cancel,torus_one,Matrix.mul_one] using back

end
end DFA.Verification.Suzuki
