import DFA.ThreeBlocks

/-!
# Isometries of a hyperbolic space with a complementary summand

For a Hermitian Gram matrix, the two off-diagonal blocks are scalars
c and σ(c) times the identity. The calculation also applies to the
polar form of a quadratic space in odd characteristic.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {I J K L : Type} [Field K]

def transposeMap (σ : K →+* K) (A : Matrix I J K) := (A.map σ)ᵀ

variable {σ : K →+* K}

lemma transposeMap_twice (inv : Involutive σ) (A : Matrix I J K) :
    transposeMap σ (transposeMap σ A) = A :=
  Matrix.ext (fun _ _ => inv _)

lemma transposeMap_sub (σ : K →+* K) (A B : Matrix I J K) :
    transposeMap σ (A-B) = transposeMap σ A - transposeMap σ B :=
  Matrix.ext (fun _ _ => _root_.map_sub σ _ _)

lemma transposeMap_smul (σ : K →+* K) (a : K) (A : Matrix I J K) :
    transposeMap σ (a • A) = (σ a) • transposeMap σ A :=
  Matrix.ext (fun _ _ => _root_.map_mul σ _ _)

lemma transposeMap_mul [Fintype J] (σ : K →+* K) (A : Matrix I J K) (B : Matrix J L K) :
    transposeMap σ (A*B) = transposeMap σ B * transposeMap σ A := by
  rw [transposeMap,Matrix.map_mul,transpose_mul]
  rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : K} {D : Matrix J J K} {Z : Matrix I I K}

def gram (I : Type) [DecidableEq I] (σ : K →+* K) (c : K) (D : Matrix J J K) :=
  blocks 0 (c • (1 : Matrix I I K)) 0 (σ c • (1 : Matrix I I K)) 0 0 0 0 D

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma adjoint_blocks (σ : K →+* K) (a b : Matrix I I K) (m : Matrix I J K)
    (d e : Matrix I I K) (f : Matrix I J K) (g h : Matrix J I K) (i : Matrix J J K) :
    transposeMap σ (blocks a b m d e f g h i) =
      blocks (transposeMap σ a) (transposeMap σ d) (transposeMap σ g)
        (transposeMap σ b) (transposeMap σ e) (transposeMap σ h)
        (transposeMap σ m) (transposeMap σ f) (transposeMap σ i) := by
  simp only [transposeMap,blocks_map,blocks_transpose]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma gram_equations (inv : Involutive σ) (nz : c≠0) {b : K} (tr : b+σ b=1)
    (herm : transposeMap σ D=D) (alt : transposeMap σ Z= -Z) (X : Matrix J I K) :
    let Q := transposeMap σ X * D * X
    let M := (σ c)⁻¹ • (Z - b • Q)
    let W := (σ c)⁻¹ • (0 - transposeMap σ X * D)
    c • transposeMap σ M + σ c • M + Q = 0 ∧
    σ c • W + transposeMap σ X * D = 0 ∧
    c • transposeMap σ W + D * X = 0 := by
  have nn : σ c ≠ 0 := (map_ne_zero σ).mpr nz
  have q : transposeMap σ (transposeMap σ X * D * X) = transposeMap σ X * D * X := by
    rw [transposeMap_mul,transposeMap_mul,herm,transposeMap_twice inv,Matrix.mul_assoc]
  have zero : transposeMap σ (0 : Matrix I J K)=0 := by
    ext
    exact map_zero σ
  dsimp only
  rw [transposeMap_smul,map_inv₀,inv,transposeMap_sub,alt,transposeMap_smul,q,
    smul_inv_smul₀ nz,smul_inv_smul₀ nn,smul_inv_smul₀ nn,
    transposeMap_smul,map_inv₀,inv,transposeMap_sub,zero,transposeMap_mul,
    herm,transposeMap_twice inv,smul_inv_smul₀ nz]
  refine ⟨?_,by abel,by abel⟩
  have sum : b • (transposeMap σ X * D * X) + σ b • (transposeMap σ X * D * X) =
      transposeMap σ X * D * X := by rw [← add_smul,tr,one_smul]
  conv_lhs =>
    rhs
    rw [← sum]
  abel

def cross (σ : K →+* K) (c b : K) (D : Matrix J J K) (X : Matrix J I K) (Z : Matrix I I K) :=
  (σ c)⁻¹ • (Z - b • (transposeMap σ X * D * X))

def side (σ : K →+* K) (c : K) (D : Matrix J J K) (X : Matrix J I K) :=
  (σ c)⁻¹ • (0 - transposeMap σ X * D)

lemma above_pull (inv : Involutive σ) (nz : c≠0) {b : K} (tr : b+σ b=1)
    (herm : transposeMap σ D=D) (alt : transposeMap σ Z= -Z) (X : Matrix J I K) :
    pull σ (gram I σ c D) (above (cross σ c b D X Z) (side σ c D X) X) =
      gram I σ c D := by
  have e := gram_equations inv nz tr herm alt X
  obtain ⟨p,r,s⟩ := e
  simp only [pull, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, gram,
    above, blocks_map,blocks_transpose,Matrix.map_zero _ (map_zero σ),
    Matrix.map_one _ (map_zero σ) (map_one σ),transpose_zero,transpose_one,blocks_mul,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,
    Matrix.mul_smul, Matrix.smul_mul,smul_zero]
  rw [add_comm (c • _)] at p
  simp only [cross,side,transposeMap] at p r s ⊢
  rw [p,r,s]

lemma below_pull (inv : Involutive σ) (nz : c≠0) {b : K} (tr : b+σ b=1)
    (herm : transposeMap σ D=D) (alt : transposeMap σ Z= -Z) (X : Matrix J I K) :
    pull σ (gram I σ c D) (below (cross σ (σ c) b D X Z) (side σ (σ c) D X) X) =
      gram I σ c D := by
  have e := gram_equations inv ((map_ne_zero σ).mpr nz) tr herm alt X
  obtain ⟨p,r,s⟩ := e
  simp only [pull, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, gram,
    below, blocks_map,blocks_transpose,Matrix.map_zero _ (map_zero σ),
    Matrix.map_one _ (map_zero σ) (map_one σ),transpose_zero,transpose_one,blocks_mul,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,
    Matrix.mul_smul, Matrix.smul_mul,smul_zero]
  simp only [cross,side,transposeMap,inv c] at p r s ⊢
  rw [p,r,s]

end
end DFA.Verification.Models
