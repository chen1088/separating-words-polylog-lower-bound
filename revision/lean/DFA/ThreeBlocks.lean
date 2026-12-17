import DFA.ModelSize

/-!
# Matrices on a pair of dual spaces and a complement

The upper and lower triangular families below have determinant one.
We use the same block calculations for unitary and orthogonal groups.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]

abbrev Space (I J : Type) := (I ⊕ I) ⊕ J

def blocks (a b : Matrix I I K) (c : Matrix I J K)
    (d e : Matrix I I K) (f : Matrix I J K)
    (g h : Matrix J I K) (i : Matrix J J K) : Matrix (Space I J) (Space I J) K :=
  fromBlocks (fromBlocks a b d e) (of fun x => Sum.elim (fun j => c j) (fun j => f j) x)
    (of fun y => Sum.elim (g y) (h y)) i

variable {a b d e a' b' d' e' : Matrix I I K} {c f c' f' : Matrix I J K}
  {g h g' h' : Matrix J I K} {i i' : Matrix J J K}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K] in
lemma blocks_inj :
    blocks a b c d e f g h i = blocks a' b' c' d' e' f' g' h' i' →
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' ∧ g=g' ∧ h=h' ∧ i=i' := by
  simp only [blocks, fromBlocks_inj]
  rintro ⟨⟨rfl,rfl,rfl,rfl⟩,u,v,rfl⟩
  exact ⟨rfl,rfl, Matrix.ext fun x y => congrArg (fun M => M (Sum.inl x) y) u,
    rfl,rfl, Matrix.ext fun x y => congrArg (fun M => M (Sum.inr x) y) u,
    Matrix.ext (fun x y => congrArg (fun M => M x (Sum.inl y)) v),
    Matrix.ext (fun x y => congrArg (fun M => M x (Sum.inr y)) v), rfl⟩

omit [DecidableEq I] [DecidableEq J] in
lemma blocks_mul :
    blocks a b c d e f g h i * blocks a' b' c' d' e' f' g' h' i' =
    blocks (a*a'+b*d'+c*g') (a*b'+b*e'+c*h') (a*c'+b*f'+c*i')
      (d*a'+e*d'+f*g') (d*b'+e*e'+f*h') (d*c'+e*f'+f*i')
      (g*a'+h*d'+i*g') (g*b'+h*e'+i*h') (g*c'+h*f'+i*i') := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp [blocks,Matrix.mul_apply,Fintype.sum_sum_type]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K] in
lemma blocks_transpose :
    (blocks a b c d e f g h i)ᵀ = blocks aᵀ dᵀ gᵀ bᵀ eᵀ hᵀ cᵀ fᵀ iᵀ := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma blocks_map (σ : K →+* K) :
    (blocks a b c d e f g h i).map σ =
      blocks (a.map σ) (b.map σ) (c.map σ) (d.map σ) (e.map σ) (f.map σ)
        (g.map σ) (h.map σ) (i.map σ) := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma blocks_add :
    blocks a b c d e f g h i + blocks a' b' c' d' e' f' g' h' i' =
    blocks (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') (g+g') (h+h') (i+i') := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> rfl

omit [Fintype I] [Fintype J] in
lemma blocks_one :
    blocks 1 0 0 0 1 0 0 0 1 = (1 : Matrix (Space I J) (Space I J) K) := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
    simp [blocks, Matrix.one_apply]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma blocks_diag :
    blocks a b 0 d e 0 0 0 i = fromBlocks (fromBlocks a b d e) 0 0 i := by
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> rfl

lemma lower_factor (hdet : (fromBlocks a b d e).det = 1) (g h : Matrix J I K) :
    (blocks a b 0 d e 0 g h 1).det = 1 := by
  have z : (of fun x : I ⊕ I => Sum.elim (fun j => (0 : Matrix I J K) j) (fun j => (0 : Matrix I J K) j) x) = 0 := by
    ext x y
    cases x <;> rfl
  unfold blocks
  rw [z,det_fromBlocks_zero₁₂,hdet,det_one,one_mul]

lemma upper_factor (c f : Matrix I J K) :
    (blocks 1 0 c 0 1 f 0 0 1).det = 1 := by
  have z : (of fun y : J => Sum.elim ((0 : Matrix J I K) y) ((0 : Matrix J I K) y)) = 0 := by
    ext x y
    cases y <;> rfl
  unfold blocks
  rw [z,det_fromBlocks_zero₂₁,fromBlocks_one,det_one,det_one,one_mul]

def above (M : Matrix I I K) (B : Matrix I J K) (X : Matrix J I K) : SL (Space I J) K :=
  ⟨blocks 1 M B 0 1 0 0 X 1,by
    have l := lower_factor (a:=1) (b:=M) (d:=0) (e:=1)
      (by rw [det_fromBlocks_zero₂₁,det_one,one_mul]) 0 X
    have h := congrArg₂ (· * ·) l (upper_factor B 0)
    dsimp only at h
    rw [← det_mul, blocks_mul] at h
    simpa only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,zero_add,
      add_zero,one_mul] using h⟩

def below (M : Matrix I I K) (B : Matrix I J K) (X : Matrix J I K) : SL (Space I J) K :=
  ⟨blocks 1 0 0 M 1 B X 0 1,by
    have l := lower_factor (a:=1) (b:=0) (d:=M) (e:=1)
      (by rw [det_fromBlocks_zero₁₂,det_one,one_mul]) X 0
    have h := congrArg₂ (· * ·) l (upper_factor 0 B)
    dsimp only at h
    rw [← det_mul, blocks_mul] at h
    simpa only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,zero_add,
      add_zero,one_mul] using h⟩

end
end DFA.Verification.Models
