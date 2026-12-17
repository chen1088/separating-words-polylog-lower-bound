import DFA.RadicalLift

/-!
# Reduction confined to the final summand
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {A I J F : Type} [Field F] [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
  {M : Square I F}

def splitMatrix (A : Type) [DecidableEq A] (M : Square I F) :
    Square ((A ⊕ A) ⊕ I) F :=
  fromBlocks (fromBlocks 0 1 0 0) 0 0 M

def onTail (B : Type) (f : V I F →ₗ[F] V J F) : V (B ⊕ I) F →ₗ[F] V (B ⊕ J) F where
  toFun x := Sum.elim (x ∘ Sum.inl) (f (x ∘ Sum.inr))
  map_add' x y := by
    have e : (x+y) ∘ Sum.inr=x ∘ Sum.inr+y ∘ Sum.inr := rfl
    rw [e,map_add]
    ext i
    cases i <;> rfl
  map_smul' a x := by
    have e : (a • x) ∘ Sum.inr=a • (x ∘ Sum.inr) := rfl
    rw [e,map_smul]
    ext i
    cases i <;> rfl

omit [Fintype I] [Fintype J] in
lemma onTail_zero {B : Type} (f : V I F →ₗ[F] V J F) (x : V (B ⊕ I) F) :
    onTail B f x=0 ↔ x ∘ Sum.inl=0 ∧ f (x ∘ Sum.inr)=0 := by
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e (.inl i),funext fun i => congrFun e (.inr i)⟩
  rintro ⟨h,k⟩
  ext i
  cases i with
  | inl i => exact congrFun h i
  | inr i => exact congrFun k i

omit [Fintype A] [Fintype I] in
lemma split_polar (M : Square I F) :
    splitMatrix A M+(splitMatrix A M)ᵀ=
      fromBlocks (fromBlocks 0 1 1 0) 0 0 (M+Mᵀ) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [splitMatrix,Matrix.one_apply,eq_comm]

lemma polar_value (M : Square I F) (x : V ((A ⊕ A) ⊕ I) F) :
    (splitMatrix A M+(splitMatrix A M)ᵀ) *ᵥ x=
      Sum.elim (Sum.elim (fun i => x (.inl (.inr i))) (fun i => x (.inl (.inl i))))
        ((M+Mᵀ) *ᵥ (x ∘ Sum.inr)) := by
  rw [split_polar,fromBlocks_mulVec,fromBlocks_mulVec]
  simp only [zero_mulVec,one_mulVec,zero_add,add_zero]
  rfl

lemma split_null (M : Square I F) (x : V ((A ⊕ A) ⊕ I) F) :
    (∀ y, (Quad.ofMatrix (splitMatrix A M)).B y x=0) ↔
      x ∘ Sum.inl=0 ∧ (∀ y, (Quad.ofMatrix M).B y (x ∘ Sum.inr)=0) := by
  rw [Quad.null_iff,Quad.null_iff,polar_value]
  constructor
  · intro h
    refine ⟨?_,funext fun i => congrFun h (.inr i)⟩
    ext i
    cases i with
    | inl i => exact congrFun h (.inl (.inr i))
    | inr i => exact congrFun h (.inl (.inl i))
  rintro ⟨a,b⟩
  ext i
  rcases i with (i|i)|i
  · exact congrFun a (.inr i)
  · exact congrFun a (.inl i)
  exact congrFun b i

def expand (A : Type) [DecidableEq A] [Fintype A] (C : (Quad.ofMatrix M).Cut J) :
    (Quad.ofMatrix (splitMatrix A M)).Cut ((A ⊕ A) ⊕ J) where
  P := onTail _ C.P
  E := onTail _ C.E
  section_eq := by
    intro x
    ext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (C.section_eq (x ∘ Sum.inr)) i
  kernel := by
    intro x
    rw [onTail_zero,C.kernel,split_null]

end
end DFA.Revision.ClassicalData
