import DFA.StandardForms

/-!
# Quadratic forms with a possibly singular polar form

In the old tables the final summand is an arbitrary matrix on at
most two coordinates. We keep the radical until after we have
identified the determinant-one group of the original form.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I J F : Type} [Field F]

structure Quad (I F : Type) [Field F] where
  Q : V I F → F
  B : V I F → V I F →ₗ[F] F
  symm : ∀ x y, B x y=B y x
  scale : ∀ a : F, ∀ x, Q (a • x)=a^2*Q x
  polar : ∀ x y, Q (x+y)=Q x+Q y+B x y

namespace Quad
variable (D : Quad I F)

def group : Subgroup (LinearGroup I F) where
  carrier := {g | ∀ x, D.Q (g x)=D.Q x}
  one_mem' := fun _ => rfl
  mul_mem' := fun a b x => (a _).trans (b x)
  inv_mem' := by
    intro g h x
    change D.Q (g.symm x)=D.Q x
    rw [← h (g.symm x),g.apply_symm_apply]

lemma keep (g : D.group) (x y) : D.B (g.val x) (g.val y)=D.B x y := by
  have p : D.Q (g.val (x+y))=D.Q (x+y) := g.property _
  rw [map_add,D.polar,D.polar,g.property x,g.property y] at p
  exact add_left_cancel p

lemma double (x) : D.B x x=2*D.Q x := by
  have h := D.scale 2 x
  rw [two_smul,D.polar] at h
  linear_combination h

structure Cut (J : Type) where
  P : V I F →ₗ[F] V J F
  E : V J F →ₗ[F] V I F
  section_eq : ∀ y, P (E y)=y
  kernel : ∀ x, P x=0 ↔ ∀ y, D.B y x=0

def radical : Submodule F (V I F) where
  carrier := {x | ∀ y, D.B y x=0}
  zero_mem' _ := map_zero _
  add_mem' := by
    intro x y p r v
    rw [map_add,p,r,add_zero]
  smul_mem' := by
    intro a x p v
    rw [map_smul,p,smul_zero]

theorem reduce [Fintype I] : ∃ t ≤ Fintype.card I, Nonempty (D.Cut (Fin t)) := by
  obtain ⟨W,h⟩ := D.radical.exists_isCompl
  let e := (Module.finBasis F W).equivFun
  let p := W.linearProjOfIsCompl D.radical h.symm
  refine ⟨Module.finrank F W,?_,⟨e.toLinearMap.comp p,W.subtype.comp e.symm.toLinearMap,?_,?_⟩⟩
  · simpa only [V,Module.finrank_pi] using W.finrank_le
  · intro y
    change e (p (e.symm y).val)=y
    rw [Submodule.linearProjOfIsCompl_apply_left,e.apply_symm_apply]
  intro x
  change e (p x)=0 ↔ x∈D.radical
  rw [map_eq_zero_iff e e.injective,Submodule.linearProjOfIsCompl_apply_eq_zero_iff]

variable [Fintype I]

def ofMatrix (M : Square I F) : Quad I F where
  Q x := x ⬝ᵥ M *ᵥ x
  B := gram (RingHom.id F) (M+Mᵀ)
  symm := by
    intro x y
    change x ⬝ᵥ (M+Mᵀ) *ᵥ y=y ⬝ᵥ (M+Mᵀ) *ᵥ x
    rw [Matrix.dotProduct_mulVec,← mulVec_transpose,transpose_add,transpose_transpose,
      add_comm Mᵀ,dotProduct_comm]
  scale := by
    intro a x
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  polar := by
    intro x y
    change _ = _ + x ⬝ᵥ (M+Mᵀ) *ᵥ y
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,add_mulVec,
      dotProduct_add,Matrix.dotProduct_mulVec y,← mulVec_transpose,dotProduct_comm _ x]
    ring

lemma null_iff (M : Square I F) (x : V I F) :
    (∀ y, (ofMatrix M).B y x=0) ↔ (M+Mᵀ) *ᵥ x=0 := by
  classical
  constructor
  · intro a
    exact funext (fun i => (left_axis (σ:=RingHom.id F) i x).symm.trans (a _))
  intro h y
  change y ⬝ᵥ (M+Mᵀ) *ᵥ x=0
  rw [h,dotProduct_zero]

lemma read_col (M : Square I F) (x : Matrix I Unit F) :
    quad M x () ()=(ofMatrix M).Q (fun i => x i ()) := by
  rw [quad,Matrix.mul_assoc]
  rfl

lemma quad_match [DecidableEq I] (M : Square I F) :
    Match (ofMatrix M).group (orthogonal M).subtype := by
  intro A
  constructor
  · intro p
    have mem : A ∈ orthogonal M := by
      intro x
      ext i j
      cases i
      cases j
      rw [read_col,read_col]
      exact p (fun i => x i ())
    exact ⟨⟨A,mem⟩,rfl⟩
  rintro ⟨⟨a,h⟩,rfl⟩ x
  let X : Matrix I Unit F := Matrix.of (fun i _ => x i)
  have eq := congrArg (fun Y : Matrix Unit Unit F => Y () ()) (h X)
  simp only [read_col] at eq
  exact eq

end Quad

end
end DFA.Revision.ClassicalData
