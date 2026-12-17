import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Abelianization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Elementary generation and perfectness of the special linear group

Gaussian elimination reduces a determinant-one matrix to a diagonal.
Two-coordinate diagonal factors are products of four elementary matrices.
The commutator identity uses a third coordinate, so the generation
argument also applies in dimension two over the two smallest fields.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

abbrev SL (I K : Type) [Fintype I] [DecidableEq I] [Field K] := SpecialLinearGroup I K

def shear {i j : I} (h : i ≠ j) (a : K) : SL I K :=
  ⟨transvection i j a, det_transvection_of_ne i j h a⟩

private lemma pair_diagonal {i j : I} (h : i ≠ j) {a : K} (ha : a ≠ 0) :
    transvection i j (a-1) * (transvection j i 1 *
      (transvection i j (a⁻¹-1) * transvection j i (-a))) =
    Matrix.diagonal (fun x => if x=i then a else if x=j then a⁻¹ else 1) := by
  have last (x y : I) : transvection j i (-a) x y =
      (if x=y then 1 else 0) + (if j=x ∧ i=y then -a else 0) := by
    simp [transvection,one_apply,stdBasisMatrix]
  ext x y
  by_cases xi : x=i
  · subst x
    by_cases yi : y=i
    · subst y
      simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last]
      field_simp
    by_cases yj : y=j
    · subst y
      simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last]
      field_simp
    simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last,Ne.symm yi,Ne.symm yj]
  by_cases xj : x=j
  · subst x
    by_cases yi : y=i
    · subst y
      simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last]
      field_simp
    by_cases yj : y=j
    · subst y
      simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last]
    simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,h,h.symm,last,Ne.symm yi,Ne.symm yj]
  by_cases eq : x=y
  · subst y
    simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,xi,xj,Ne.symm xj,last]
  simp [-mul_transvection_apply_same,-mul_transvection_apply_of_ne,xi,xj,Ne.symm xj,eq,last]

/-- Any subgroup containing the elementary matrices is the whole SL. -/
theorem generated (U : Subgroup (SL I K))
    (elem : ∀ (i j : I) (h : i ≠ j) (c : K), shear h c ∈ U)
    (A : SL I K) : A ∈ U := by
  let P (M : Matrix I I K) := ∃ X ∈ U, (X : Matrix I I K) = M
  have prod : ∀ X Y, P X → P Y → P (X*Y) := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,U.mul_mem hx hy,rfl⟩
  have tr (i j : I) (h : i ≠ j) (c : K) : P (transvection i j c) :=
    ⟨_,elem i j h c,rfl⟩
  suffices P (A : Matrix I I K) by
    obtain ⟨B,hB,e⟩ := this
    exact (Subtype.ext e : B=A) ▸ hB
  apply diagonal_transvection_induction P _ _ _ prod
  · intro d hd
    rw [A.prop] at hd
    have one : P 1 := ⟨1,U.one_mem,rfl⟩
    cases isEmpty_or_nonempty I with
    | inl empty =>
      rw [show Matrix.diagonal d = 1 by ext i; exact isEmptyElim i]
      exact one
    | inr inhabited =>
      obtain ⟨j⟩ := inhabited
      suffices ∀ s : Finset I, ∀ d : I → K, det (Matrix.diagonal d)=1 →
          (∀ x, x≠j → x ∉ s → d x=1) → P (Matrix.diagonal d) by
        exact this Finset.univ d hd (by simp)
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro d hd hup
        have pivot : d j=1 := by
          rw [det_diagonal, Finset.prod_eq_single j (fun x _ h => hup x h (by simp))
            (by simp)] at hd
          exact hd
        have he : d=fun _ => 1 := funext fun x =>
          if h : x=j then h ▸ pivot else hup x h (by simp)
        rw [he,diagonal_one]
        exact one
      | @insert i s _ ih =>
        intro d hd hup
        by_cases h : i=j
        · exact ih d hd (fun x hx hs => hup x hx (by simp [h,hx,hs]))
        have h : i ≠ j := h
        have nz : d i ≠ 0 := by
          intro z
          rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) z] at hd
          exact zero_ne_one hd
        let w := fun x : I => if x=i then d i else if x=j then (d i)⁻¹ else 1
        let e := fun x : I => if x=i then 1 else if x=j then d i*d j else d x
        have pw : P (Matrix.diagonal w) := by
          unfold w
          rw [← pair_diagonal h nz]
          exact prod _ _ (tr _ _ h _) (prod _ _ (tr _ _ h.symm _)
            (prod _ _ (tr _ _ h _) (tr _ _ h.symm _)))
        have split : Matrix.diagonal w * Matrix.diagonal e = Matrix.diagonal d := by
          rw [diagonal_mul_diagonal]
          apply congrArg Matrix.diagonal
          funext x
          by_cases hi : x=i
          · simp [w,e,hi]
          by_cases hj : x=j
          · simp [w,e,hj,h.symm,nz]
          simp [w,e,hi,hj]
        have de : det (Matrix.diagonal e) = 1 := by
          obtain ⟨g,_,eq⟩ := pw
          have hw : (Matrix.diagonal w).det=1 := eq ▸ g.prop
          rwa [← split,det_mul,hw,one_mul] at hd
        rw [← split]
        apply prod _ _ pw (ih e de _)
        intro x hx hs
        by_cases hi : x=i
        · simp [e,hi]
        simp [e,hi,hx,hup x hx (by simp [hi,hs])]
  · intro t
    exact tr t.i t.j t.hij t.c

lemma shear_commutator {i j k : I} (h : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a : K) :
    ⁅shear ik a, shear kj (1 : K)⁆ = shear h a := by
  have rel : shear ik a * shear kj (1:K) = shear h a * (shear kj (1:K) * shear ik a) := by
    apply Subtype.ext
    change transvection i k a * transvection k j 1 =
      transvection i j a * (transvection k j 1 * transvection i k a)
    simp [transvection, Matrix.add_mul, Matrix.mul_add,h,h.symm,ik,ik.symm,kj,kj.symm]
    abel
  rw [commutatorElement_def,rel,mul_assoc _ (_*_),
    mul_inv_cancel_right,mul_inv_cancel_right]

/-- SL in dimension at least three is perfect, in every characteristic. -/
theorem perfect (n : 3 ≤ Fintype.card I) (A : SL I K) : A ∈ commutator (SL I K) := by
  apply generated _ _ A
  intro i j h a
  have third : ∃ k : I, i ≠ k ∧ k ≠ j := by
    by_contra! bad
    have sub : Finset.univ ⊆ ({i,j} : Finset I) := by
      intro x _
      by_cases hx : i=x
      · simp [hx]
      simp [bad x hx]
    have small := (Finset.card_le_card sub).trans (Finset.card_insert_le i {j})
    rw [Finset.card_univ, Finset.card_singleton] at small
    omega
  obtain ⟨k,ik,kj⟩ := third
  rw [← shear_commutator h ik kj a]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end
end DFA.Verification.Models
