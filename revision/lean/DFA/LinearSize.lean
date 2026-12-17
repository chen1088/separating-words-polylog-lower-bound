import DFA.ModelSize

/-!
# The special linear group and its central quotients

Choose a row and a column freely around a smaller special linear
matrix. The corner entry 1 makes the count valid projectively.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {I K T : Type} [Fintype I] [DecidableEq I] [Field K] [Group T] {q d k : ℕ}

def border (A : SL I K) (x : Matrix I Unit K) (y : Matrix Unit I K) :
    SL (I ⊕ Unit) K :=
  ⟨fromBlocks 1 x 0 1 * fromBlocks A.val 0 y 1,by
    rw [det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,A.prop,det_one,det_one,one_mul,one_mul]⟩

lemma border_formula (A : SL I K) (x : Matrix I Unit K) (y : Matrix Unit I K) :
    (border A x y).val = fromBlocks (A.val + x*y) x y 1 := by
  simp only [border,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

lemma border_injective (p : SL (I ⊕ Unit) K →* T) (central : p.ker ≤ Subgroup.center _) :
    Injective (fun b : SL I K × Matrix I Unit K × Matrix Unit I K =>
      p (border b.1 b.2.1 b.2.2)) := by
  rintro ⟨A,x,y⟩ ⟨B,z,w⟩ e
  have corner (C : SL I K) (r : Matrix I Unit K) (s : Matrix Unit I K) :
      (border C r s).val (Sum.inr ()) (Sum.inr ()) = 1 := by
    rw [border_formula]
    exact Matrix.one_apply_eq _
  have eq := fixed_diagonal p (MonoidHom.id _) (fun _ h => central h)
    (a:=border A x y) (b:=border B z w) (i:=Sum.inr ())
    (corner _ _ _) (corner _ _ _) e
  simp only [MonoidHom.id_apply,border_formula,fromBlocks_inj] at eq
  obtain ⟨same,rfl,rfl,_⟩ := eq
  rw [show A=B from Subtype.ext (add_right_cancel same)]

variable [Fintype K] [Fintype T]

lemma border_count (p : SL I K →* T) (central : p.ker ≤ Subgroup.center _)
    (size : Fintype.card I=k+1) :
    Fintype.card (SL (Fin k) K) * Fintype.card K ^ (k+k) ≤ Fintype.card T := by
  let e : (Fin k ⊕ Unit) ≃ I := Fintype.equivOfCardEq (by simp [size])
  have low := Fintype.card_le_of_injective _
    (border_injective (p.comp (relabel e)) (restrict_kernel p central _ (relabel_injective e)))
  simpa only [Fintype.card_prod,matrix_card,Fintype.card_unit,Fintype.card_fin,one_mul,mul_one,
    pow_add] using low

lemma sl_count (K : Type) [Field K] [Fintype K] (d : ℕ) :
    Fintype.card K ^ (d*(d-1)) ≤ Fintype.card (SL (Fin d) K) := by
  induction d with
  | zero => simpa using (Fintype.card_pos (α:=SL (Fin 0) K))
  | succ d ih =>
    apply le_trans _ (border_count (MonoidHom.id (SL (Fin (d+1)) K))
      (by simp) (Fintype.card_fin _))
    have sum : (d+1)*(d+1-1) = d*(d-1)+(d+d) := by
      cases d <;> simp [Nat.succ_eq_add_one]
      ring
    rw [sum,pow_add]
    exact Nat.mul_le_mul_right _ ih

lemma linear_count (p : SL I K →* T) (central : p.ker ≤ Subgroup.center _)
    (size : Fintype.card I=d) :
    Fintype.card K ^ (d*(d-1)) ≤ Fintype.card T := by
  cases d with
  | zero => simpa using (Fintype.card_pos (α:=T))
  | succ k =>
    apply le_trans _ (border_count p central size)
    have sum : (k+1)*(k+1-1) = k*(k-1)+(k+k) := by
      cases k <;> simp [Nat.succ_eq_add_one]
      ring
    rw [sum,pow_add]
    exact Nat.mul_le_mul_right _ (sl_count K k)

theorem block_count (h : LinearBlock T q k) : q^((k+1)*k) ≤ Fintype.card T := by
  obtain ⟨L,_,_,rfl,p,z⟩ := h
  have size : Fintype.card (Fin k ⊕ Unit) = k+1 := by simp
  exact linear_count p z size

end
end DFA.Verification.Models
