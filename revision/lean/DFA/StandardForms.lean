import DFA.GramRealization

/-!
# The linear, symplectic and unitary entries of the original tables
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] [Group T] {q d : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J] {σ : F →+* F} {n : ℕ}

def alternating (I F : Type) [DecidableEq I] [Field F] : Square (I ⊕ I) F :=
  fromBlocks 0 1 (-1) 0

def hermitian (I J F : Type) [DecidableEq I] [DecidableEq J] [Field F] :
    Square ((I ⊕ I) ⊕ J) F :=
  fromBlocks (fromBlocks 0 1 1 0) 0 0 1

lemma alt_diag (x : V (I ⊕ I) F) :
    gram (RingHom.id F) (alternating I F) x x=0 := by
  change x ⬝ᵥ alternating I F *ᵥ x=0
  rw [alternating,fromBlocks_mulVec,zero_mulVec,zero_mulVec,neg_mulVec,
    one_mulVec,one_mulVec,zero_add,add_zero,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply,mul_neg,
    Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma alternating_space :
    ∃ H : Geometry (I ⊕ I) F, H.B=gram (RingHom.id F) (alternating I F) ∧ ∀ x, H.Q x=0 := by
  have inv : alternating I F*alternating I F= -1 := by
    rw [alternating,fromBlocks_multiply,← fromBlocks_one]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  have flip (i j) : alternating I F i j= -1*RingHom.id F (alternating I F j i) := by
    cases i <;> cases j <;> simp [alternating,Matrix.one_apply,eq_comm] <;> split <;> simp
  exact ⟨gram_space _ _ _ (.inr inv) (fun _ => rfl) flip (.inl alt_diag),rfl,fun _ => rfl⟩

lemma hermitian_space [Fintype F] (size : Fintype.card F=q^2) (lo : 2≤q)
    (frob : ∀ x, σ x=x^q) :
    ∃ H : Geometry ((I ⊕ I) ⊕ J) F, H.B=gram σ (hermitian I J F) ∧ ∀ x, H.Q x=0 := by
  have square : hermitian I J F*hermitian I J F=1 := by
    rw [hermitian,fromBlocks_multiply,fromBlocks_multiply]
    simp [fromBlocks_one]
  have flip (i j) : hermitian I J F i j=1*σ (hermitian I J F j i) := by
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [hermitian,Matrix.one_apply,eq_comm]
  have inv := frobenius_involution size frob
  obtain ⟨b,h,_⟩ := Models.trace_one inv (moved_element lo size frob)
  exact ⟨gram_space _ _ _ (.inl square) inv flip
    (.inr ⟨b,by rw [h]; exact one_ne_zero⟩),rfl,fun _ => rfl⟩

variable [Fintype T] [IsSimpleGroup T] [Fintype F]

lemma lin (nt : Nonabelian T) (size : Fintype.card F=q) (big : 128≤Models.width d)
    (x : Models.Linear T F d) : Natural T q d := by
  unfold Models.width at big
  apply linear_case x size _ (by omega) nt
  simp [Coord,Models.width]
  omega

lemma symp (nt : Nonabelian T) (size : Fintype.card F=q) (big : 128≤n-1)
    (x : Models.Symplectic T F n) : Natural T q (2*n) := by
  let A := Coord (n-1)
  have card : Fintype.card A=n := by simp [A,Coord]; omega
  obtain ⟨H,h,z⟩ := alternating_space (I:=A) (F:=F)
  have pair (i : A) : H.Pair (.inl i) (.inr i) := by
    apply gram_pair h z
    · simp [alternating]
    · simp [alternating]
    · simp [alternating]
    intro k i₁ i₂
    cases k <;>
      simp [alternating,Matrix.one_apply] at i₁ i₂ ⊢ <;> first | simp [Ne.symm i₁] | simp [Ne.symm i₂]
  have dim : Fintype.card (A ⊕ A)=2*n := by rw [Fintype.card_sum,card,two_mul]
  obtain ⟨D⟩ := paired_order _ _ Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) pair (by omega) (by omega)
  exact form_case D (by omega) (matching H h z) x size dim (by omega) nt

lemma unit (nt : Nonabelian T) (size : Fintype.card F=q) (big : 128≤Models.width d)
    (x : Models.Unitary T F q d) : Natural T (q^2) d := by
  let A := Coord (Models.width d)
  let B := Fin (d%2)
  unfold Models.width at big
  have card : Fintype.card A=d/2 := by simp [A,Coord,Models.width]; omega
  have dim : Fintype.card ((A ⊕ A) ⊕ B)=d := by
    rw [Fintype.card_sum,Fintype.card_sum,card,Fintype.card_fin]
    omega
  obtain ⟨L,_,_,degree,_,σ,frob,x⟩ := x
  have q2 : 2≤q := size ▸ Fintype.one_lt_card
  obtain ⟨H,h,z⟩ := hermitian_space (I:=A) (J:=B) degree q2 frob
  have pair (i : A) : H.Pair (.inl (.inl i)) (.inl (.inr i)) := by
    apply gram_pair h z
    · simp [hermitian]
    · simp [hermitian]
    · simp [hermitian]
    intro k i₁ i₂
    rcases k with (k|k)|k <;>
      simp [hermitian,Matrix.one_apply] at i₁ i₂ ⊢ <;> first | simp [Ne.symm i₁] | simp [Ne.symm i₂]
  obtain ⟨D⟩ := paired_order _ _ (Sum.inl_injective.comp Sum.inl_injective)
    (Sum.inl_injective.comp Sum.inr_injective) (fun _ _ e => Sum.inl_ne_inr (Sum.inl.inj e))
    pair (by omega) (by omega)
  rw [if_neg (by omega : d≠3)] at x
  exact form_case D (by omega) (matching H h z) (x.projective (Subgroup.subtype_injective _))
    degree dim (by omega) nt

end
end DFA.Revision.ClassicalData
