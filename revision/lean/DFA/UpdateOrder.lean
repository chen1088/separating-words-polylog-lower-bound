import DFA.RankChange

/-!
# One exponent for every small change

If M = I + UV then M acts on the columns of U by I + VU.
The latter matrix is invertible whenever M is. After raising to
the order of the smaller general linear group the remaining
difference from the identity has square zero.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Sampling
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  {M N : Square I F} {U : Matrix I J F} {V : Matrix J I F}

lemma intertwine (h : M-1=U*V) :
    M*U=U*(1+V*U) ∧ (1+V*U)*V=V*M := by
  have e := sub_eq_iff_eq_add.mp h
  rw [e]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  exact ⟨add_comm _ _,add_comm _ _⟩

lemma invert_small (h : M-1=U*V) (inv : M*N=1) :
    (1+V*U)*(1-V*(N*U))=1 := by
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,(intertwine h).2,
    Matrix.mul_assoc,← Matrix.mul_assoc M,inv,Matrix.one_mul,add_sub_cancel_right]

lemma columns (h : M-1=U*V) (inv : M*N=1) :
    M^(Nat.card (Square J F)ˣ)*(M-1)=M-1 := by
  let W : (Square J F)ˣ :=
    ⟨_,_,invert_small h inv,Matrix.mul_eq_one_comm.mp (invert_small h inv)⟩
  have step (n : ℕ) : M^n*U=U*(W^n).val := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Units.val_one,Matrix.one_mul,Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ,Matrix.mul_assoc,(intertwine h).1,← Matrix.mul_assoc,ih,Matrix.mul_assoc,
        pow_succ,Units.val_mul]
  rw [h,← Matrix.mul_assoc,step,pow_card_eq_one',Units.val_one,Matrix.mul_one]

lemma fix_power (h : N*(M-1)=M-1) (t : ℕ) : N*(M^t-1)=M^t-1 := by
  induction t with
  | zero => rw [pow_zero,sub_self,Matrix.mul_zero]
  | succ t ih =>
    have e : M^(t+1)-1=(M^t-1)*M+(M-1) := by
      rw [pow_succ,Matrix.sub_mul,Matrix.one_mul]
      abel
    rw [e,Matrix.mul_add,← Matrix.mul_assoc,ih,h]

lemma twice (h : M*(M-1)=M-1) (t : ℕ) : M^t-1=t • (M-1) := by
  induction t with
  | zero => rw [pow_zero,sub_self,zero_smul]
  | succ t ih =>
    rw [pow_succ',succ_nsmul,← ih,← fix_power h t,Matrix.mul_sub,Matrix.mul_one]
    abel

variable [Fintype F]

def exponent (F J : Type) [Field F] [Fintype F] [Fintype J] [DecidableEq J] :=
  Nat.card (Square J F)ˣ * Fintype.card F

lemma Update.order (h : Update J M) (inv : M*N=1) : M^exponent F J=1 := by
  obtain ⟨U,V,w⟩ := h
  rw [exponent,pow_mul,← sub_eq_zero,twice (fix_power (columns w inv) _)]
  ext i j
  rw [Matrix.smul_apply,Matrix.zero_apply]
  exact card_nsmul_eq_zero

lemma exponent_pos (F J : Type) [Field F] [Fintype F] [Fintype J] [DecidableEq J] :
    0<exponent F J := Nat.mul_pos Nat.card_pos Fintype.card_pos

lemma exponent_le (F J : Type) [Field F] [Fintype F] [Fintype J] [DecidableEq J] :
    exponent F J≤Fintype.card F^(Fintype.card J*Fintype.card J+1) := by
  rw [exponent,pow_succ,← count]
  apply Nat.mul_le_mul_right
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Units.val (fun _ _ e => Units.ext e)

end
end DFA.Revision.MatrixGroup
