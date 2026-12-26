import DFA.OrthogonalPairs

/-!
# The order estimate in dimension eight

In odd characteristic each of the two opposite families has q^6 elements.
A further q^4 choices come from the middle copy of SL₃. We only need
this estimate when the triality factor occurs in the outer order.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {K T : Type} [Field K] [Group T] [Fintype K] [Fintype T]

abbrev Middle (K : Type) := Matrix (Fin 2) Unit K × Matrix Unit (Fin 2) K

def innerBlock (w : Middle K) : SL (Coord 2) K := border 1 w.1 w.2

def innerTranspose (w : Middle K) : SL (Coord 2) K :=
  ⟨(innerBlock w).valᵀ,by rw [det_transpose,(innerBlock w).prop]⟩

omit [Fintype K] in
lemma inner_unique : Injective (innerTranspose (K:=K)) := by
  intro x y eq
  have e : (innerBlock x).val = (innerBlock y).val :=
    Matrix.transpose_injective (congrArg Subtype.val eq)
  rw [innerBlock,innerBlock,border_formula,border_formula] at e
  have h := fromBlocks_inj.mp e
  exact Prod.ext h.2.1 h.2.2.1

omit [Fintype K] in
lemma inner_fixed (w : Middle K) :
    (innerTranspose w).val (Sum.inr ()) (Sum.inr ()) = 1 := by
  change (innerBlock w).val (Sum.inr ()) (Sum.inr ()) = 1
  rw [innerBlock,border_formula]
  exact Matrix.one_apply_eq _

theorem triality_count {D : Matrix (Fin 2) (Fin 2) K} (odd : (2:K)≠0)
    (h : ScalarImage (omegaInclusion (Coord 2) D) T) : Fintype.card K ^ 16 ≤ Fintype.card T := by
  obtain ⟨M,R,hu⟩ := opposite_elements (I:=(Coord 2)) odd D
  choose u up using fun X => (hu X).1
  choose v down using fun X => (hu X).2
  have rank : 3 ≤ Fintype.card (Coord 2) := by simp [Coord]
  choose m hm using fun w : Middle K => omega_middle D rank (innerBlock w)⁻¹
  have diag (w : Middle K) :
      (omegaInclusion (Coord 2) D (m w)).val =
      blocks ((innerBlock w)⁻¹).val 0 0 0 (innerTranspose w).val 0 0 0 1 := by
    rw [hm,inv_inv]
    rfl
  have uniq (x y : Matrix (Fin 2) (Coord 2) K) (_ : M x = M y) (eq : x+x=y+y) : x=y := by
    have s : (2:K) • x = (2:K) • y := by rwa [two_smul,two_smul]
    simpa only [inv_smul_smul₀ odd] using congrArg (fun t => (2:K)⁻¹ • t) s
  have p := h.count (omega_injective D) u v m M M R R (fun X => X+X) (fun X => X+X)
    (fun w => ((innerBlock w)⁻¹).val) innerTranspose up down diag uniq uniq
    inner_unique (Sum.inr ()) inner_fixed
  apply le_trans _ p
  simp only [Middle, Fintype.card_prod, matrix_card, Coord, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit, ← pow_add]
  exact le_rfl

lemma odd_field {q : ℕ} (card : Fintype.card K=q) (odd : ¬2∣q) : (2:K)≠0 := by
  intro zero
  have hp : IsPGroup 2 (Multiplicative K) := by
    intro a
    refine ⟨1,?_⟩
    rw [pow_one,pow_two]
    apply Multiplicative.toAdd.injective
    change a.toAdd+a.toAdd=0
    rw [← two_mul,zero,zero_mul]
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
  have eq : q = 2^n := by
    rw [← card,← hn,Nat.card_eq_fintype_card]
    exact Fintype.card_congr Multiplicative.toAdd.symm
  cases n with
  | zero =>
    have := Fintype.one_lt_card (α:=K)
    rw [pow_zero] at eq
    omega
  | succ n =>
    apply odd
    rw [eq,pow_succ]
    exact dvd_mul_left _ _

end
end DFA.Verification.Models
