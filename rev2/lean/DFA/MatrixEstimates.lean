import DFA.UnitaryCount
import DFA.TrialityCount
import DFA.SuzukiModel

/-!
# Classical estimates directly from the defining representations

Counting all ambient matrices is enough for the upper bounds. For
the lower bounds, count special linear matrices up to central kernels,
or use unipotent blocks for the unitary and triality cases.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical Catalogue

variable {T K : Type} [Group T] [Fintype T] [Field K] [Fintype K]
  {q f d k r t b n : ℕ}

theorem Line.bounds (h : Line T K) (card : Fintype.card K=q) :
    q^2 ≤ Fintype.card T ∧ Fintype.card T ≤ q^4 := by
  refine ⟨block_count (h.block card),?_⟩
  simpa [Plane,card] using Projective.upper h (MonoidHom.id _) injective_id

theorem Linear.bounds (h : Linear T K d) (card : Fintype.card K=q) (rank : 3≤d) :
    q^(2*d) ≤ Fintype.card T ∧ Fintype.card T ≤ q^(d^2) := by
  have dim : Fintype.card (Coord (width d) ⊕ Fin (d-(width d+1))) = d := by
    simp [Coord,width]
    omega
  refine ⟨?_,by simpa only [dim,card] using Projective.upper h (MonoidHom.id _) injective_id⟩
  obtain ⟨p,_,z⟩ := h
  have pos : 0<q := card ▸ Fintype.card_pos (α:=K)
  apply le_trans _ (linear_count p z dim)
  rw [card]
  apply Nat.pow_le_pow_right pos
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

lemma square_exponent (d : ℕ) (rank : 4≤d) :
    let m := d/2
    let j := d%2
    2*d ≤ 2*m^2+4*m*j := by
  dsimp
  have e : d=2*(d/2)+d%2 := by omega
  have h : 2 ≤ d/2 := by omega
  nlinarith [Nat.mul_le_mul_right (d%2) h, Nat.mul_le_mul_right (d/2) h]

theorem Unitary.bounds (h : Unitary T K q d) (card : Fintype.card K=q)
    (q2 : 2≤q) (rank : 3≤d) :
    q^(2*d) ≤ Fintype.card T ∧ Fintype.card T ≤ q^(2*d^2) := by
  obtain ⟨L,_,_,degree,e,σ,frob,form⟩ := h
  split at form
  · rename_i eq
    subst d
    obtain ⟨c,nz,bar,im⟩ := form
    have big := (im.projective (Subgroup.subtype_injective _)).upper _
      (Subgroup.subtype_injective _)
    have plane : fromBlocks (planeForm c) 0 0 (1 : Matrix Unit Unit L) =
        gram Unit σ c (1 : Matrix Unit Unit L) := by
      rw [gram,blocks_diag,bar]
      ext i j
      rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
        simp [planeForm,Matrix.one_apply,Subsingleton.elim i j]
    rw [plane] at im
    have low := unitary_lower (I:=Unit) (D:=(1 : Matrix Unit Unit L)) q2 card degree e frob nz (by
      ext i j; cases i; cases j; exact _root_.map_one σ) im
    constructor
    · simpa using low
    · simpa only [HyperbolicPlane,Fintype.card_sum,Fintype.card_unit,degree,← pow_mul] using big
  · rename_i neq
    have size : Fintype.card (Coord (width d)) = d/2 := by
      simp [Coord,width]
      omega
    have dim : Fintype.card (Space (Coord (width d)) (Fin (d%2))) = d := by
      simp [Space,size]
      omega
    have big := (form.projective (Subgroup.subtype_injective _)).upper _
      (Subgroup.subtype_injective _)
    let P := Coord (width d)
    let J := Fin (d%2)
    have pairs : fromBlocks (fromBlocks 0 1 1 0 : Matrix (P ⊕ P) (P ⊕ P) L) 0 0
        (1 : Matrix J J L) = gram P σ 1 (1 : Matrix J J L) := by
      rw [gram,blocks_diag,map_one,one_smul]
    dsimp only at form
    rw [pairs] at form
    have low := unitary_lower (I:=P) (D:=(1 : Matrix J J L)) q2 card degree e frob (one_ne_zero (α:=L))
      (by simp only [transposeMap,Matrix.map_one _ (map_zero σ) (map_one σ),transpose_one]) form
    simp only [P,J,size,Fintype.card_fin] at low
    refine ⟨(Nat.pow_le_pow_right (by omega : 0<q)
      (square_exponent d (by omega))).trans low,?_⟩
    rw [degree,← pow_mul] at big
    unfold Space at dim
    rwa [dim] at big

theorem Symplectic.upper (h : Symplectic T K t) (card : Fintype.card K=q) (rank : 2≤t) :
    Fintype.card T ≤ q^(7*t^2) := by
  have size : Fintype.card (Coord (t-1) ⊕ Coord (t-1)) = 2*t := by
    simp [Coord]
    omega
  have big := Projective.upper h _ (Subgroup.subtype_injective _)
  rw [size,card] at big
  apply big.trans
  have pos : 0<q := card ▸ Fintype.card_pos (α:=K)
  exact Nat.pow_le_pow_right pos (by nlinarith)

theorem Omega.upper (h : Omega T K k r) (card : Fintype.card K=q)
    (rank : 2≤t) (dim : 2*(k+1)+r ≤ 2*t+1) : Fintype.card T ≤ q^(7*t^2) := by
  obtain ⟨D,img⟩ := h
  have ok : ScalarImage (omegaInclusion (Coord k) D) T := by
    rw [omegaInclusion,omegaGroup,orthForm,blocks_diag]
    exact img
  have big := (ok.projective (omega_injective D)).upper _ (omega_injective D)
  rw [card] at big
  apply big.trans
  have pos : 0<q := card ▸ Fintype.card_pos (α:=K)
  apply Nat.pow_le_pow_right pos
  simp only [Space,Coord,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  have step := Nat.pow_le_pow_left dim 2
  nlinarith

theorem Suzuki_bounds (h : Suzuki.Model T K) (card : Fintype.card K=q) :
    q ≤ Fintype.card T ∧ Fintype.card T ≤ q^16 := by
  obtain ⟨A,eq,_⟩ := (h.block card).rows
  obtain ⟨_,_,_,ρ,inj,_⟩ := h
  have bound := Fintype.card_le_of_injective ρ inj
  rw [matrix_card,card] at bound
  exact ⟨eq ▸ Fintype.card_le_of_injective A.subtype A.subtype_injective,
    by simpa [Suzuki.Four] using bound⟩

end
end DFA.Verification.Models
