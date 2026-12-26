import DFA.SelectLift

/-!
# Depth of the projective reader

Write z for the dimension plus one times the field bit length.
The balanced products contribute a factor logarithmic in z and
each matrix operation contributes one logarithm of the dimension.
The final bound allows both logarithms.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Circuit Bounds
variable {q d z c l u : ℕ}

def classCost (c z : ℕ) := 2^(c*(z+1))
def classBits (c z : ℕ) := (2*c+4)*gain z
def quotientBits (q : ℕ) := 36*gain q
def window (z : ℕ) := (z+1)*gain z^2
def depthRate (c u : ℕ) := 8*(2*c+6)+8*(u+1)+256

lemma quotient_cost (q : ℕ) : q^36≤2^quotientBits q := by
  rw [quotientBits,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ q).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le) _

lemma degree_low (q d : ℕ) : d+1≤weight q d :=
  Nat.le_mul_of_pos_right _ (gain_pos _)

lemma field_low (q d : ℕ) : gain q≤weight q d :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos d)

lemma window_low (z : ℕ) : z+1≤window z :=
  Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (gain_pos _))

lemma window_product (z : ℕ) : gain z*z≤window z := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.le_succ _) ((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right (gain_pos _) (by decide : 1≤2)))

variable {I F : Type} [Fintype I] [Fintype F]

lemma one_pass :
    pace I F≤8*(gain (weight (Fintype.card F) (Fintype.card I))*bits F) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have le : bits I≤gain z := gain_mono ((Nat.le_succ _).trans (degree_low _ _))
  unfold pace
  refine (Nat.mul_le_mul (show bits I+1≤2*gain z by have := gain_pos z; omega)
    (show bits F+3≤4*bits F by have := bits_pos F; omega)).trans ?_
  exact le_of_eq (by unfold z; ring)

lemma all_passes (le : l≤Fintype.card I) :
    l*(u*pace I F+pace I F) ≤ 8*(u+1)*window (weight (Fintype.card F) (Fintype.card I)) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have low : l*bits F≤z := Nat.mul_le_mul_right _ (le.trans (Nat.le_succ _))
  rw [← Nat.succ_mul]
  refine (Nat.mul_le_mul_left l (Nat.mul_le_mul_left (u+1) one_pass)).trans ?_
  have ok := (Nat.mul_le_mul_left (gain z) low).trans (window_product z)
  apply le_trans _ (Nat.mul_le_mul_left (8*(u+1)) ok)
  exact le_of_eq (by unfold z; ring)

lemma first_passes (I F : Type) [Fintype I] [Fintype F] (c : ℕ) :
    classBits c (weight (Fintype.card F) (Fintype.card I))*pace I F+2*pace I F≤
      8*(2*c+6)*window (weight (Fintype.card F) (Fintype.card I)) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have le : bits F≤z+1 := (field_low _ _).trans (Nat.le_succ _)
  rw [← Nat.add_mul]
  have up : classBits c z+2≤(2*c+6)*gain z := by
    unfold classBits
    nlinarith only [gain_pos z]
  refine (Nat.mul_le_mul up one_pass).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left (8*(2*c+6)) (Nat.mul_le_mul_right (gain z^2) le))
  exact le_of_eq (by unfold z; ring)

lemma full_depth (le : l≤Fintype.card I) :
    fullDepth I F l (u*pace I F) (quotientBits (Fintype.card F))
        (classBits c (weight (Fintype.card F) (Fintype.card I))) ≤
      depthRate c u*window (weight (Fintype.card F) (Fintype.card I)) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have first := first_passes I F c
  have all := all_passes (F:=F) (u:=u) le
  have h₁ : bits I≤z := (gain_le _).trans (degree_low _ _)
  have h₂ : bits F≤z := field_low _ _
  have h₃ : gain (l+1)≤z+1 :=
    (gain_le _).trans (Nat.succ_le_succ ((Nat.succ_le_succ le).trans (degree_low _ _)))
  have h₄ : (l+1)*(quotientBits (Fintype.card F)+3)≤39*z := by
    have w := Nat.mul_le_mul (Nat.succ_le_succ le) (show quotientBits (Fintype.card F)+3 ≤
      39*gain (Fintype.card F) by unfold quotientBits; have := gain_pos (Fintype.card F); omega)
    exact w.trans (le_of_eq (by unfold z weight; rw [Nat.succ_eq_add_one]; ring))
  have low := window_low z
  unfold fullDepth selection Attempt.pay Reduction.readTime Reduction.time depthRate
  conv_rhs => rw [Nat.add_mul,Nat.add_mul]
  have h₅ : quotientBits (Fintype.card F)≤36*z := Nat.mul_le_mul_left 36 h₂
  dsimp only [z] at *
  omega

end
end DFA.Revision.MatrixGroup
