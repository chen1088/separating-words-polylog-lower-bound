import DFA.GainDiameter
import DFA.LogGain

/-!
# Diameter at arbitrary degree

Taking t just above log₂(j+1)/512 gives the logarithmic saving.
Here j is a bit bound on the degree. Distances allow inverses.
-/
namespace DFA.Revision
open DiameterProof DiameterProof.Packing Verification
noncomputable section
variable {c t j : ℕ}

def saving (j : ℕ) := Nat.log 2 (j+1)/512+1

lemma saving_pos (j : ℕ) : 1 ≤ saving j := by unfold saving; omega

lemma saving_lower (j : ℕ) : gain j ≤ 512*saving j :=
  Nat.lt_mul_div_succ _ (by decide)

lemma saving_upper (j : ℕ) : 2^(512*saving j) ≤ 2^512*(j+1) := by
  unfold saving
  rw [Nat.mul_succ,Nat.add_comm,pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_div_le (Nat.log 2 (j+1)) 512)).trans (Nat.pow_log_le_self _ (by omega)))

def diameterBits (c j : ℕ) := 22300*(j+1)^2 + expense c (saving j) j

lemma diameter_price (c j : ℕ) :
    diameterBits c j * gain j ≤ (22300+100000000*512+c*2^512)*(j+1)^3 := by
  have a := Nat.mul_le_mul_left (22300*(j+1)^2) (gain_le j)
  have b : (100000000*j^3/saving j)*gain j ≤ 100000000*j^3*512 := by
    apply (Nat.mul_le_mul_left _ (saving_lower j)).trans
    rw [mul_comm 512,← mul_assoc _ (saving j)]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have d := Nat.mul_le_mul (Nat.mul_le_mul_right j
    (Nat.mul_le_mul_left c (saving_upper j))) (gain_le j)
  unfold diameterBits expense
  linarith only [a,b,d,Nat.zero_le j,Nat.zero_le c,Nat.zero_le (j^2),
    Nat.zero_le (c*j),Nat.zero_le (c*j^2)]

/-- The alternating diameter at the scale used by the identity construction. -/
theorem alternating_diameter (h : Coverage) (len : Descent.CoarseLength) :
    ∃ c : ℕ, ∀ j, Stream.Diameters (2^j) (diameterBits c j) := by
  obtain ⟨c,H⟩ := Packing.alternating (Cubic.kohl h) (Cubic.simple_degree h) len
  refine ⟨c,fun j n lo hi S gen => ?_⟩
  exact (H _ (saving_pos j) j n (by omega) hi S gen).weaken
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

/-- The same scale for an arbitrary transitive permutation group. -/
theorem transitive_diameter (h : Coverage) (len : Descent.CoarseLength) :
    ∃ c : ℕ, ∀ (F : Type) [Fintype F] [DecidableEq F] (P : Set (Equiv.Perm F)),
      Connects P → Within P (2^diameterBits c (Nat.log 2 (Fintype.card F))) := by
  obtain ⟨c,H⟩ := Packing.connected (Cubic.kohl h) (Cubic.simple_degree h) len
  exact ⟨c,fun F _ _ P tr => H _ (saving_pos _) F P tr⟩

end
end DFA.Revision
