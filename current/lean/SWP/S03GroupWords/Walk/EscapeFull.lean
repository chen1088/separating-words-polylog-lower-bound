import SWP.S05SimpleGroups.ConstructedEscape

namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Conjugation of a subgroup predicate by `z`. -/
def conjugatedU (G : FinGroup n) (U : Fin n → Prop) (z : Fin n) : Fin n → Prop :=
  fun x => U (conjugate G z x)

instance conjugatedUDec (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (z : Fin n) : DecidablePred (conjugatedU G U z) :=
  fun x => inferInstanceAs (Decidable (U (conjugate G z x)))

/-- Conjugation preserves identities, multiplication and inverses. -/
theorem conjugatedU_subgroup (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (z : Fin n) (hU : FiniteSubgroup G U) :
    FiniteSubgroup G (conjugatedU G U z) := by
  constructor
  · change U (conjugate G z G.one)
    rw [conjugate_identity]
    exact hU.1
  constructor
  · intro x y hx hy
    change U (conjugate G z (G.mul x y))
    rw [conjugate_product]
    exact hU.2.1 _ _ hx hy
  · intro x hx
    change U (conjugate G z (G.inv x))
    rw [conjugate_inverse]
    exact hU.2.2 _ hx

/-- Move a conjugator through the fixed left multiplier. -/
theorem bad_conjugate_moved (G : FinGroup n) (_U : Fin n → Prop)
    (z w g : Fin n) :
    conjugate G z (conjugate G (G.mul (G.inv z) g) w) = conjugate G g w := by
  rw [← conjugate_mul, ← G.mul_assoc z (G.inv z) g, G.mul_inv, G.one_mul]

/-- Remove the fixed left multiplier from the event notation. -/
def shiftedBad (G : FinGroup n) (U : Fin n → Prop) (z w : Fin n) (p : Fin n) : Prop :=
  ¬ U (conjugate G (G.mul z p) w)

instance shiftedBadDec (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (z w : Fin n) : DecidablePred (shiftedBad G U z w) :=
  fun p => inferInstanceAs (Decidable (¬ U (conjugate G (G.mul z p) w)))

theorem shifted_bad_iff (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (z w p : Fin n) :
    BadConjugate G (conjugatedU G U z) w p ↔ shiftedBad G U z w p := by
  change (¬ U (conjugate G z (conjugate G p w))) ↔ ¬ U (conjugate G (G.mul z p) w)
  rw [conjugate_mul]

theorem constructed_escape_mass_sharp_z (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U] (z : Fin n)
    (hU : FiniteSubgroup G U) (hgen : Generates G S)
    (μ : Fin n → Nat) (B : Nat) (hn : n ≤ 2 ^ B)
    (hT : Tolerates G S μ 1 (4 * (B + 1) * (B + 1)))
    (w : Fin n) (hwout : ∃ g, ¬ U (conjugate G g w)) :
    sumFin n μ * (4 * (B + 1) * (B + 1)) ≤
      2 * ((B + 1) * (eventMass μ (shiftedBad G U z w) *
        (4 * (B + 1) * (B + 1)))) := by
  have hmoved : ∃ g, ¬ conjugatedU G U z (conjugate G g w) := by
    obtain ⟨g, hg⟩ := hwout
    refine ⟨G.mul (G.inv z) g, ?_⟩
    change ¬ U (conjugate G z (conjugate G (G.mul (G.inv z) g) w))
    rwa [bad_conjugate_moved G U z w g]
  have h := constructed_escape_mass_sharp G S (conjugatedU G U z)
    (conjugatedU_subgroup G U z hU) hgen μ B hn hT w hmoved
  have heq : eventMass μ (BadConjugate G (conjugatedU G U z) w) =
      eventMass μ (shiftedBad G U z w) := by
    unfold eventMass
    apply sumFin_congr
    intro p
    by_cases hp : BadConjugate G (conjugatedU G U z) w p
    · rw [ite_eq_left hp, ite_eq_left ((shifted_bad_iff G U z w p).mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hbad => hp ((shifted_bad_iff G U z w p).mpr hbad))]
  rw [heq] at h
  exact h

end SWP
