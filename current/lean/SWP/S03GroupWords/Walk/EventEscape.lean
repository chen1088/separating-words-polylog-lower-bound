import SWP.S07OrbitRouting.Relations.WordTransfer

/-!
# Event masses for bounded-prefix conjugation

These are exact integer-weight lemmas for the escape experiment.  The normal
intersection hypothesis is kept separate from the probability transport;
normalizing the latter requires only the actual total mass of the law.
-/
namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Conjugation by `s`, following the multiplication convention of `FinGroup`. -/
def conjugate (G : FinGroup n) (s w : Fin n) : Fin n :=
  G.mul (G.mul s w) (G.inv s)

/-- The event that conjugation by `s` does not land in `U`. -/
def BadConjugate (G : FinGroup n) (U : Fin n → Prop) (w s : Fin n) : Prop :=
  ¬ U (conjugate G s w)

instance badConjugateDec (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (w : Fin n) : DecidablePred (BadConjugate G U w) :=
  fun s => inferInstanceAs (Decidable (¬ U (conjugate G s w)))

/-- Integer mass of a decidable event under a possibly unnormalized law. -/
def eventMass {n : Nat} (μ : Fin n → Nat) (E : Fin n → Prop)
    [DecidablePred E] : Nat :=
  sumFin n (fun s => if E s then μ s else 0)

private theorem le_right_add_ndist (a b : Nat) : a ≤ b + ndist a b := by
  unfold ndist
  cases Nat.le_total a b with
  | inl hab =>
      rw [Nat.sub_eq_zero_of_le hab, Nat.zero_add]
      exact Nat.le_trans hab (Nat.le_add_right b (b - a))
  | inr hba =>
      rw [Nat.sub_eq_zero_of_le hba, Nat.add_zero]
      apply Nat.le_of_eq
      calc
        a = (a - b) + b := (Nat.sub_add_cancel hba).symm
        _ = b + (a - b) := Nat.add_comm _ _

/-- No division is needed to compare two subset-events: their mass difference
is uniformly controlled by total variation. -/
theorem eventMass_le (μ ν : Fin n → Nat) (E : Fin n → Prop) [DecidablePred E] :
    eventMass μ E ≤ eventMass ν E + tvNum μ ν := by
  unfold eventMass tvNum
  have hle : ∀ i : Fin n,
      (if E i then μ i else 0) ≤ (if E i then ν i else 0) + ndist (μ i) (ν i) := by
    intro i
    by_cases hi : E i
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact le_right_add_ndist _ _
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact Nat.zero_le _
  have hm := sumFin_mono hle
  rw [sumFin_add] at hm
  exact hm

/-- Left multiplication of the ambient event by `s`, in group elements. -/
def translateEvent (G : FinGroup n) (s : Fin n) (E : Fin n → Prop) :
    Fin n → Prop := fun x => E (G.mul s x)

instance translateEventDec (G : FinGroup n) (s : Fin n) (E : Fin n → Prop)
    [DecidablePred E] : DecidablePred (translateEvent G s E) :=
  fun x => inferInstanceAs (Decidable (E (G.mul s x)))

theorem eventMass_translate (G : FinGroup n) (s : Fin n)
    (μ : Fin n → Nat) (E : Fin n → Prop) [DecidablePred E] :
    eventMass (translate G s μ) E = eventMass μ (translateEvent G s E) := by
  unfold eventMass translateEvent translate FinGroup.mulLeft
  let b := mulLeftBij G (G.inv s)
  have h := sumFin_bijection b
    (fun x => if E (G.mul s x) then μ x else 0)
  calc
    sumFin n (fun x => if E x then μ (G.mul (G.inv s) x) else 0) =
        sumFin n (fun x => if E (G.mul s (b.toFun x)) then μ (b.toFun x) else 0) := by
      apply sumFin_congr
      intro x
      change (if E x then μ (G.mul (G.inv s) x) else 0) =
        (if E (G.mul s (G.mul (G.inv s) x)) then μ (G.mul (G.inv s) x) else 0)
      have hcan : G.mul s (G.mul (G.inv s) x) = x := by
        change G.mulLeft s (G.mulLeft (G.inv s) x) = x
        exact G.mulLeft_inv_right s x
      rw [hcan]
    _ = sumFin n (fun x => if E (G.mul s x) then μ x else 0) := h

end SWP
