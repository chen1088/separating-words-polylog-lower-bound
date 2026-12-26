import SWP.S08OrbitComparisons.Root.Letters
import SWP.Foundations.Mathlib.Fintypes

/-! # Integer-dyadic spelling for the enlarged root alphabet

The two-appended-letter dictionary retains an explicit common logarithmic
cost bound. These are ordinary mathematical inequalities, not a completion
of the missing three-tree program.
-/

namespace SWP.RootSpelling

open SWP.PositiveWalk SWP SWP.Counting
open SWP.RootLetters
open SWP.AltInvert (Dictionary Small)
/-- The enlarged generator-inclusive dictionary has the exact dyadic
`Reduce.bound` estimate required by the root-input package. -/
theorem outer_bound {K : Nat} {r : Nat} {Δ probe : Nat}
    (W : Dictionary 2 r) (delta : 2 ≤ Δ)
    (bound : Small W (2^(probe*(DyadicCalendar.ceilLog K*DyadicCalendar.ceilLog K+
      DyadicCalendar.ceilLog (Δ+1))))) :
    Small (enlarge W) (Reduce.bound (6*probe+4) (DyadicCalendar.ceilLog K) Δ) := by
  let q := DyadicCalendar.ceilLog K*DyadicCalendar.ceilLog K
  have ordinary : Δ+1 ≤ Δ*Δ := by
    have first : Δ+1 ≤ 2*Δ := by
      rw [Nat.two_mul]
      exact Nat.add_le_add (Nat.le_refl Δ)
        (Nat.le_trans (by decide : 1 ≤ 2) delta)
    have second : 2*Δ ≤ Δ*Δ := by
      calc
        2*Δ = Δ*2 := Nat.mul_comm _ _
        _ ≤ Δ*Δ := Nat.mul_le_mul_left Δ delta
    exact Nat.le_trans first second
  have twoSquare : 2 ≤ Δ^2 := by
    rw [Nat.pow_two]
    have four : 2*2 ≤ Δ*Δ := Nat.mul_le_mul delta delta
    exact Nat.le_trans (by decide : 2 ≤ 4) four
  have powerLog : 2^DyadicCalendar.ceilLog (Δ+1) ≤ Δ^4 := by
    calc
      2^DyadicCalendar.ceilLog (Δ+1) ≤ 2*(Δ+1) :=
        DyadicCalendar.ceilLog_upper (Nat.succ_pos _)
      _ ≤ 2*(Δ*Δ) := Nat.mul_le_mul_left 2 ordinary
      _ ≤ (Δ^2)*(Δ^2) := by
        calc
          2*(Δ*Δ) = (Δ*Δ)*2 := Nat.mul_comm _ _
          _ ≤ (Δ^2)*(Δ^2) := by
            have twoProduct : 2 ≤ Δ*Δ := by
              rw [← Nat.pow_two]
              exact twoSquare
            simpa only [Nat.pow_two,Nat.pow_two] using Nat.mul_le_mul_left (Δ*Δ) twoProduct
      _ = Δ^4 :=
        ((Nat.pow_two (Δ^2)).symm.trans (Nat.pow_mul Δ 2 2).symm).trans
          (congrArg (fun k : Nat => Δ^k) (by decide : 2*2 = 4))
  have triple : probe ≤ 6*probe+4 := by
    apply Nat.le_trans (Nat.le_mul_of_pos_left probe (by decide : 0 < 6))
    exact Nat.le_add_right _ _
  have tripleTwo : 4*probe ≤ 6*probe+4 := by
    apply Nat.le_trans (Nat.mul_le_mul_right probe (by decide : 4 ≤ 6))
    exact Nat.le_add_right _ _
  have first : 2^(probe*q) ≤ 2^((6*probe+4)*q) :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right q triple)
  have second : (2^DyadicCalendar.ceilLog (Δ+1))^probe ≤ Δ^(6*probe+4) := by
    calc
      (2^DyadicCalendar.ceilLog (Δ+1))^probe ≤ (Δ^4)^probe :=
        Nat.pow_le_pow_left powerLog probe
      _ = Δ^(4*probe) := by rw [← Nat.pow_mul]
      _ ≤ Δ^(6*probe+4) := Nat.pow_le_pow_right
        (Nat.lt_of_le_of_lt (by decide : 0 ≤ 1) delta) tripleTwo
  have estimate : 2^(probe*(q+DyadicCalendar.ceilLog (Δ+1))) ≤
      2^((6*probe+4)*q)*Δ^(6*probe+4) := by
    calc
      2^(probe*(q+DyadicCalendar.ceilLog (Δ+1))) =
          2^(probe*q)*(2^DyadicCalendar.ceilLog (Δ+1))^probe := by
        have exponentSwap : (2^DyadicCalendar.ceilLog (Δ+1))^
            probe = 2^(probe*DyadicCalendar.ceilLog (Δ+1)) := by
          calc
            (2^DyadicCalendar.ceilLog (Δ+1))^probe =
                2^(DyadicCalendar.ceilLog (Δ+1)*probe) :=
              (Nat.pow_mul 2 _ _).symm
            _ = 2^(probe*DyadicCalendar.ceilLog (Δ+1)) := by rw [Nat.mul_comm]
        calc
          2^(probe*(q+DyadicCalendar.ceilLog (Δ+1))) =
              2^(probe*q)*2^(probe*DyadicCalendar.ceilLog (Δ+1)) := by
            rw [Nat.mul_add,Nat.pow_add]
          _ = 2^(probe*q)*(2^DyadicCalendar.ceilLog (Δ+1))^probe :=
            congrArg (fun x => 2^(probe*q)*x) exponentSwap.symm
      _ ≤ 2^((6*probe+4)*q)*Δ^(6*probe+4) :=
        Nat.mul_le_mul first second
  have positive : 1 ≤ 2^((6*probe+4)*q)*Δ^(6*probe+4) := by
    apply Nat.succ_le_of_lt
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
      (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) delta))
  unfold SWP.Reduce.bound SWP.Growth.QuasiBound
  intro i
  rcases Coord.split i with rfl | ⟨j,rfl⟩
  · rw [second_word]
    exact positive
  rcases Coord.split j with rfl | ⟨k,rfl⟩
  · rw [first_word]
    exact positive
  rw [old_word]
  exact Nat.le_trans (bound k) estimate

end SWP.RootSpelling
