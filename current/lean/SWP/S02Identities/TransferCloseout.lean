import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S02Identities.QuantitativeTransfer

set_option linter.unusedVariables false

/-! # T1 / T2 / T3 front-end transfer closeout

This module uses the actual existing interfaces, without changing their
statement form or rebuilding the already proved ShortReturns construction.
The companion `TransferFiniteMonoid` module supplies F1.  The remaining
`ShortPermutationIdentities` input is deliberately retained by the T3
consumer statement.
-/

namespace TransferCloseout

open SWP SWP.Sampling SWP.Probability
open SWP.Sweep SWP.ConcreteSweep SWP.Width SWP.Growth

/-- Literal Lemma 2.9 update count: `ceilLog (q*q)` is the integer form of
`ceil(2*log₂ q)`.  The strict width estimate follows directly from
`q*q ≤ 2^(ceilLog(q*q))`, so no extra dyadic update is added. -/
theorem literal_rounded_components {q : Nat} (hq : 1 ≤ q) :
    ∃ st : Stage Letter,
      st.letters = [Letter.x, Letter.y] ∧
      st.A.length ≤ SWP.stageAlphabetBound (q * q) 2 ∧
      (∀ w, w ∈ st.A → w.length ≤
        (SWP.stageGrowthFactor (q * q) 2) ^
          (SWP.DyadicCalendar.ceilLog (q * q))) ∧
      ∀ t : SWP.Probability.StopLaw.IndexedTable (q * q) Letter,
        ∀ s p : Fin (q * q), Together (Edge t st.A) s p → s ≠ p →
          Edge t st.A s p := by
  obtain ⟨st, hletters, hsize, hwords, hchain⟩ :=
    SWP.exists_binary_chain_stage hq (SWP.DyadicCalendar.ceilLog (q * q))
  have hpow : 0 < 2 ^ (SWP.DyadicCalendar.ceilLog (q * q)) :=
    Nat.pow_pos (by decide)
  have enough : q * q < SWP.Width.twos (SWP.DyadicCalendar.ceilLog (q * q)) 2 := by
    rw [SWP.twos_eq_power]
    calc
      q * q ≤ 2 ^ (SWP.DyadicCalendar.ceilLog (q * q)) :=
        (SWP.DyadicCalendar.ceilLog_spec (q * q)).1
      _ < 2 ^ (SWP.DyadicCalendar.ceilLog (q * q)) +
          2 ^ (SWP.DyadicCalendar.ceilLog (q * q)) := Nat.lt_add_of_pos_right hpow
      _ = 2 * 2 ^ (SWP.DyadicCalendar.ceilLog (q * q)) := (Nat.two_mul _).symm
  refine ⟨st, hletters, hsize, hwords, ?_⟩
  intro t s p conn ne
  exact complete_components (fun x : Fin (q * q) => x) (fun x y he => he)
    (hchain t) enough s p conn ne

/-- The same exact rounded stage, transported back to the original diagonal
pair table instead of its `Fin (q*q)` encoding. -/
theorem literal_rounded_pair_components {q : Nat} (hq : 1 ≤ q) :
    ∃ st : Stage Letter,
      st.letters = [Letter.x, Letter.y] ∧
      st.A.length ≤ SWP.stageAlphabetBound (q * q) 2 ∧
      (∀ w, w ∈ st.A → w.length ≤
        (SWP.stageGrowthFactor (q * q) 2) ^
          (SWP.DyadicCalendar.ceilLog (q * q))) ∧
      ∀ t : Table (Fin q),
        ∀ s p : Fin q × Fin q,
          Together (Edge (pairTable t) st.A) s p → s ≠ p →
            Edge (pairTable t) st.A s p := by
  obtain ⟨st, hletters, hsize, hwords, hcomplete⟩ := literal_rounded_components hq
  refine ⟨st, hletters, hsize, hwords, ?_⟩
  intro t
  exact SWP.pair_complete_of_codedTable t (hcomplete (SWP.codedTable t))

end TransferCloseout
