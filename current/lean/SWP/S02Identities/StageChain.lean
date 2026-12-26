import SWP.S02Identities.PairEncoding
import SWP.S02Identities.StageSamples

/-!
# Uniform bounds for the finite common-sweep chain

The bounds here are attached to the ground alphabet, not to the current
stage alphabet.  Thus `common_list` can be used at every reached stage with
one fixed move-count bound and one fixed horizon bound.  All sampled moves,
including repeated values, are counted in the successor alphabet.
-/

namespace SWP
open SWP.Sweep SWP.ConcreteSweep SWP.Width
open SWP.Probability SWP.Growth

/-- Uniform number of sampled moves for a ground alphabet of `gamma` letters. -/
def stageMoveBound (N gamma : Nat) : Nat :=
  16 * (N * N) * (gamma * (N * N) + N * N + 2)

/-- Bound on every reached stage-alphabet size. -/
def stageAlphabetBound (N gamma : Nat) : Nat :=
  gamma + 1 + (stageMoveBound N gamma + 1) * stageMoveBound N gamma * N

/-- Uniform bound on the number of stage moves in one sampled move. -/
def stageLengthBound (N gamma : Nat) : Nat :=
  (stopDenominator N (stageAlphabetBound N gamma)) ^ 2

/-- The exact expanded-length multiplier used after one full update. -/
def stageGrowthFactor (N gamma : Nat) : Nat :=
  1 + (2 * N * stageMoveBound N gamma + 1) * stageLengthBound N gamma

open SWP.Growth in
/-- The same multiplier in the `WordGrowthFactor N = q*q` parametrisation. -/
theorem stageGrowthFactor_q (q gamma : Nat) :
    stageGrowthFactor (q * q) gamma =
      WordGrowthFactor (stageMoveBound (q * q) gamma)
        (stageLengthBound (q * q) gamma) q := by
  rfl

private theorem stage_pow_two (a : Nat) : a ^ 2 = a * a := by
  rw [Nat.pow_succ a 1, Nat.pow_succ a 0, Nat.pow_zero, Nat.one_mul]

private theorem alphabetBound_pos (N gamma : Nat) : 1 ≤ stageAlphabetBound N gamma := by
  unfold stageAlphabetBound
  exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le gamma))
    (Nat.le_add_right (gamma + 1) _)

private theorem stopDenominator_positive {N K : Nat} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    0 < stopDenominator N K := by
  have hNp : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hKp : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  exact Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 32768) (Nat.pow_pos hNp))
    (Nat.pow_pos hKp)

/-- Monotonicity of the actual finite stopped-walk horizon in the stage
alphabet size. -/
theorem horizon_le_stageLengthBound {N K gamma : Nat}
    (hK : K ≤ stageAlphabetBound N gamma) :
    StopLaw.horizon N K ≤ stageLengthBound N gamma := by
  have hD : stopDenominator N K ≤ stopDenominator N (stageAlphabetBound N gamma) := by
    unfold stopDenominator
    exact Nat.mul_le_mul (Nat.le_refl (32768 * N ^ 4)) (Nat.pow_le_pow_left hK 3)
  unfold StopLaw.horizon stageLengthBound
  rw [stage_pow_two]
  exact Nat.mul_le_mul hD hD

private theorem lengthBound_pos {N gamma : Nat} (hN : 1 ≤ N) :
    1 ≤ stageLengthBound N gamma := by
  unfold stageLengthBound
  have hD := stopDenominator_positive hN (alphabetBound_pos N gamma)
  rw [stage_pow_two]
  have hmul := Nat.mul_le_mul hD (Nat.le_refl (stopDenominator N (stageAlphabetBound N gamma)))
  rw [Nat.one_mul] at hmul
  exact Nat.le_trans hD hmul

/-- One list from `StopLaw.common_list`, before any table is quantified.
The next-stage bound has the same fixed `Kmax` as the current-stage bound. -/
theorem binary_common_list {N : Nat} (hN : 1 ≤ N) (st : Stage Letter)
    (hletters : st.letters = [Letter.x, Letter.y])
    (hA : st.A.length ≤ stageAlphabetBound N 2) :
    ∃ sl : SweepList st,
      sl.moves.length = stageMoveBound N 2 ∧
      (∀ v, v ∈ sl.moves → v.length ≤ stageLengthBound N 2) ∧
      (nextStageFull N st sl.moves).A.length ≤ stageAlphabetBound N 2 ∧
      ∀ t : StopLaw.IndexedTable N Letter, StopLaw.GoodAt st sl t := by
  have alphabet : ∀ a : Letter, a ∈ st.letters := by
    intro a
    rw [hletters]
    cases a with
    | x => exact List.Mem.head _
    | y => exact List.Mem.tail _ (List.Mem.head _)
  obtain ⟨sl, hM, hshort, hgood⟩ := StopLaw.common_list N hN st alphabet
  have hlen : st.letters.length = 2 := by rw [hletters]; rfl
  have hMove : sl.moves.length = stageMoveBound N 2 := by
    rw [hM]
    unfold stageMoveBound requirementExponent
    rw [hlen]
  refine ⟨sl, hMove, ?_, ?_, hgood⟩
  · intro v hv
    exact Nat.le_trans (hshort v hv) (horizon_le_stageLengthBound hA)
  · rw [ConcreteSweep.full_stage_size, hletters, hMove]
    change 2 + 1 + (stageMoveBound N 2 + 1) * stageMoveBound N 2 * N ≤
      stageAlphabetBound N 2
    exact Nat.le_refl _

/-- Fixed polynomial envelope for the binary move-count bound. -/
theorem binaryMoveBound_isPoly :
    IsPoly (fun q => stageMoveBound (q * q) 2) := by
  have hq2 : IsPoly (fun q : Nat => q * q) :=
    isPoly_mul isPoly_id isPoly_id
  have hN : IsPoly (fun q : Nat => (q * q) * (q * q)) :=
    isPoly_mul hq2 hq2
  have he : IsPoly (fun q : Nat => 2 * ((q * q) * (q * q)) +
      (q * q) * (q * q) + 2) :=
    isPoly_add (isPoly_add (isPoly_mul_const 2 hN) hN) (isPoly_const 2)
  have hm := isPoly_mul (isPoly_mul (isPoly_const 16) hN) he
  unfold stageMoveBound
  exact hm

/-- Fixed polynomial envelope for both the current and next stage size. -/
theorem binaryAlphabetBound_isPoly :
    IsPoly (fun q => stageAlphabetBound (q * q) 2) := by
  have hq2 : IsPoly (fun q : Nat => q * q) :=
    isPoly_mul isPoly_id isPoly_id
  have hm := binaryMoveBound_isPoly
  have hm1 := isPoly_add hm (isPoly_const 1)
  have htail := isPoly_mul (isPoly_mul hm1 hm) hq2
  have hk := isPoly_add (isPoly_const 3) htail
  unfold stageAlphabetBound
  exact hk

private theorem isPoly_pow {f : Nat → Nat} (hf : IsPoly f) :
    ∀ k : Nat, IsPoly (fun n => (f n) ^ k)
  | 0 => by
      obtain ⟨d, c, h⟩ := isPoly_const 1
      refine ⟨d, c, fun n => ?_⟩
      change f n ^ 0 ≤ PolyBound d c n
      rw [Nat.pow_zero]
      exact h n
  | k + 1 => by
      obtain ⟨d, c, h⟩ := isPoly_mul (isPoly_pow hf k) hf
      refine ⟨d, c, fun n => ?_⟩
      change f n ^ (k + 1) ≤ PolyBound d c n
      rw [Nat.pow_succ]
      exact h n

/-- Fixed polynomial envelope for the exact finite horizon bound. -/
theorem binaryLengthBound_isPoly :
    IsPoly (fun q => stageLengthBound (q * q) 2) := by
  have hq2 : IsPoly (fun q : Nat => q * q) :=
    isPoly_mul isPoly_id isPoly_id
  have hN4 : IsPoly (fun q : Nat => (q * q) ^ 4) :=
    isPoly_pow hq2 4
  have hk3 := isPoly_pow binaryAlphabetBound_isPoly 3
  have hd := isPoly_mul (isPoly_mul (isPoly_const 32768) hN4) hk3
  have hd2 := isPoly_pow hd 2
  unfold stageLengthBound stopDenominator
  exact hd2

/-- All polynomial parameters are chosen before `q`; the argument is exactly
`q + gamma + 1` for the binary ground alphabet. -/
theorem binary_polynomial_envelopes : ∃ dM cM dE cE : Nat,
    ∀ q : Nat,
      stageMoveBound (q * q) 2 ≤ PolyBound dM cM (q + 2 + 1) ∧
      stageLengthBound (q * q) 2 ≤ PolyBound dE cE (q + 2 + 1) := by
  obtain ⟨dM, cM, hM⟩ := binaryMoveBound_isPoly
  obtain ⟨dE, cE, hE⟩ := binaryLengthBound_isPoly
  refine ⟨dM, cM, dE, cE, fun q => ⟨?_, ?_⟩⟩
  · exact Nat.le_trans (hM q) (PolyBound_mono
      (Nat.le_trans (Nat.le_add_right q 2) (Nat.le_add_right (q + 2) 1)))
  · exact Nat.le_trans (hE q) (PolyBound_mono
      (Nat.le_trans (Nat.le_add_right q 2) (Nat.le_add_right (q + 2) 1)))

/-- Uniform dyadic coefficient after the polynomial parameters have been fixed. -/
theorem binary_growth_coefficient : ∃ d c : Nat, ∀ q r : Nat,
    1 ≤ r → q ≤ 2 ^ r →
    stageGrowthFactor (q * q) 2 ≤ 2 ^ ((c + 3 * d) * r) := by
  obtain ⟨dM, cM, dE, cE, hp⟩ := binary_polynomial_envelopes
  obtain ⟨d, c, hf⟩ := growthCoefficient_uniform_qr dM cM dE cE
  refine ⟨d, c, ?_⟩
  intro q r hr hq
  have hTwo : 2 ≤ 2 ^ r := by
    have h := pow_two_mono_exp hr
    rw [Nat.pow_one] at h
    exact h
  rw [stageGrowthFactor_q]
  exact hf q 2 (stageMoveBound (q * q) 2) (stageLengthBound (q * q) 2) r
    hr hq hTwo (hp q).1 (hp q).2

/-- The initial binary stage already has the fixed size bound. -/
theorem initialStage_binary_alphabet_le (N : Nat) :
    (initialStage [Letter.x, Letter.y]).A.length ≤ stageAlphabetBound N 2 := by
  change 3 ≤ stageAlphabetBound N 2
  exact Nat.le_trans (Nat.le_refl 3)
    (Nat.le_add_right (2 + 1) _)

/-- The initial binary stage has the standard unit expanded-length bound. -/
theorem initialStage_binary_word_length :
    ∀ w, w ∈ (initialStage [Letter.x, Letter.y]).A → w.length ≤ 1 :=
  initialStage_word_length [Letter.x, Letter.y]

/-- Instantiate `binary_common_list` at the `q^2` ordered-pair vertices. -/
theorem binary_common_list_q {q : Nat} (hq : 1 ≤ q) (st : Stage Letter)
    (hletters : st.letters = [Letter.x, Letter.y])
    (hA : st.A.length ≤ stageAlphabetBound (q * q) 2) :
    ∃ sl : SweepList st,
      sl.moves.length = stageMoveBound (q * q) 2 ∧
      (∀ v, v ∈ sl.moves → v.length ≤ stageLengthBound (q * q) 2) ∧
      (nextStageFull (q * q) st sl.moves).A.length ≤ stageAlphabetBound (q * q) 2 ∧
      ∀ t : StopLaw.IndexedTable (q * q) Letter, StopLaw.GoodAt st sl t := by
  have hN : 1 ≤ q * q := by
    have h := Nat.mul_le_mul hq hq
    rw [Nat.one_mul] at h
    exact h
  exact binary_common_list hN st hletters hA

/-- One full update obeys the fixed expanded-length recurrence. -/
theorem binary_nextStage_word_bound {q L : Nat} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (st : Stage Letter) (sl : SweepList st)
    (hM : sl.moves.length = stageMoveBound (q * q) 2)
    (hshort : ∀ v, v ∈ sl.moves → v.length ≤ stageLengthBound (q * q) 2)
    (hA : ∀ w, w ∈ st.A → w.length ≤ L) :
    ∀ w, w ∈ (nextStageFull (q * q) st sl.moves).A →
      w.length ≤ stageGrowthFactor (q * q) 2 * L := by
  have hN : 1 ≤ q * q := by
    have h := Nat.mul_le_mul hq hq
    rw [Nat.one_mul] at h
    exact h
  have hell : 1 ≤ stageLengthBound (q * q) 2 := lengthBound_pos hN
  intro w hw
  have h := nextStageFull_word_length L (stageLengthBound (q * q) 2) q st sl
    hL hell hA hshort w hw
  rw [hM] at h
  rw [stageGrowthFactor_q]
  exact h

/-!
## The bounded finite common-sweep chain

The existential induction stays in `Prop`: one stage and one common list are
chosen at each step, before any transition table is considered.  This avoids
turning `∀ st, ∃ sl` into a global selector function.
-/

/-- One reached stage, with the uniform size and expanded-word bounds and the
actual `Width.Chain` statement required by `lem:complete-components`. -/
def BinaryChainStage (q i : Nat) (st : Stage Letter) : Prop :=
  st.letters = [Letter.x, Letter.y] ∧
  st.A.length ≤ stageAlphabetBound (q * q) 2 ∧
  (∀ w, w ∈ st.A → w.length ≤ (stageGrowthFactor (q * q) 2) ^ i) ∧
  ∀ t : StopLaw.IndexedTable (q * q) Letter,
    Chain (Edge t (initialStage [Letter.x, Letter.y]).A) i (Edge t st.A)

private theorem one_le_growthFactor_binary (q : Nat) :
    1 ≤ stageGrowthFactor (q * q) 2 := by
  unfold stageGrowthFactor
  exact Nat.le_add_right 1 _

private theorem one_le_growthFactor_pow_binary (q : Nat) : ∀ i : Nat,
    1 ≤ (stageGrowthFactor (q * q) 2) ^ i
  | 0 => by
      rw [Nat.pow_zero]
  | i + 1 => by
      have h := Nat.mul_le_mul (one_le_growthFactor_pow_binary q i)
        (one_le_growthFactor_binary q)
      rw [Nat.one_mul, ← Nat.pow_succ] at h
      exact h

/-- The bounded finite chain of `lem:width`, instantiated by the finite
alternative to `lem:common-list`. -/
theorem exists_binary_chain_stage {q : Nat} (hq : 1 ≤ q) :
    ∀ i : Nat, ∃ st : Stage Letter, BinaryChainStage q i st := by
  intro i
  induction i with
  | zero =>
      refine ⟨initialStage [Letter.x, Letter.y], rfl,
        initialStage_binary_alphabet_le (q * q), ?_, ?_⟩
      · intro w hw
        rw [Nat.pow_zero]
        exact initialStage_binary_word_length w hw
      · intro t
        exact Chain.start
  | succ i ih =>
      obtain ⟨st, hletters, hsize, hwords, hchain⟩ := ih
      obtain ⟨sl, hM, hshort, hnextsize, hgood⟩ :=
        binary_common_list_q hq st hletters hsize
      let next : Stage Letter := nextStageFull (q * q) st sl.moves
      have hnextletters : next.letters = [Letter.x, Letter.y] := by
        change st.letters = [Letter.x, Letter.y]
        exact hletters
      refine ⟨next, hnextletters, hnextsize, ?_, ?_⟩
      · intro w hw
        have hb := binary_nextStage_word_bound
          (L := (stageGrowthFactor (q * q) 2) ^ i)
          hq (one_le_growthFactor_pow_binary q i) st sl hM hshort hwords w hw
        rw [Nat.pow_succ]
        rw [Nat.mul_comm (stageGrowthFactor (q * q) 2)
          ((stageGrowthFactor (q * q) 2) ^ i)] at hb
        exact hb
      · intro t
        obtain ⟨cov, back⟩ := hgood t
        have hd := concrete_doubles_full t st sl (q * q) (fun p => p)
          (fun x y he => he) cov
        exact Chain.next (hchain t) hd

end SWP
