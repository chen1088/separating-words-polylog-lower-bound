import SWP.S02Identities.CommonReturn
import SWP.S02Identities.GrowthStage

/-! Dyadic inputs and the all-length, balanced separation conclusion.
The two short-word assertions below are explicit hypotheses. All coefficients
and starting scales are chosen before the state and word lengths vary. -/
namespace SWP
open Growth

def ShortPermutationIdentities : Prop :=
  ∃ C r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
    ∃ u v : Word, SIdentity (2 ^ r) u v ∧ u.length = v.length ∧
      u.length ≤ QuasiBound C r

def ShortReturns : Prop :=
  ∃ C r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
    ∃ W : Word, CommonReturn (2 ^ r) W ∧ 1 ≤ W.length ∧
      W.length ≤ QuasiBound C r

def ShortIdentities : Prop :=
  ∃ C r₀ : Nat, ∀ r : Nat, r₀ ≤ r → IdentityBudget (2 ^ r) (QuasiBound C r)

/-- Every sufficiently large length admits a balanced pair hard for all DFAs
of at most 2^r states, where n < 2^(D*r²). -/
def DyadicSeparation : Prop :=
  ∃ D N : Nat, 0 < D ∧ ∀ n : Nat, N ≤ n →
    ∃ r : Nat, 1 ≤ r ∧ n < QuasiBound D r ∧
      ∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ Balanced u v ∧ Hard (2 ^ r) u v

/-- Interleave the same common return into both sides of the permutation identity. -/
theorem shortIdentities_of_permutations_and_returns
    (hp : ShortPermutationIdentities) (hw : ShortReturns) : ShortIdentities := by
  obtain ⟨A, p, perm⟩ := hp
  obtain ⟨B, w, ret⟩ := hw
  refine ⟨A + 2 * B + 2, p + w + 1, ?_⟩
  intro r hr
  have hpw := Nat.le_trans (Nat.le_succ (p + w)) hr
  have hr1 : 1 ≤ r := Nat.le_trans (Nat.le_add_left 1 (p + w)) hr
  obtain ⟨u, v, hid, heq, hu⟩ := perm r (Nat.le_trans (Nat.le_add_right p w) hpw)
  obtain ⟨W, hW, _, hlen⟩ := ret r (Nat.le_trans (Nat.le_add_left w p) hpw)
  refine ⟨code W u, code W v, transfer hW.letters hid, ?_, ?_⟩
  · rw [code_length, code_length, heq]
  · rw [code_length]
    exact transfer_code_quasi hr1 hu hlen

/-- Finite search between a feasible and an infeasible budget. -/
private theorem budget_crossing (B : Nat → Nat) (s n : Nat) (lo : B s ≤ n)
    (m : Nat) (hi : n < B (s + m)) :
    ∃ r, s ≤ r ∧ B r ≤ n ∧ n < B (r + 1) := by
  induction m with
  | zero => exact (Nat.lt_irrefl n (Nat.lt_of_lt_of_le hi lo)).elim
  | succ m ih =>
    cases Nat.lt_or_ge n (B (s + m)) with
    | inl lt => exact ih lt
    | inr ge => exact ⟨s + m, Nat.le_add_right s m, ge, hi⟩

private theorem next_budget_le (C : Nat) {r : Nat} (hr : 1 ≤ r) :
    2 * QuasiBound C (r + 1) ≤ QuasiBound (C * 4 + 1) r := by
  have h : r + 1 ≤ 2 * r := by
    rw [Nat.two_mul]
    exact Nat.add_le_add_left hr r
  have sq : (r + 1) * (r + 1) ≤ 4 * (r * r) := by
    have hs := Nat.mul_le_mul h h
    rw [Nat.mul_assoc 2 r _, ← Nat.mul_assoc r 2 r, Nat.mul_comm r 2,
      Nat.mul_assoc 2 r r, ← Nat.mul_assoc 2 2 (r * r)] at hs
    exact hs
  unfold QuasiBound
  rw [Nat.mul_comm 2 _, ← Nat.pow_succ]
  apply pow_two_mono_exp
  rw [Nat.add_mul (C * 4) 1 (r * r), Nat.one_mul, Nat.mul_assoc C 4 _]
  exact Nat.add_le_add (Nat.mul_le_mul_left C sq) (one_le_square hr)

/-- Pay for both blocks in the balanced pair, then use the first failed
budget to bound n in terms of the chosen state scale. -/
theorem dyadicSeparation_of_shortIdentities (h : ShortIdentities) : DyadicSeparation := by
  obtain ⟨C, r₀, identities⟩ := h
  let s := r₀ + 1
  let B := fun r => 2 * QuasiBound (C + 1) r
  refine ⟨(C + 1) * 4 + 1, B s, Nat.succ_pos _, ?_⟩
  intro n hn
  have hi : n < B (s + (n + 1)) := by
    let t := s + (n + 1)
    have ht : n + 1 ≤ t := Nat.le_add_left _ _
    have ht1 : 1 ≤ t := Nat.le_trans (Nat.succ_pos n) ht
    have ht2 : t * t ≤ (C + 1) * (t * t) := by
      have le := Nat.mul_le_mul_right (t * t) (Nat.succ_pos C)
      rw [Nat.one_mul] at le
      exact le
    have he := Nat.le_trans ht (Nat.le_trans (le_square ht1) ht2)
    have hv : n + 1 ≤ QuasiBound (C + 1) t := Nat.le_trans he (le_two_pow _)
    change n + 1 ≤ 2 * QuasiBound (C + 1) t
    rw [Nat.two_mul]
    exact Nat.le_trans hv (Nat.le_add_right _ _)
  obtain ⟨r, hsr, fits, fails⟩ := budget_crossing B s n hn (n + 1) hi
  have hr : 1 ≤ r := Nat.le_trans (Nat.succ_pos r₀) hsr
  refine ⟨r, hr, Nat.lt_of_lt_of_le fails (next_budget_le (C + 1) hr), ?_⟩
  have hbudget := identities r (Nat.le_trans (Nat.le_succ r₀) hsr)
  have hcost := Nat.mul_le_mul_left 2 (quasiBound_mono_coeff (r := r) (Nat.le_succ C))
  exact balanced_threshold hbudget (Nat.le_trans hcost fits)

theorem dyadicSeparation_of_permutations_and_returns
    (hp : ShortPermutationIdentities) (hw : ShortReturns) : DyadicSeparation :=
  dyadicSeparation_of_shortIdentities (shortIdentities_of_permutations_and_returns hp hw)

end SWP
