import SWP.S01Separation.SeparatorMinimum
import SWP.S02Identities.LogTransfer

/-! # The two real bounds from short permutation identities

The dyadic hypotheses allow an arbitrary initial scale. For the identity
lengths we enlarge the scale once and restrict the resulting identity.
For separation we use the first failed budget from `DyadicSeparation`. -/
namespace SWP
open Growth DyadicCalendar

theorem hS_le_hT (k : Nat) : hS k ≤ hT k := by
  obtain ⟨u, v, ⟨hne, agrees⟩, hu, hv⟩ := (hT_spec k).1
  rw [← hu]
  exact (hS_spec k).2 u v ⟨hne, fun t _ => agrees t⟩ (hu.trans hv.symm)

theorem hT_mono {j k : Nat} (le : j ≤ k) : hT j ≤ hT k := by
  obtain ⟨u, v, ⟨hne, agrees⟩, hu, hv⟩ := (hT_spec k).1
  rw [← hu]
  exact (hT_spec j).2 u v ⟨hne, agrees.restrict le⟩ (hu.trans hv.symm)

/-- An eventual dyadic bound yields a bound at every degree at least two. -/
theorem hT_bound_of_short (short : ShortIdentities) :
    ∃ A : Nat, ∀ k : Nat, 2 ≤ k → hT k ≤ QuasiBound A (ceilLog k) := by
  obtain ⟨C, r₀, h⟩ := short
  refine ⟨C * (r₀ + 1)^2, ?_⟩
  intro k hk
  let r := (r₀ + 1) * ceilLog k
  have start : r₀ ≤ r := (Nat.le_succ r₀).trans
    (Nat.le_mul_of_pos_right _ (ceilLog_positive hk))
  have fits : k ≤ 2^r := ceilLog_le.mp (Nat.le_mul_of_pos_left _ (Nat.succ_pos r₀))
  have bound := (hT_mono fits).trans ((identityBudget_iff_hT _ _).mp (h r start))
  unfold QuasiBound at bound ⊢
  rwa [show C * (r * r) = C * (r₀ + 1)^2 * (ceilLog k * ceilLog k) by
    dsimp [r]; ring] at bound

theorem log_of_quasi {m k A : Nat} (hk : 2 ≤ k) (pos : 0 < m)
    (le : m ≤ QuasiBound A (ceilLog k)) :
    Real.log m ≤ (4 * A / Real.log 2) * (Real.log k)^2 := by
  have two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have scale := log_mul_ceilLog_le_two hk
  have sq := pow_le_pow_left₀ (by positivity) scale 2
  have bound : (m : ℝ) ≤ (2 : ℝ) ^ (A * (ceilLog k * ceilLog k)) := by
    unfold QuasiBound at le
    exact_mod_cast le
  have lg := Real.log_le_log (by exact_mod_cast pos : (0 : ℝ) < m) bound
  rw [Real.log_pow] at lg
  push_cast at lg
  refine lg.trans ?_
  calc
    _ = (A : ℝ) * ((ceilLog k : ℝ) * Real.log 2)^2 / Real.log 2 := by
      field_simp
    _ ≤ (A : ℝ) * (2 * Real.log k)^2 / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg A)) two.le
    _ = _ := by ring

/-- Theorem 2.1, conditional only on the uniform permutation identities. -/
theorem identity_lengths_of_permutations (hp : ShortPermutationIdentities) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Nat, 2 ≤ k →
      max (Real.log (hS k)) (Real.log (hT k)) ≤ C * (Real.log k)^2 := by
  obtain ⟨A, h⟩ := hT_bound_of_short (shortIdentities_of_permutations hp)
  refine ⟨4 * (A + 1 : ℝ) / Real.log 2, by positivity, ?_⟩
  intro k hk
  have b : hT k ≤ QuasiBound (A + 1) (ceilLog k) :=
    (h k hk).trans (quasiBound_mono_coeff (Nat.le_succ A))
  have both := max_le (log_of_quasi hk (hS_pos k) ((hS_le_hT k).trans b))
    (log_of_quasi hk (hT_pos k) b)
  push_cast at both
  exact both

/-- The failed budget at scale r gives the coefficient
`log 2 / sqrt (D * log 2)`, independent of n and r. -/
theorem exp_sqrt_le_dyadic {D n r : Nat} (hD : 0 < D) (hn : 0 < n)
    (fail : n < QuasiBound D r) :
    Real.exp (Real.log 2 / Real.sqrt (D * Real.log 2) * Real.sqrt (Real.log n)) ≤
      ((2 ^ r : Nat) : ℝ) := by
  have two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have pos : 0 < (D : ℝ) * Real.log 2 := by positivity
  have h : (n : ℝ) < (2 : ℝ) ^ (D * (r * r)) := by
    unfold QuasiBound at fail
    exact_mod_cast fail
  have lg := Real.log_lt_log (by exact_mod_cast hn : (0 : ℝ) < n) h
  rw [Real.log_pow] at lg
  push_cast at lg
  have rt : Real.sqrt (Real.log n) ≤ (r : ℝ) * Real.sqrt (D * Real.log 2) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt pos.le]
    exact lg.le.trans_eq (by ring)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.le_log_iff_exp_le (by positivity),
    Real.log_pow]
  refine (mul_le_mul_of_nonneg_left rt (by positivity :
    0 ≤ Real.log 2 / Real.sqrt (D * Real.log 2))).trans_eq ?_
  field_simp

/-- The real-logarithm conversion at every sufficiently large *integer*
length. The same pair defeats every smaller DFA. -/
theorem separation_of_dyadic (h : DyadicSeparation) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ Balanced u v ∧
        Real.exp (c * Real.sqrt (Real.log n)) ≤ (sep u v : ℝ) := by
  obtain ⟨D, N, pos, witness⟩ := h
  refine ⟨Real.log 2 / Real.sqrt (D * Real.log 2), by positivity, max N 1, ?_⟩
  intro n hn
  obtain ⟨r, _, fail, u, v, hu, hv, ne, bal, hard⟩ := witness n ((le_max_left _ _).trans hn)
  refine ⟨u, v, hu, hv, ne, bal, (exp_sqrt_le_dyadic pos ((le_max_right _ _).trans hn) fail).trans ?_⟩
  exact_mod_cast ((hard_iff_lt_sep ne).mp hard).le

/-- Theorem 1.1 from the one remaining permutation-identity input. -/
theorem separation_of_permutations (hp : ShortPermutationIdentities) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ Balanced u v ∧
        Real.exp (c * Real.sqrt (Real.log n)) ≤ (sep u v : ℝ) :=
  separation_of_dyadic (dyadicSeparation_of_permutations hp)

end SWP
