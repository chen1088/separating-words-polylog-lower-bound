import SWP.S02Identities.FullGrowth

/-! # Iterated polynomial growth and the return-word length bound

The stage update supplies a uniform polynomial factor
`P(q, |Gamma|)` such that every update satisfies `L_{k+1} ≤ P * L_k`.
Running at most `2r` updates with `q, |Gamma| ≤ 2^r` gives a uniform
quasi-polynomial envelope `2^(C*r^2)`.  The final return word contributes one
additional polynomial factor, which is absorbed without changing the form of
the envelope.

All constants below are explicit natural numbers.  In particular, the
quasi-polynomial exponent depends only on the fixed polynomial degree `d` and
coefficient bound `c` supplied for the stage factor, not on the number of
stages or on `q`. -/

namespace SWP.Growth

/-! ## Bare iteration -/

/-! ## Explicit linear bound from a polynomial factor at dyadic scale -/

private theorem add_two_le_three_mul {r : Nat} (hr : 1 ≤ r) :
    r + 2 ≤ 3 * r := by
  have h2 : 2 ≤ 2 * r := by
    have h := Nat.mul_le_mul_left 2 hr
    rw [Nat.mul_one] at h
    exact h
  have h := Nat.add_le_add_left h2 r
  have heq : r + 2 * r = 3 * r := by
    have h' := Nat.add_mul 1 2 r
    rw [Nat.one_mul] at h'
    exact h'.symm
  exact Nat.le_trans h (Nat.le_of_eq heq)

/-- A polynomial factor evaluated at `n + 1 ≤ 2^(r+2)` is bounded by
`2^((c + 3d)r)`. -/
theorem polyBound_le_two_pow_linear {d c r n : Nat}
    (hr : 1 ≤ r) (hn : n + 1 ≤ 2 ^ (r + 2)) :
    PolyBound d c n ≤ 2 ^ ((c + 3 * d) * r) := by
  unfold PolyBound
  have hpow : (n + 1) ^ d ≤ (2 ^ (r + 2)) ^ d :=
    Nat.pow_le_pow_left hn d
  have hpow2 : (2 ^ (r + 2)) ^ d = 2 ^ ((r + 2) * d) :=
    (Nat.pow_mul 2 (r + 2) d).symm
  have hc : c ≤ 2 ^ c := le_two_pow c
  have h1 : c * (n + 1) ^ d ≤ c * 2 ^ ((r + 2) * d) :=
    Nat.le_trans (Nat.mul_le_mul_left c hpow)
      (Nat.le_of_eq (by rw [hpow2]))
  have h2 : c * 2 ^ ((r + 2) * d) ≤
      2 ^ c * 2 ^ ((r + 2) * d) :=
    Nat.mul_le_mul_right (2 ^ ((r + 2) * d)) hc
  have h3 : 2 ^ c * 2 ^ ((r + 2) * d) =
      2 ^ (c + (r + 2) * d) :=
    (Nat.pow_add 2 c ((r + 2) * d)).symm
  have hc_le : c ≤ c * r := by
    have h := Nat.mul_le_mul_left c hr
    rw [Nat.mul_one] at h
    exact h
  have hd_le : (r + 2) * d ≤ (3 * d) * r := by
    have hle := Nat.mul_le_mul_right d (add_two_le_three_mul hr)
    have heq : (3 * r) * d = (3 * d) * r := by
      calc
        (3 * r) * d = 3 * (r * d) := Nat.mul_assoc _ _ _
        _ = 3 * (d * r) := by rw [Nat.mul_comm r d]
        _ = (3 * d) * r := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_trans hle (Nat.le_of_eq heq)
  have hexp : c + (r + 2) * d ≤ (c + 3 * d) * r := by
    have hsum := Nat.add_le_add hc_le hd_le
    have heq : c * r + (3 * d) * r = (c + 3 * d) * r :=
      (Nat.add_mul c (3 * d) r).symm
    exact Nat.le_trans hsum (Nat.le_of_eq heq)
  have h4 : 2 ^ (c + (r + 2) * d) ≤ 2 ^ ((c + 3 * d) * r) :=
    pow_two_mono_exp hexp
  exact Nat.le_trans h1 (Nat.le_trans h2
    (Nat.le_trans (Nat.le_of_eq h3) h4))

/-! ## Repeated polynomial growth -/

/-! ## Final return-word length estimate -/

open SWP.ConcreteSweep SWP.Sweep

/-! ## Concrete instantiation of the stage recurrence -/

theorem wordGrowthFactor_mono {M M' ell ell' q q' : Nat}
    (hM : M ≤ M') (hell : ell ≤ ell') (hq : q ≤ q') :
    WordGrowthFactor M ell q ≤ WordGrowthFactor M' ell' q' := by
  unfold WordGrowthFactor
  have hqq : q * q ≤ q' * q' := Nat.mul_le_mul hq hq
  have h2q : 2 * (q * q) ≤ 2 * (q' * q') :=
    Nat.mul_le_mul_left 2 hqq
  have hprod : 2 * (q * q) * M ≤ 2 * (q' * q') * M' :=
    Nat.mul_le_mul h2q hM
  have hplus : 2 * (q * q) * M + 1 ≤ 2 * (q' * q') * M' + 1 :=
    Nat.add_le_add hprod (Nat.le_refl 1)
  have hmul := Nat.mul_le_mul hplus hell
  exact Nat.add_le_add_left hmul 1

/-- The uniform stage factor is polynomial wherever the uniform move-count and
    move-length bounds are polynomial. -/
theorem wordGrowthFactor_isPoly (dM cM dE cE : Nat) :
    IsPoly (fun n => WordGrowthFactor
      (PolyBound dM cM n) (PolyBound dE cE n) n) := by
  change IsPoly (fun n => 1 +
    (2 * (n * n) * PolyBound dM cM n + 1) *
      PolyBound dE cE n)
  have hM : IsPoly (fun n => PolyBound dM cM n) :=
    ⟨dM, cM, fun n => Nat.le_refl _⟩
  have hE : IsPoly (fun n => PolyBound dE cE n) :=
    ⟨dE, cE, fun n => Nat.le_refl _⟩
  have hq2 : IsPoly (fun n => n * n) := isPoly_mul isPoly_id isPoly_id
  have h2q2 : IsPoly (fun n => 2 * (n * n)) :=
    isPoly_mul_const 2 hq2
  have h2q2M : IsPoly (fun n => 2 * (n * n) * PolyBound dM cM n) :=
    isPoly_mul h2q2 hM
  have hplus : IsPoly (fun n =>
      2 * (n * n) * PolyBound dM cM n + 1) :=
    isPoly_add h2q2M (isPoly_const 1)
  have hprod : IsPoly (fun n =>
      (2 * (n * n) * PolyBound dM cM n + 1) *
        PolyBound dE cE n) :=
    isPoly_mul hplus hE
  exact isPoly_add (isPoly_const 1) hprod

theorem wordGrowthFactor_le_polyBound
    {dM cM dE cE n q M ell : Nat}
    (hq : q ≤ n)
    (hM : M ≤ PolyBound dM cM n)
    (hell : ell ≤ PolyBound dE cE n) :
    WordGrowthFactor M ell q ≤
      WordGrowthFactor (PolyBound dM cM n) (PolyBound dE cE n) n :=
  wordGrowthFactor_mono hM hell hq

theorem exists_wordGrowthFactor_polyBound (dM cM dE cE : Nat) :
    ∃ d c, ∀ n q M ell,
      q ≤ n →
      M ≤ PolyBound dM cM n →
      ell ≤ PolyBound dE cE n →
      WordGrowthFactor M ell q ≤ PolyBound d c n := by
  obtain ⟨d, c, h⟩ := wordGrowthFactor_isPoly dM cM dE cE
  refine ⟨d, c, ?_⟩
  intro n q M ell hq hM hell
  exact Nat.le_trans (wordGrowthFactor_le_polyBound hq hM hell) (h n)

/-- The final return-word multiplier is bounded by the stage factor whenever
    `q` and `ell` are positive. -/
theorem return_multiplier_le_wordGrowthFactor {M ell q : Nat}
    (hq : 1 ≤ q) (hell : 1 ≤ ell) :
    2 + M * ell ≤ WordGrowthFactor M ell q := by
  have hqq : 1 ≤ q * q := by
    have h := Nat.mul_le_mul hq hq
    rw [Nat.one_mul] at h
    exact h
  have h2q : 2 ≤ 2 * (q * q) := by
    have h := Nat.mul_le_mul_left 2 hqq
    rw [Nat.mul_one] at h
    exact h
  have h2qM : 2 * M ≤ 2 * (q * q) * M :=
    Nat.mul_le_mul_right M h2q
  have hM2 : M ≤ 2 * M := by
    have h := Nat.le_add_right M M
    rw [← Nat.two_mul M] at h
    exact h
  have hMell : M * ell ≤ (2 * M) * ell :=
    Nat.mul_le_mul_right ell hM2
  have h2qMell : (2 * M) * ell ≤ (2 * (q * q) * M) * ell :=
    Nat.mul_le_mul_right ell h2qM
  have hMell' : M * ell ≤ 2 * (q * q) * M * ell :=
    Nat.le_trans hMell h2qMell
  have h2 : 2 ≤ 1 + ell := by
    have h := Nat.add_le_add hell (Nat.le_refl 1)
    change 2 ≤ ell + 1 at h
    rw [Nat.add_comm ell 1] at h
    exact h
  have hsum : 2 + M * ell ≤
      (1 + ell) + 2 * (q * q) * M * ell :=
    Nat.add_le_add h2 hMell'
  have hEq : (1 + ell) + 2 * (q * q) * M * ell =
      1 + (2 * (q * q) * M + 1) * ell := by
    calc
      (1 + ell) + 2 * (q * q) * M * ell
          = 1 + (ell + 2 * (q * q) * M * ell) :=
              Nat.add_assoc 1 ell
                (2 * (q * q) * M * ell)
      _ = 1 + (2 * (q * q) * M * ell + ell) :=
              by rw [Nat.add_comm ell (2 * (q * q) * M * ell)]
      _ = 1 + (2 * (q * q) * M + 1) * ell :=
              by rw [Nat.add_mul (2 * (q * q) * M) 1 ell,
                Nat.one_mul]
  unfold WordGrowthFactor
  exact Nat.le_trans hsum (Nat.le_of_eq hEq)

end SWP.Growth
