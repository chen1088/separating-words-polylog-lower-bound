import SWP.S02Identities.ConcreteSweep
import SWP.S02Identities.GrowthStage
import SWP.Foundations.Sampling

/-! # Finite sampling estimates

The covering lemma bounds the number of samples needed to meet every Boolean
requirement. The stopped-walk estimates in §2 supply the success probabilities.
-/

namespace SWP.Sampling

section
variable {α : Type}

/-! ### Constructive power estimates replacing exponential inequalities -/

/-- The first two terms of the binomial expansion of `(a + 1)^(n + 1)`. -/
theorem pow_succ_add_le (a n : Nat) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero =>
      have ha : a ^ (0 + 1) = a := by
        rw [Nat.pow_succ a 0, Nat.pow_zero a, Nat.one_mul]
      have hb : (0 + 1) * a ^ 0 = 1 := by
        rw [Nat.pow_zero a, Nat.one_mul]
      have hc : (a + 1) ^ (0 + 1) = a + 1 := by
        rw [Nat.pow_succ (a + 1) 0, Nat.pow_zero (a + 1), Nat.one_mul]
      rw [ha, hb, hc]
  | succ n ih =>
      have hmul := Nat.mul_le_mul_right (a + 1) ih
      have hright : (a + 1) ^ (n + 1) * (a + 1) =
          (a + 1) ^ (n + 1 + 1) :=
        (Nat.pow_succ (a + 1) (n + 1)).symm
      have hcoef : (n + 1) * a ^ (n + 1) + a ^ (n + 1) =
          (n + 1 + 1) * a ^ (n + 1) := by
        have h1 : (n + 1 + 1) * a ^ (n + 1) =
            (n + 1) * a ^ (n + 1) + 1 * a ^ (n + 1) :=
          Nat.add_mul (n + 1) 1 (a ^ (n + 1))
        rw [Nat.one_mul (a ^ (n + 1))] at h1
        exact h1.symm
      have hexp : (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) =
          a ^ (n + 1 + 1) + ((n + 1 + 1) * a ^ (n + 1)) +
            (n + 1) * a ^ n := by
        calc
          (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1)
              = (a ^ (n + 1) + (n + 1) * a ^ n) * a +
                (a ^ (n + 1) + (n + 1) * a ^ n) := by
                  rw [Nat.mul_succ]
          _ = (a ^ (n + 1) * a + ((n + 1) * a ^ n) * a) +
                (a ^ (n + 1) + (n + 1) * a ^ n) := by
                  rw [Nat.add_mul (a ^ (n + 1)) ((n + 1) * a ^ n) a]
          _ = (a ^ (n + 1 + 1) + (n + 1) * a ^ (n + 1)) +
                (a ^ (n + 1) + (n + 1) * a ^ n) := by
                  rw [← Nat.pow_succ a (n + 1),
                    Nat.mul_assoc (n + 1) (a ^ n) a,
                    ← Nat.pow_succ a n]
          _ = a ^ (n + 1 + 1) +
                ((n + 1) * a ^ (n + 1) +
                  (a ^ (n + 1) + (n + 1) * a ^ n)) := by
                  rw [Nat.add_assoc (a ^ (n + 1 + 1))
                    ((n + 1) * a ^ (n + 1))
                    (a ^ (n + 1) + (n + 1) * a ^ n)]
          _ = a ^ (n + 1 + 1) +
                (((n + 1) * a ^ (n + 1) + a ^ (n + 1)) +
                  (n + 1) * a ^ n) := by
                  rw [← Nat.add_assoc ((n + 1) * a ^ (n + 1))
                    (a ^ (n + 1)) ((n + 1) * a ^ n)]
          _ = a ^ (n + 1 + 1) + ((n + 1 + 1) * a ^ (n + 1)) +
                (n + 1) * a ^ n := by
                  rw [hcoef]
                  exact (Nat.add_assoc (a ^ (n + 1 + 1))
                    ((n + 1 + 1) * a ^ (n + 1))
                    ((n + 1) * a ^ n)).symm
      rw [hright, hexp] at hmul
      have hle : a ^ (n + 1 + 1) + (n + 1 + 1) * a ^ (n + 1) ≤
          a ^ (n + 1 + 1) + (n + 1 + 1) * a ^ (n + 1) +
            (n + 1) * a ^ n := Nat.le_add_right _ _
      exact Nat.le_trans hle hmul

/-- The one-block estimate `(1 - 1/D)^D ≤ 1/2`, cross-multiplied in `Nat`. -/
theorem two_mul_pred_pow_le (D : Nat) (hD : 2 ≤ D) :
    2 * (D - 1) ^ D ≤ D ^ D := by
  cases D with
  | zero =>
      exact False.elim (Nat.lt_irrefl 0
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hD))
  | succ D' =>
      cases D' with
      | zero =>
          exact False.elim (Nat.lt_irrefl 1
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hD))
      | succ d =>
          have hmain := pow_succ_add_le (d + 1) (d + 1)
          have hfirst : (d + 1) ^ (d + 1 + 1) ≤
              (d + 2) * (d + 1) ^ (d + 1) := by
            have hpow : (d + 1) ^ (d + 1 + 1) =
                (d + 1) ^ (d + 1) * (d + 1) :=
              Nat.pow_succ (d + 1) (d + 1)
            rw [hpow, Nat.mul_comm ((d + 1) ^ (d + 1)) (d + 1)]
            exact Nat.mul_le_mul_right ((d + 1) ^ (d + 1))
              (Nat.le_of_lt (Nat.lt_succ_self (d + 1)))
          have htwo : (d + 1) ^ (d + 1 + 1) +
              (d + 1) ^ (d + 1 + 1) ≤
              (d + 1) ^ (d + 1 + 1) +
                (d + 2) * (d + 1) ^ (d + 1) :=
            Nat.add_le_add_left hfirst ((d + 1) ^ (d + 1 + 1))
          have htotal := Nat.le_trans htwo hmain
          rw [← Nat.two_mul ((d + 1) ^ (d + 1 + 1))] at htotal
          exact htotal

/-- The repeated-block estimate `(1 - 1/D)^(D * k) ≤ 2^(-k)`, cross-multiplied:
`2^k * (D - 1)^(D * k) ≤ D^(D * k)`. -/
theorem two_pow_mul_pred_pow_le (D k : Nat) (hD : 2 ≤ D) :
    2 ^ k * (D - 1) ^ (D * k) ≤ D ^ (D * k) := by
  induction k with
  | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero, Nat.pow_zero,
        Nat.mul_one]
  | succ k ih =>
      have hbase := two_mul_pred_pow_le D hD
      have hmul := Nat.mul_le_mul ih hbase
      have hleft : (2 ^ k * (D - 1) ^ (D * k)) *
            (2 * (D - 1) ^ D) =
          2 ^ (k + 1) * (D - 1) ^ (D * (k + 1)) := by
        have hswap : (2 ^ k * (D - 1) ^ (D * k)) * 2 =
            (2 ^ k * 2) * (D - 1) ^ (D * k) := by
          calc
            2 ^ k * (D - 1) ^ (D * k) * 2
                = 2 ^ k * ((D - 1) ^ (D * k) * 2) :=
                  Nat.mul_assoc (2 ^ k) ((D - 1) ^ (D * k)) 2
            _ = 2 ^ k * (2 * (D - 1) ^ (D * k)) :=
                  by rw [Nat.mul_comm ((D - 1) ^ (D * k)) 2]
            _ = (2 ^ k * 2) * (D - 1) ^ (D * k) :=
                  (Nat.mul_assoc (2 ^ k) 2
                    ((D - 1) ^ (D * k))).symm
        calc
          (2 ^ k * (D - 1) ^ (D * k)) * (2 * (D - 1) ^ D)
              = ((2 ^ k * (D - 1) ^ (D * k)) * 2) *
                (D - 1) ^ D :=
                  (Nat.mul_assoc (2 ^ k * (D - 1) ^ (D * k)) 2
                    ((D - 1) ^ D)).symm
          _ = ((2 ^ k * 2) * (D - 1) ^ (D * k)) *
                (D - 1) ^ D := by rw [hswap]
          _ = (2 ^ k * 2) *
                ((D - 1) ^ (D * k) * (D - 1) ^ D) :=
                  Nat.mul_assoc (2 ^ k * 2) ((D - 1) ^ (D * k))
                    ((D - 1) ^ D)
          _ = 2 ^ (k + 1) *
                (D - 1) ^ (D * k + D) := by
                  rw [← Nat.pow_succ 2 k,
                    ← Nat.pow_add (D - 1) (D * k) D]
          _ = 2 ^ (k + 1) * (D - 1) ^ (D * (k + 1)) := by
                  rw [← Nat.mul_succ D k]
      have hright : D ^ (D * k) * D ^ D = D ^ (D * (k + 1)) := by
        rw [← Nat.pow_add D (D * k) D, ← Nat.mul_succ D k]
      rw [hleft, hright] at hmul
      exact hmul

/-- Weak cross-multiplied decay estimate: if `N ≤ 2^k`, then
`N * (D - 1)^(D * k) ≤ D^(D * k)`, i.e. `(1 - 1/D)^(D * k) ≤ 1/N`.
Taking `N = 32 q^4` and `D = ρ⁻¹` replaces the truncation error estimate
`(1 - ρ)^ℓ ≤ exp(-ρℓ) ≤ 1/(32 q^4)` at `ℓ = D * k`. -/
theorem mul_pred_pow_le_of_le_pow (D k N : Nat) (hD : 2 ≤ D)
    (hN : N ≤ 2 ^ k) :
    N * (D - 1) ^ (D * k) ≤ D ^ (D * k) := by
  have hpow := two_pow_mul_pred_pow_le D k hD
  have hmul := Nat.mul_le_mul_right ((D - 1) ^ (D * k)) hN
  exact Nat.le_trans hmul hpow

/-- If the requirement count is below `2^k`, then `D * k` samples give a
positive mass of successful tuples, replacing `J exp(-M/D) ≤ 1/2`. -/
theorem threshold_pow_lt (D k J : Nat) (hD : 2 ≤ D) (hJ : J < 2 ^ k) :
    J * (D - 1) ^ (D * k) < D ^ (D * k) := by
  have hbase := two_pow_mul_pred_pow_le D k hD
  have hD1 : 0 < D - 1 := by
    cases D with
    | zero =>
        exact False.elim (Nat.lt_irrefl 0
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hD))
    | succ D' =>
        cases D' with
        | zero =>
            exact False.elim (Nat.lt_irrefl 1
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hD))
        | succ d => exact Nat.zero_lt_succ d
  have hpos : 0 < (D - 1) ^ (D * k) :=
    Nat.pow_pos (n := D * k) hD1
  have hstep : J * (D - 1) ^ (D * k) <
      2 ^ k * (D - 1) ^ (D * k) :=
    Nat.mul_lt_mul_of_pos_right hJ hpos
  exact Nat.lt_of_lt_of_le hstep hbase

/-! ### Reusable covering-list interface -/

/-- A finite list of samples covers a list of Boolean requirements when every
requirement is true on at least one sample. -/
def Covers (reqs : List (α → Bool)) (samples : List α) : Prop :=
  ∀ r, r ∈ reqs → ∃ a, a ∈ samples ∧ r a = true

end

section
variable {α : Type}

private theorem scaledSum (c : Nat) (f : α → Nat) (xs : List α) :
    c * wsum f xs = wsum (fun a => c * f a) xs := by
  induction xs with
  | nil => exact Nat.mul_zero _
  | cons a xs ih =>
    rw [wsum_cons, Nat.mul_add, ih, wsum_cons]

/-- D is an upper bound on inverse success probability, independent of
    the total weight W. Every selected sample belongs to the support. -/
theorem weighted_cover (w : α → Nat) (xs : List α) (rs : List (α → Bool))
    (D k : Nat) (hD : 2 ≤ D) (hW : 0 < wsum w xs)
    (hit : ∀ r, r ∈ rs → wsum w xs ≤ D * masked w r xs) (hj : rs.length < 2 ^ k) :
    ∃ u : List α, u.length = D*k ∧ (∀ a, a ∈ u → a ∈ xs) ∧ Covers rs u ∧
      0 < tupleWeight w u := by
  let m := D*k
  let W := wsum w xs
  have point (r : α → Bool) (hr : r ∈ rs) :
      D^m * masked (tupleWeight w) (allFail r) (seqs xs m) ≤ (D-1)^m * W^m := by
    rw [productFailureWeight, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (failure_mul_le_pred _ _ _ _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hD)
      (failureWeight_partition w xs r) (hit r hr)) _
  have union := Nat.mul_le_mul_left (D^m) (masked_union_le (tupleWeight w) rs (seqs xs m))
  rw [scaledSum] at union
  have scaleBound : wsum (fun r => D^m * masked (tupleWeight w) (allFail r) (seqs xs m)) rs ≤
      wsum (fun _ => (D-1)^m * W^m) rs := by
    apply wsum_le
    exact point
  have compare := Nat.le_trans union scaleBound
  rw [wsum_const, Nat.mul_comm _ rs.length, ← Nat.mul_assoc] at compare
  have positive : 0 < W^m := by
    have aux (n : Nat) : 0 < W^n := by
      induction n with
      | zero => exact Nat.zero_lt_succ 0
      | succ n ih =>
        rw [Nat.pow_succ]
        exact Nat.mul_pos ih hW
    exact aux m
  have strict := Nat.mul_lt_mul_of_pos_right (threshold_pow_lt D k rs.length hD hj) positive
  have bad : masked (tupleWeight w) (fun u => anyFailReq rs u) (seqs xs m) <
      wsum (tupleWeight w) (seqs xs m) := by
    rw [wsum_tupleWeight_seqs]
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt compare strict)
  obtain ⟨u,hu,hgood,hpos⟩ := exists_false_of_masked_lt_wsum _ _ _ bad
  obtain ⟨hlen,hmem⟩ := seqs_mem_inv hu
  exact ⟨u,hlen,hmem,exists_true_of_anyFailReq_false rs u hgood,hpos⟩

open SWP.Sweep SWP.ConcreteSweep

end

end SWP.Sampling
