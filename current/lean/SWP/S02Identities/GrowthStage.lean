import Std
import SWP.S02Identities.SweepRep

/-! # Quantitative growth arithmetic

The polynomial bounds are explicit functions of the form coeff * (n+1)^degree.
For n ≤ 2^r the dyadic bounds are powers of 2 with exponent C * r².
-/

namespace SWP.Growth

theorem one_le_pow_two (n : Nat) : 1 ≤ 2 ^ n :=
  Nat.pow_pos (n := n) (Nat.zero_lt_succ 1)

theorem pow_two_mono_exp {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h

theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self

theorem one_le_square {r : Nat} (hr : 1 ≤ r) : 1 ≤ r * r :=
  Nat.mul_le_mul hr hr

theorem le_square {r : Nat} (hr : 1 ≤ r) : r ≤ r * r := by
  have h := Nat.mul_le_mul_left r hr
  rw [Nat.mul_one] at h
  exact h

/-! ## Polynomial bounds with explicit constants -/

/-- `coeff * (n + 1)^degree`, written with `n + 1` so that degrees behave
uniformly at `n = 0`. -/
def PolyBound (degree coeff n : Nat) : Nat :=
  coeff * (n + 1) ^ degree

def IsPoly (f : Nat → Nat) : Prop :=
  ∃ degree coeff, ∀ n, f n ≤ PolyBound degree coeff n

theorem PolyBound_mono {n m degree coeff : Nat} (h : n ≤ m) :
    PolyBound degree coeff n ≤ PolyBound degree coeff m := by
  unfold PolyBound
  exact Nat.mul_le_mul_left coeff
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) degree)

theorem isPoly_const (c : Nat) : IsPoly (fun _ => c) := by
  refine ⟨0, c, fun n => ?_⟩
  unfold PolyBound
  rw [Nat.pow_zero, Nat.mul_one]

theorem isPoly_id : IsPoly (fun n => n) := by
  refine ⟨1, 1, fun n => ?_⟩
  unfold PolyBound
  rw [Nat.pow_one, Nat.one_mul]
  exact Nat.le_add_right n 1

theorem isPoly_mul_const (a : Nat) {f : Nat → Nat} (hf : IsPoly f) :
    IsPoly (fun n => a * f n) := by
  obtain ⟨degree, coeff, h⟩ := hf
  refine ⟨degree, a * coeff, fun n => ?_⟩
  unfold PolyBound
  have h1 := Nat.mul_le_mul_left a (h n)
  exact Nat.le_trans h1 (Nat.le_of_eq
    (Nat.mul_assoc a coeff ((n + 1) ^ degree)).symm)

theorem isPoly_add {f g : Nat → Nat} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n + g n) := by
  obtain ⟨df, cf, hf⟩ := hf
  obtain ⟨dg, cg, hg⟩ := hg
  refine ⟨df + dg, cf + cg, fun n => ?_⟩
  let P := (n + 1) ^ (df + dg)
  have hdf : (n + 1) ^ df ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right df dg)
  have hdg : (n + 1) ^ dg ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left dg df)
  have hf' : f n ≤ cf * P :=
    Nat.le_trans (hf n) (Nat.mul_le_mul_left cf hdf)
  have hg' : g n ≤ cg * P :=
    Nat.le_trans (hg n) (Nat.mul_le_mul_left cg hdg)
  have hs := Nat.add_le_add hf' hg'
  have heq : cf * P + cg * P = (cf + cg) * P :=
    (Nat.add_mul cf cg P).symm
  unfold PolyBound
  exact Nat.le_trans hs (Nat.le_of_eq heq)

theorem isPoly_mul {f g : Nat → Nat} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n * g n) := by
  obtain ⟨df, cf, hf⟩ := hf
  obtain ⟨dg, cg, hg⟩ := hg
  refine ⟨df + dg, cf * cg, fun n => ?_⟩
  have h := Nat.mul_le_mul (hf n) (hg n)
  let P := n + 1
  have heq : (cf * P ^ df) * (cg * P ^ dg) =
      (cf * cg) * (P ^ (df + dg)) := by
    rw [Nat.pow_add P df dg]
    calc
      (cf * P ^ df) * (cg * P ^ dg)
          = cf * (P ^ df * (cg * P ^ dg)) := Nat.mul_assoc _ _ _
      _ = cf * ((P ^ df * cg) * P ^ dg) := by rw [Nat.mul_assoc]
      _ = cf * ((cg * P ^ df) * P ^ dg) := by rw [Nat.mul_comm (P ^ df) cg]
      _ = cf * (cg * (P ^ df * P ^ dg)) := by rw [Nat.mul_assoc]
      _ = (cf * cg) * (P ^ df * P ^ dg) := (Nat.mul_assoc _ _ _).symm
  unfold PolyBound
  exact Nat.le_trans h (Nat.le_of_eq heq)

/-! ## Dyadic quasi-polynomial bounds

At scale `r` we work with the explicit envelope `2^(C * r^2)`.  The class is
stated for all scales `r ≥ 1`; this avoids the degenerate scale `r = 0` where
the envelope would be `1`, while remaining purely arithmetic. -/

def QuasiBound (C r : Nat) : Nat :=
  2 ^ (C * (r * r))

theorem quasiBound_mono_coeff {C D r : Nat} (h : C ≤ D) :
    QuasiBound C r ≤ QuasiBound D r := by
  unfold QuasiBound
  exact pow_two_mono_exp (Nat.mul_le_mul_right (r * r) h)

theorem quasiBound_mul_eq (C D r : Nat) :
    QuasiBound C r * QuasiBound D r = QuasiBound (C + D) r := by
  unfold QuasiBound
  rw [Nat.add_mul]
  exact (Nat.pow_add 2 (C * (r * r)) (D * (r * r))).symm

theorem quasiBound_succ_le {C r : Nat} (hr : 1 ≤ r) :
    QuasiBound C r + 1 ≤ QuasiBound (C + 1) r := by
  unfold QuasiBound
  have hpos := one_le_pow_two (C * (r * r))
  have hsum : 2 ^ (C * (r * r)) + 1 ≤
      2 ^ (C * (r * r)) + 2 ^ (C * (r * r)) :=
    Nat.add_le_add_left hpos (2 ^ (C * (r * r)))
  have hsum2 : 2 ^ (C * (r * r)) + 2 ^ (C * (r * r)) =
      2 ^ (C * (r * r) + 1) := by
    rw [Nat.pow_succ]
    exact (Nat.mul_two (2 ^ (C * (r * r)))).symm
  have hsq := one_le_square hr
  have hexp : C * (r * r) + 1 ≤ (C + 1) * (r * r) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hsq (C * (r * r))
  exact Nat.le_trans hsum
    (Nat.le_trans (Nat.le_of_eq hsum2) (pow_two_mono_exp hexp))

theorem quasiBound_add_le {C D r : Nat} (hr : 1 ≤ r) :
    QuasiBound C r + QuasiBound D r ≤
      QuasiBound (C + D + 1) r := by
  let K := C + D
  have pC : QuasiBound C r ≤ QuasiBound K r :=
    quasiBound_mono_coeff (Nat.le_add_right C D)
  have pD : QuasiBound D r ≤ QuasiBound K r :=
    quasiBound_mono_coeff (Nat.le_add_left D C)
  have hsum := Nat.add_le_add pC pD
  unfold QuasiBound at hsum ⊢
  have hsq := one_le_square hr
  have hK : (K + 1) * (r * r) = K * (r * r) + r * r := by
    rw [Nat.add_mul K 1 (r * r), Nat.one_mul]
  have hexp : K * (r * r) + 1 ≤ (K + 1) * (r * r) := by
    rw [hK]
    exact Nat.add_le_add_left hsq (K * (r * r))
  have hsum2 : 2 ^ (K * (r * r)) + 2 ^ (K * (r * r)) =
      2 ^ (K * (r * r) + 1) := by
    rw [Nat.pow_succ]
    exact (Nat.mul_two (2 ^ (K * (r * r)))).symm
  exact Nat.le_trans hsum
    (Nat.le_trans (Nat.le_of_eq hsum2) (pow_two_mono_exp hexp))

/-! ## Closure under the transfer-theorem length operations

The transfer argument forms the interleaving code of length
`|W| + |u| * (|W| + 1) = |u| + (|u| + 1) * |W|`.  This module proves:

* the arithmetic identity between the two displays;
* monotonicity in the two length arguments;
* closure of the dyadic quasi-polynomial class under the resulting operation
  `(m, w) ↦ w + m * (w + 1)` (using the more basic closure results in
  `SWP.GrowthArithmetic`);
* the corresponding explicit numerical bound at a fixed scale `r`. -/

/-- The code length from `SWP.Interleave.code_length`, written in the paper's
form `w + m * (w + 1)`. -/
def TransferCodeLength (m w : Nat) : Nat :=
  w + m * (w + 1)

/-- At dyadic scale `r`, if `m ≤ QuasiBound Cm r` and
`w ≤ QuasiBound Cw r`, then the code length is bounded by
`QuasiBound (Cm + 2 * Cw + 2) r`.  The constant is the explicit sum
from `quasiBound_add_le`; it is not optimized. -/
theorem transfer_code_quasi {m w r Cm Cw : Nat}
    (hr : 1 ≤ r)
    (hm : m ≤ QuasiBound Cm r)
    (hw : w ≤ QuasiBound Cw r) :
    TransferCodeLength m w ≤ QuasiBound (Cm + 2 * Cw + 2) r := by
  have hw1 : w + 1 ≤ QuasiBound (Cw + 1) r :=
    Nat.le_trans (Nat.add_le_add_right hw 1)
      (quasiBound_succ_le (C := Cw) hr)
  have hmul : m * (w + 1) ≤ QuasiBound (Cm + (Cw + 1)) r := by
    have h := Nat.mul_le_mul hm hw1
    rw [quasiBound_mul_eq] at h
    exact h
  have hsum : TransferCodeLength m w ≤
      QuasiBound Cw r + QuasiBound (Cm + (Cw + 1)) r := by
    unfold TransferCodeLength
    exact Nat.add_le_add hw hmul
  have hadd := quasiBound_add_le (C := Cw) (D := Cm + (Cw + 1)) hr
  have hcoeff : Cw + (Cm + (Cw + 1)) + 1 = Cm + 2 * Cw + 2 := by
    rw [Nat.two_mul]
    calc
      Cw + (Cm + (Cw + 1)) + 1
          = ((Cw + Cm) + (Cw + 1)) + 1 := by
              rw [← Nat.add_assoc Cw Cm (Cw + 1)]
      _ = ((Cm + Cw) + (Cw + 1)) + 1 := by rw [Nat.add_comm Cw Cm]
      _ = (Cm + (Cw + (Cw + 1))) + 1 := by
              rw [Nat.add_assoc Cm Cw (Cw + 1)]
      _ = (Cm + ((Cw + Cw) + 1)) + 1 := by
              rw [← Nat.add_assoc Cw Cw 1]
      _ = ((Cm + (Cw + Cw)) + 1) + 1 := by
              rw [← Nat.add_assoc Cm (Cw + Cw) 1]
  have hmono : QuasiBound (Cw + (Cm + (Cw + 1)) + 1) r ≤
      QuasiBound (Cm + 2 * Cw + 2) r := by
    rw [hcoeff]
  exact Nat.le_trans hsum (Nat.le_trans hadd hmono)

section
open SWP.Sweep

/-! ## Stage alphabet sizes and word-length growth

The first part proves exact list-length counts for the concrete stage update
`SWP.Sweep.NextAlphabet` (one-letter special case). For general moves use
`SWP.ConcreteSweep.full_stage_size` in `SWP.FullGrowth`. The list may contain repeated words, so its length
is the raw cardinality used in the paper's union count and is an upper bound on
the number of distinct alphabet words.

The second part isolates the arithmetic of the word-length estimate
`L' ≤ [1 + (2 q^2 M + 1) ell] L`.  The concrete statement that word lengths
are bounded by factor counts times `ell * L` is a combinatorial estimate; the
theorem here turns those estimates into the displayed growth bound. -/

/-! ## Counting `NextAlphabet` -/

theorem nums_length (lo : Nat) : ∀ n : Nat, (nums lo n).length = n
  | 0 => rfl
  | n + 1 => by
      change (lo :: nums (lo + 1) n).length = n + 1
      rw [List.length_cons]
      rw [nums_length (lo + 1) n]

theorem spread_length_all {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (hf : ∀ x, x ∈ xs → (f x).length = k) :
    (spread xs f).length = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x tail ih =>
      change (f x ++ spread tail f).length = (x :: tail).length * k
      rw [List.length_append, hf x (List.Mem.head _)]
      have htail := ih (fun y hy => hf y (List.Mem.tail x hy))
      rw [htail, List.length_cons, Nat.succ_mul, Nat.add_comm k (tail.length * k)]

theorem baseWords_length {Γ : Type} (letters R : List Γ) :
    (baseWords letters R).length = letters.length + 1 := by
  unfold baseWords
  rw [List.length_cons, List.length_map]

/-! ## Word-length growth -/

/-- One stage growth bracket from the paper:
`1 + (2 q^2 M + 1) * ell`. -/
def WordGrowthFactor (M ell q : Nat) : Nat :=
  1 + (2 * (q * q) * M + 1) * ell

/-- The word-length growth upper bound `L' ≤ WordGrowthFactor * L`. -/
def WordGrowthBound (L M ell q : Nat) : Nat :=
  WordGrowthFactor M ell q * L

/-- The number of alphabet-symbol factors in an insert word
`U_i v_j V_i F^b`, with `U_i V_i = F = v_1 ... v_M`, is `M + 1 + b M`. -/
theorem insert_factor_bound {M q b : Nat} (hb : b < 2 * (q * q)) :
    M + 1 + b * M ≤ 2 * (q * q) * M + 1 := by
  have hb1 : b + 1 ≤ 2 * (q * q) := Nat.succ_le_of_lt hb
  have hM := Nat.mul_le_mul_right M hb1
  -- `(b + 1) * M = b * M + M`
  have hM' : b * M + M ≤ 2 * (q * q) * M := by
    rw [Nat.succ_mul] at hM
    exact hM
  have hsum : M + 1 + b * M = 1 + (b * M + M) := by
    rw [Nat.add_comm M 1, Nat.add_assoc 1 M (b * M),
      Nat.add_comm M (b * M)]
  rw [hsum]
  have hfin := Nat.add_le_add_left hM' 1
  rw [Nat.add_comm 1 (2 * (q * q) * M)] at hfin
  exact hfin

private theorem mul_four_left (a b c d : Nat) :
    a * (b * c * d) = ((a * b) * c) * d := by
  calc
    a * (b * c * d) = a * ((b * c) * d) := rfl
    _ = (a * (b * c)) * d := (Nat.mul_assoc a (b * c) d).symm
    _ = ((a * b) * c) * d := by rw [← Nat.mul_assoc a b c]

theorem base_absorb {L M ell q : Nat}
    (hL : 1 ≤ L) (hell : 1 ≤ ell) :
    1 + (L + (q * q) * (M * ell * L)) ≤
      (1 + (2 * (q * q) * M + 1) * ell) * L := by
  let Q := q * q
  let Z := ((Q * M) * ell) * L
  have hX : Q * (M * ell * L) = Z := mul_four_left Q M ell L
  have hellL : 1 ≤ ell * L := Nat.mul_le_mul hell hL
  have hZle : Z ≤ 2 * Z := by
    have h := Nat.le_add_right Z Z
    rw [Nat.two_mul]
    exact h
  have h1Z : 1 + Z ≤ 2 * Z + ell * L := by
    rw [Nat.add_comm 1 Z]
    exact Nat.add_le_add hZle hellL
  have hY : (2 * Q * M + 1) * ell * L = 2 * Z + ell * L := by
    have hfirst : (2 * Q * M + 1) * ell =
        (2 * Q * M) * ell + ell := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsecond : ((2 * Q * M) * ell + ell) * L =
        ((2 * Q * M) * ell) * L + ell * L := by
      rw [Nat.add_mul]
    change ((2 * Q * M + 1) * ell) * L = 2 * Z + ell * L
    rw [hfirst, hsecond]
    have htwo : ((2 * Q * M) * ell) * L = 2 * Z := by
      change ((2 * Q * M) * ell) * L = 2 * (((Q * M) * ell) * L)
      rw [Nat.mul_assoc 2 Q M, Nat.mul_assoc 2 (Q * M) ell,
        Nat.mul_assoc 2 ((Q * M) * ell) L]
    rw [htwo]
  have htarget : (1 + (2 * Q * M + 1) * ell) * L =
      L + (2 * Z + ell * L) := by
    rw [Nat.add_mul, Nat.one_mul, hY]
  rw [htarget]
  rw [hX]
  have hreassoc : 1 + (L + Z) = L + (1 + Z) := by
    rw [← Nat.add_assoc 1 L Z, Nat.add_comm 1 L]
    exact Nat.add_assoc L 1 Z
  rw [hreassoc]
  exact Nat.add_le_add_left h1Z L

def max2 : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b =>
      match b with
      | 0 => a + 1
      | b + 1 => max2 a b + 1

private theorem max2_le {a b c : Nat}
    (ha : a ≤ c) (hb : b ≤ c) : max2 a b ≤ c := by
  induction a generalizing b c with
  | zero =>
      change b ≤ c
      exact hb
  | succ a ih =>
      cases b with
      | zero => exact ha
      | succ b =>
          cases c with
          | zero => exact (Nat.not_succ_le_zero a ha).elim
          | succ c =>
              exact Nat.succ_le_succ
                (ih (Nat.le_of_succ_le_succ ha)
                  (Nat.le_of_succ_le_succ hb))

theorem word_length_growth_bound
    (L M ell q b baseLen insertLen : Nat)
    (hL : 1 ≤ L) (hell : 1 ≤ ell)
    (hb : b < 2 * (q * q))
    (hbase : baseLen ≤ 1 + (L + (q * q) * (M * ell * L)))
    (hinsert : insertLen ≤ (M + 1 + b * M) * ell * L) :
    max2 baseLen insertLen ≤ WordGrowthBound L M ell q := by
  unfold WordGrowthBound WordGrowthFactor
  apply max2_le
  · exact Nat.le_trans hbase (base_absorb hL hell)
  · have hfac := insert_factor_bound (M := M) (q := q) (b := b) hb
    have hmul := Nat.mul_le_mul_right (ell * L) hfac
    have hinsert' : insertLen ≤ (2 * (q * q) * M + 1) * (ell * L) := by
      have heqL : (M + 1 + b * M) * ell * L =
          (M + 1 + b * M) * (ell * L) := Nat.mul_assoc _ _ _
      rw [heqL] at hinsert
      exact Nat.le_trans hinsert hmul
    have htarget : (2 * (q * q) * M + 1) * (ell * L) ≤
        (1 + (2 * (q * q) * M + 1) * ell) * L := by
      have hrew : (1 + (2 * (q * q) * M + 1) * ell) * L =
          L + (2 * (q * q) * M + 1) * (ell * L) := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc (2 * (q * q) * M + 1) ell L]
      rw [hrew]
      exact Nat.le_add_left _ _
    exact Nat.le_trans hinsert' htarget

end

end SWP.Growth
