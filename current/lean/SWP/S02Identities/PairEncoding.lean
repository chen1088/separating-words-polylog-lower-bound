import SWP.S02Identities.GrowthIterate
import SWP.S02Identities.ProbabilityCore
import SWP.Foundations.WeightedCover

/-! # Constructive ordered-pair encoding and stopping depth -/

namespace SWP

open SWP.Width

private theorem row_succ_split (a q b : Nat) :
    (a + 1) * q + b = q + (a * q + b) := by
  calc
    (a + 1) * q + b = (a * q + q) + b := by rw [Nat.succ_mul]
    _ = a * q + (q + b) := Nat.add_assoc _ _ _
    _ = a * q + (b + q) := by rw [Nat.add_comm q b]
    _ = (a * q + b) + q := (Nat.add_assoc _ _ _).symm
    _ = q + (a * q + b) := Nat.add_comm _ _

private theorem row_major_inj : ∀ (a a' q b b' : Nat),
    b < q → b' < q → a * q + b = a' * q + b' → a = a' ∧ b = b'
  | 0, 0, q, b, b', _, _, h => by
      rw [Nat.zero_mul, Nat.zero_add] at h
      exact ⟨rfl, h.trans (Nat.zero_add b')⟩
  | 0, a' + 1, q, b, b', hb, hb', h => by
      rw [Nat.zero_mul, Nat.zero_add, row_succ_split] at h
      have hle : q ≤ b := by
        rw [h]
        exact Nat.le_add_right q _
      exact False.elim ((Nat.not_lt_of_ge hle) hb)
  | a + 1, 0, q, b, b', hb, hb', h => by
      rw [Nat.zero_mul, Nat.zero_add, row_succ_split] at h
      have hle : q ≤ b' := by
        rw [← h]
        exact Nat.le_add_right q _
      exact False.elim ((Nat.not_lt_of_ge hle) hb')
  | a + 1, a' + 1, q, b, b', hb, hb', h => by
      rw [row_succ_split, row_succ_split] at h
      have hrest : a * q + b = a' * q + b' :=
        Nat.add_left_cancel h
      have ih := row_major_inj a a' q b b' hb hb' hrest
      exact ⟨congrArg (fun n => n + 1) ih.1, ih.2⟩

/-- The row-major encoding of two vertices into a `q*q`-vertex label. -/
def pairEncode {q : Nat} (p : Fin q × Fin q) : Fin (q * q) :=
  ⟨p.1.val * q + p.2.val, by
    have hi := p.1.isLt
    have hj := p.2.isLt
    have hrow : p.1.val + 1 ≤ q := Nat.succ_le_of_lt hi
    have hmul : (p.1.val + 1) * q ≤ q * q := Nat.mul_le_mul_right q hrow
    have hlt : p.1.val * q + p.2.val < (p.1.val + 1) * q := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hj (p.1.val * q)
    exact Nat.lt_of_lt_of_le hlt hmul⟩

/-- Decoding from equality of codes is constructive: no division, list search,
or function extensionality is used. -/
theorem pairEncode_injective {q : Nat} : ∀ p p' : Fin q × Fin q,
    pairEncode p = pairEncode p' → p = p'
  | ⟨x, y⟩, ⟨x', y'⟩, h => by
      have hv : x.val * q + y.val = x'.val * q + y'.val :=
        Fin.val_eq_of_eq h
      have hd := row_major_inj x.val x'.val q y.val y'.val y.isLt y'.isLt hv
      have hx : x = x' := Fin.ext hd.1
      have hy : y = y' := Fin.ext hd.2
      rw [hx, hy]

/-- `Width.twos` as an exact power-of-two multiplier. -/
theorem twos_eq_power : ∀ (r m : Nat), Width.twos r m = m * 2 ^ r
  | 0, m => by
      unfold Width.twos
      rw [Nat.pow_zero, Nat.mul_one]
  | r + 1, m => by
      unfold Width.twos
      rw [twos_eq_power r (m + m), Nat.pow_succ]
      calc
        (m + m) * 2 ^ r = m * 2 ^ r + m * 2 ^ r :=
          Nat.add_mul m m (2 ^ r)
        _ = 2 * (m * 2 ^ r) := (Nat.two_mul _).symm
        _ = m * (2 * 2 ^ r) := Nat.mul_left_comm 2 m (2 ^ r)
        _ = m * (2 ^ r * 2) := by rw [Nat.mul_comm 2 (2 ^ r)]

/-- Explicit stopping-depth budget for a vertex set of cardinality q*q. -/
theorem pair_count_lt_twos {q r : Nat} (hq : q ≤ 2 ^ r) :
    q * q < Width.twos (2 * r) 2 := by
  have hmul : q * q ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hq hq
  have hpos : 0 < 2 ^ r * 2 ^ r :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))
  calc
    q * q ≤ 2 ^ r * 2 ^ r := hmul
    _ < 2 ^ r * 2 ^ r + 2 ^ r * 2 ^ r := Nat.lt_add_of_pos_right hpos
    _ = 2 * (2 ^ r * 2 ^ r) := (Nat.two_mul _).symm
    _ = 2 * 2 ^ (2 * r) := by rw [← Nat.pow_add 2 r r, Nat.two_mul r]
    _ = Width.twos (2 * r) 2 := by rw [twos_eq_power, Nat.mul_comm 2 (2 ^ (2 * r))]

/-- Uniform growth coefficient selected before the q/r inputs.  The two input
polynomial bounds are explicit premises (with fixed dM,cM,dE,cE), while d,c
are obtained once from `exists_wordGrowthFactor_polyBound`; after that choice
q, gamma, M, ell and r vary uniformly. -/
theorem growthCoefficient_uniform_qr (dM cM dE cE : Nat) :
    ∃ d c, ∀ q gamma M ell r : Nat,
      1 ≤ r →
      q ≤ 2 ^ r →
      gamma ≤ 2 ^ r →
      M ≤ SWP.Growth.PolyBound dM cM (q + gamma + 1) →
      ell ≤ SWP.Growth.PolyBound dE cE (q + gamma + 1) →
      SWP.Growth.WordGrowthFactor M ell q ≤ 2 ^ ((c + 3 * d) * r) := by
  obtain ⟨d, c, hpoly⟩ := SWP.Growth.exists_wordGrowthFactor_polyBound dM cM dE cE
  refine ⟨d, c, ?_⟩
  intro q gamma M ell r hr hq hg hM hell
  have hTwo : 2 ≤ 2 ^ r := by
    have hh := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hr
    rw [Nat.pow_succ 2 0, Nat.pow_zero, Nat.one_mul] at hh
    exact hh
  have hTwoNext : 2 ≤ 2 ^ (r + 1) :=
    Nat.le_trans hTwo (Nat.pow_le_pow_right (show 1 ≤ 2 by decide)
      (Nat.le_add_right r 1))
  have hscale : q + gamma + 1 + 1 ≤ 2 ^ (r + 2) := by
    have hsum : q + gamma + 1 + 1 ≤ 2 ^ r + 2 ^ r + 2 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hq hg) 1) 1
    have hdouble : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by
      calc
        2 ^ r + 2 ^ r = 2 * 2 ^ r := (Nat.two_mul _).symm
        _ = 2 ^ r * 2 := Nat.mul_comm 2 _
        _ = 2 ^ (r + 1) := (Nat.pow_succ 2 r).symm
    have hstep : 2 ^ r + 2 ^ r + 2 ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := by
      calc
        2 ^ r + 2 ^ r + 2 = 2 ^ (r + 1) + 2 := by rw [← hdouble]
        _ ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := Nat.add_le_add_left hTwoNext _
    calc
      q + gamma + 1 + 1 ≤ 2 ^ r + 2 ^ r + 2 := hsum
      _ ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := hstep
      _ = 2 * 2 ^ (r + 1) := (Nat.two_mul _).symm
      _ = 2 ^ (r + 1) * 2 := Nat.mul_comm 2 _
      _ = 2 ^ (r + 2) := (Nat.pow_succ 2 (r + 1)).symm
  have hP := hpoly (q + gamma + 1) q M ell
    (Nat.le_trans (Nat.le_add_right q gamma) (Nat.le_add_right (q + gamma) 1))
    hM hell
  exact Nat.le_trans hP (SWP.Growth.polyBound_le_two_pow_linear hr hscale)

end SWP
