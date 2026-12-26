import SWP.S03GroupWords.Walk.Potential

/-! # A finite dyadic potential for short positive walks

A quadratic continued by its tangent above a threshold has nonnegative
tangent error everywhere and exact squared error below the threshold.
For total mass `2^B * M`, combine the thresholds `M, 2*M, …, 2^B*M`,
doubling the weight of all previous levels each time. Count the top
level twice because its cost on this interval is the square of the entry.
The two levels around an entry control the squared difference on the
local mass scale.
-/

namespace SWP.Dyadic
open SWP.Probability SWP.PositiveWalk

private def clip (t x : Nat) := if x ≤ t then x else t

private theorem clip_le (t x : Nat) : clip t x ≤ t := by
  unfold clip
  split
  · assumption
  · exact Nat.le_refl _

private def quad (t x : Nat) :=
  if x ≤ t then x*x else t*t + 2*t*(x-t)

private theorem tangent (t x : Nat) :
    quad t x + clip t x * clip t x = 2 * clip t x * x := by
  unfold quad clip
  split
  · rw [Nat.mul_assoc, Nat.two_mul]
  · rename_i hn
    have h := Nat.le_of_not_ge hn
    rw [Nat.add_right_comm, ← Nat.two_mul, ← Nat.mul_assoc,
      ← Nat.mul_add, Nat.add_sub_of_le h]

private theorem support (t x c : Nat) (hc : c ≤ t) :
    squareDifference (clip t x) c + 2*c*x ≤ quad t x + c*c := by
  unfold quad clip
  split
  · rw [Nat.mul_assoc, Nat.mul_comm c x, squareDifference_add_product]
  · rename_i hn
    have ht : t ≤ x := Nat.le_of_not_ge hn
    have h : 2*c*x = 2*c*t + 2*c*(x-t) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ht]
    rw [h, ← Nat.add_assoc, Nat.mul_assoc 2 c t, Nat.mul_comm c t,
      squareDifference_add_product, Nat.add_right_comm (t*t) (2*t*(x-t))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (x-t) (Nat.mul_le_mul_left 2 hc)) _

private def error (t x y : Nat) :=
  quad t x + clip t y * clip t y - 2 * clip t y * x

private theorem clipped_lower (t x y : Nat) :
    squareDifference (clip t x) (clip t y) ≤ error t x y :=
  Nat.le_sub_of_add_le (support t x _ (clip_le t y))

private theorem error_eq (t x y : Nat) :
    error t x y + quad t y + 2 * clip t y * x =
      quad t x + 2 * clip t y * y := by
  unfold error
  rw [Nat.add_right_comm, Nat.sub_add_cancel
    (Nat.le_trans (Nat.le_add_left _ _) (support t x _ (clip_le t y))),
    Nat.add_assoc, Nat.add_comm _ (quad t y), tangent]

private theorem error_exact {t x y : Nat} (hx : x ≤ t) (hy : y ≤ t) :
    error t x y = squareDifference x y := by
  unfold error quad clip
  rw [ite_eq_left hx, ite_eq_left hy, Nat.mul_assoc, Nat.mul_comm y x]
  exact Nat.sub_eq_of_eq_add (squareDifference_add_product x y).symm

private def blend (x y : Nat) := x + 2*y

private theorem blend_add (a b c d : Nat) :
    blend a b + blend c d = blend (a+c) (b+d) := by
  unfold blend
  rw [Nat.mul_add, Nat.add_assoc a (2*b), Nat.add_left_comm (2*b) c, ← Nat.add_assoc]

private theorem blend_mul (a b x : Nat) :
    blend a b * x = blend (a*x) (b*x) := by
  unfold blend
  rw [Nat.add_mul, Nat.mul_assoc]

private def baseEnergy : Nat → Nat → Nat → Nat
  | 0, M, x => quad M x
  | B+1, M, x => blend (quad (2^(B+1)*M) x) (baseEnergy B M x)

private def baseSlope : Nat → Nat → Nat → Nat
  | 0, M, y => 2 * clip M y
  | B+1, M, y => blend (2 * clip (2^(B+1)*M) y) (baseSlope B M y)

private def baseGap : Nat → Nat → Nat → Nat → Nat
  | 0, M, x, y => error M x y
  | B+1, M, x, y => blend (error (2^(B+1)*M) x y) (baseGap B M x y)

private theorem baseGap_eq (B M x y : Nat) :
    baseGap B M x y + baseEnergy B M y + baseSlope B M y * x =
      baseEnergy B M x + baseSlope B M y * y := by
  induction B with
  | zero => exact error_eq M x y
  | succ B ih =>
    rw [baseGap, baseEnergy, baseEnergy, baseSlope, blend_mul, blend_mul,
      blend_add, blend_add, blend_add, error_eq, ih]

/-- Dyadic sum of tangent-clipped quadratics with a second top term. -/
def energy (B M x : Nat) := quad (2^B*M) x + baseEnergy B M x

/-- Slope of the supporting line to `energy` at an entry. -/
def slope (B M y : Nat) := 2 * clip (2^B*M) y + baseSlope B M y

/-- Nonnegative excess over the supporting line at `y`, evaluated at `x`. -/
def gap (B M x y : Nat) := error (2^B*M) x y + baseGap B M x y

private theorem add4 (a b c d : Nat) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc a b, Nat.add_left_comm b c, ← Nat.add_assoc]

/-- The linear terms cancel when averaging at the mean. -/
theorem gap_eq (B M x y : Nat) :
    gap B M x y + energy B M y + slope B M y * x =
      energy B M x + slope B M y * y := by
  unfold gap slope energy
  rw [Nat.add_mul, Nat.add_mul, add4 (error _ _ _), add4 (_ + quad _ _),
    add4 (quad _ _) (baseEnergy _ _ _), error_eq, baseGap_eq]

private theorem quad_bound (t x : Nat) : quad t x ≤ 2*t*x := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 (clip_le t x)))
  rw [← tangent]
  exact Nat.le_add_right _ _

private theorem next_threshold (B M : Nat) :
    2^(B+1)*M = 2*(2^B*M) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^B) 2, Nat.mul_assoc]

private theorem level_bound {B M x q : Nat} (hq : q ≤ 2*(2^(B+1)*M)*x)
    (hl : baseEnergy B M x ≤ 2*(B+1)*(2^B*M)*x) :
    q + 2*baseEnergy B M x ≤ 2*(B+1+1)*(2^(B+1)*M)*x := by
  refine Nat.le_trans (Nat.add_le_add hq (Nat.mul_le_mul_left 2 hl))
    (Nat.le_of_eq ?_)
  rw [Nat.mul_succ 2 (B+1), Nat.add_mul, Nat.add_mul, Nat.add_comm,
    next_threshold, ← Nat.mul_assoc 2 _ x, Nat.mul_left_comm 2 (2*(B+1))]

private theorem base_bound (B M x : Nat) :
    baseEnergy B M x ≤ 2*(B+1)*(2^B*M)*x := by
  induction B with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact quad_bound M x
  | succ B ih => exact level_bound (quad_bound _ _) ih

/-- Each level costs at most twice the mass times the entry, including
the doubled top level where the quadratic is exact. -/
theorem energy_bound (B M x : Nat) (hx : x ≤ 2^B*M) :
    energy B M x ≤ 2 * (B+1) * (2^B * M) * x := by
  have h : quad (2^B*M) x + quad (2^B*M) x ≤ 2*(2^B*M)*x := by
    unfold quad
    rw [ite_eq_left hx, ← Nat.two_mul, Nat.mul_assoc 2 (2^B*M) x]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right x hx)
  cases B with
  | zero =>
    rw [energy, baseEnergy, Nat.pow_zero, Nat.one_mul]
    rw [Nat.pow_zero, Nat.one_mul] at h
    exact h
  | succ B =>
    rw [energy, baseEnergy, blend, ← Nat.add_assoc]
    exact level_bound h (base_bound _ _ _)

private theorem base_clipped (B M x y : Nat) :
    squareDifference (clip (2^B*M) x) (clip (2^B*M) y) ≤ baseGap B M x y := by
  cases B with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact clipped_lower M x y
  | succ B =>
    rw [baseGap, blend]
    exact Nat.le_trans (clipped_lower _ _ _) (Nat.le_add_right _ _)

/-- If x ≤ k ≤ y, write d = y-x and s = k-x. The contribution of
the adjacent threshold supplies the s² term in 2*s*d ≤ d²+s². -/
private theorem adjacent_le (k x y : Nat) (hxy : x ≤ y) (hy : k ≤ y) :
    2*k * (ndist x y * ndist x y) ≤ (x+y) *
      (ndist x y * ndist x y + ndist (clip k x) (clip k y) * ndist (clip k x) (clip k y)) := by
  cases Nat.le_total k x with
  | inl hx =>
    rw [Nat.two_mul]
    exact Nat.mul_le_mul (Nat.add_le_add hx hy) (Nat.le_add_right _ _)
  | inr hx =>
    have cy : clip k y = k := by
      unfold clip
      split
      · exact Nat.le_antisymm (by assumption) hy
      · rfl
    have cx : clip k x = x := ite_eq_left hx
    rw [cy, cx, ndist_of_le hxy, ndist_of_le hx]
    let d := y-x
    let s := k-x
    have ek : 2*k = 2*x + 2*s := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hx]
    have es : x+y = 2*x+d := by
      rw [Nat.two_mul, Nat.add_assoc, Nat.add_sub_of_le hxy]
    rw [ek, es, Nat.add_mul, Nat.add_mul]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    change 2*s*(d*d) ≤ d*(d*d+s*s)
    rw [← Nat.mul_assoc _ d d, Nat.mul_comm _ d, Nat.mul_assoc 2, Nat.mul_comm s d]
    exact Nat.mul_le_mul_left _ (two_mul_mul_le d s)

/-- Using both a threshold and its half improves the comparison for
entries straddling the lower threshold. -/
private theorem adjacent (k x y : Nat)
    (hlarge : k ≤ x ∨ k ≤ y) :
    2 * ((2*k) * (ndist x y * ndist x y)) ≤
      (x+y) * (2 * (ndist x y * ndist x y) +
        2 * (ndist (clip k x) (clip k y) * ndist (clip k x) (clip k y))) := by
  rw [← Nat.mul_add, Nat.mul_left_comm (x+y)]
  apply Nat.mul_le_mul_left
  cases Nat.le_total x y with
  | inl h => exact adjacent_le k x y h (hlarge.elim (fun hx => Nat.le_trans hx h) id)
  | inr h =>
    rw [Nat.add_comm x y, ndist_comm x y, ndist_comm (clip k x) (clip k y)]
    exact adjacent_le k y x h (hlarge.elim id (fun hy => Nat.le_trans hy h))

/-- Compare the squared difference with the tangent error using two
adjacent thresholds. Below the smaller threshold the entire gap doubles
at the next level. -/
theorem gap_lower (B M x y : Nat) (hx : x ≤ 2^B * M) (hy : y ≤ 2^B * M) :
    2 * ((2^B * M) * (ndist x y * ndist x y)) ≤ (x + y + 2*M) * gap B M x y := by
  induction B with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at hx hy
    rw [gap, baseGap, Nat.pow_zero, Nat.one_mul, error_exact hx hy, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  | succ B ih =>
    have step : gap (B+1) M x y =
        2 * squareDifference x y + 2 * baseGap B M x y := by
      rw [gap, baseGap, blend, error_exact hx hy, ← Nat.add_assoc, ← Nat.two_mul]
    rw [step, next_threshold]
    by_cases h : x ≤ 2^B*M ∧ y ≤ 2^B*M
    · have prev := ih h.1 h.2
      rw [gap, error_exact h.1 h.2] at prev
      rw [Nat.mul_assoc 2 (2^B*M), ← Nat.mul_add, Nat.mul_left_comm (x+y+2*M) 2]
      exact Nat.mul_le_mul_left 2 prev
    · have large : 2^B*M ≤ x ∨ 2^B*M ≤ y := by
        cases Nat.le_total (2^B*M) x with
        | inl hx' => exact Or.inl hx'
        | inr hx' => exact Or.inr (Nat.le_of_not_ge fun hy' => h ⟨hx', hy'⟩)
      refine Nat.le_trans (adjacent _ _ _ large) ?_
      exact Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (base_clipped B M x y)) _)

/-! ## Variation from the dyadic potential

A division-free Cauchy inequality sums the scalar supporting-line gaps.
For two laws of mass D = 2^B M, the weights p + q + 2M have total
at most 4D. In particular, the comparison costs no factor of the group order.
-/

theorem tv_gap {n B M : Nat} (p q : Fin n → Nat) (hn : n ≤ 2^B) (hM : 0 < M)
    (hp : sumFin n p = 2^B * M) (hq : sumFin n q = 2^B * M) :
    tvNum p q * tvNum p q ≤ 2 * sumFin n (fun g => gap B M (p g) (q g)) := by
  let D := 2^B * M
  let w := fun i => p i + q i + 2*M
  have hw : sumFin n w ≤ (2*D) * 2 := by
    unfold w
    rw [sumFin_add, sumFin_add, hp, hq, sumFin_const, Nat.mul_left_comm n 2]
    calc
      D + D + 2*(n*M) ≤ D + D + 2*D :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)) _
      _ = (2*D) * 2 := by rw [← Nat.two_mul, ← Nat.two_mul, Nat.mul_comm 2 (2*D)]
  have hs := sum_square_of_pointwise (D := 2*D) (fun i => ndist (p i) (q i)) w
    (fun i => gap B M (p i) (q i)) (fun i => by
      rw [Nat.mul_assoc]
      exact gap_lower B M (p i) (q i)
        (Nat.le_trans (le_sumFin p i) (Nat.le_of_eq hp))
        (Nat.le_trans (le_sumFin q i) (Nat.le_of_eq hq)))
  have hD : 0 < D := Nat.mul_pos (Nat.pow_pos (by decide)) hM
  apply Nat.le_of_mul_le_mul_left (c := 2*D) _ (Nat.mul_pos (by decide) hD)
  rw [← Nat.mul_assoc (2*D) 2]
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ hw)

/-! ## One step of the lazy positive walk

Put both consecutive laws on the same integer mass. The drop in total
dyadic energy controls the square of every generator's translation error,
including repeated slots, with no factor of the group order.
-/

/-- Sum of the dyadic potential over all group elements. -/
def total {n : Nat} (B M : Nat) (p : Fin n → Nat) :=
  sumFin n (fun g => energy B M (p g))

/-- The energy of a law is at most twice the number of scales times
the square of its mass. -/
theorem total_bound {n : Nat} (B M : Nat) (p : Fin n → Nat)
    (hp : sumFin n p = 2^B * M) :
    total B M p ≤ 2 * (B+1) * (2^B * M) * (2^B * M) := by
  have h := sumFin_mono (fun g => energy_bound B M (p g)
    (Nat.le_trans (le_sumFin p g) (Nat.le_of_eq hp)))
  rw [sumFin_mul_const, hp] at h
  exact h

/-- At each group element, the linear terms in the supporting lines cancel
because the law after the step is the mean over the augmented list. -/
private theorem mean_gap {k : Nat} (B M : Nat) (x : Fin k → Nat) (y : Nat)
    (h : sumFin k x = k * y) :
    sumFin k (fun s => gap B M (x s) y) + k * energy B M y =
      sumFin k (fun s => energy B M (x s)) := by
  have hs := sumFin_congr (fun s => gap_eq B M (x s) y)
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_const, sumFin_mul_const, h,
    Nat.mul_left_comm, sumFin_const] at hs
  exact Nat.add_right_cancel hs

/-- Summing the gaps over all lazy slots measures the exact energy decrease
times the number of slots. Multiplicities are preserved. -/
theorem step_identity {n a : Nat} (B M : Nat) (G : FinGroup n)
    (S : Fin a → Fin n) (p q : Fin n → Nat)
    (hstep : ∀ g, stepNum G S p g = (a+1) * q g) :
    sumFin (a+1) (fun s => sumFin n (fun g =>
      gap B M (translate G (lazyGenerator G S s) p g) (q g))) +
      (a+1) * total B M q = (a+1) * total B M p := by
  have hs := sumFin_congr (fun g => mean_gap B M
    (fun s => translate G (lazyGenerator G S s) p g) (q g)
    ((sumFin_lazyTranslate G S p g).trans (hstep g)))
  rw [sumFin_add, sumFin_mul_const, SWP.Probability.sumFin_swap,
    SWP.Probability.sumFin_swap (fun g s => energy B M
      (translate G (lazyGenerator G S s) p g))] at hs
  have he (s : Fin (a+1)) : sumFin n (fun g =>
      energy B M (translate G (lazyGenerator G S s) p g)) = total B M p :=
    sumFin_bijection (mulLeftBij G (G.inv (lazyGenerator G S s))) (fun g => energy B M (p g))
  exact hs.trans ((sumFin_congr he).trans (sumFin_const _ _))

private theorem add_sq_le (x y : Nat) : (x+y)*(x+y) ≤ 2*(x*x+y*y) := by
  have h := Nat.add_le_add_left (two_mul_mul_le x y) (x*x+y*y)
  rw [Nat.two_mul, ← Nat.two_mul (x*x + y*y), Nat.add_add_add_comm] at h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x, Nat.add_comm (x*y) (y*y)]
  exact h

/-- The generating slot and the final identity slot are distinct, even
when their group values coincide. Their two gaps fit in one full sum. -/
theorem step_bound {n a B M : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (p q : Fin n → Nat) (hn : n ≤ 2^B) (hM : 0 < M)
    (hp : sumFin n p = 2^B * M) (hq : sumFin n q = 2^B * M)
    (hstep : ∀ g, stepNum G S p g = (a+1) * q g) :
    tvNum (translate G (S i) p) p * tvNum (translate G (S i) p) p +
      4 * ((a+1) * total B M q) ≤ 4 * ((a+1) * total B M p) := by
  let d := fun s => sumFin n (fun g => gap B M (translate G (lazyGenerator G S s) p g) (q g))
  have hi : tvNum (translate G (S i) p) q * tvNum (translate G (S i) p) q ≤
      2 * d i.castSucc := by
    unfold d
    rw [lazyGenerator_castSucc]
    exact tv_gap _ q hn hM ((sumFin_bijection (mulLeftBij G (G.inv (S i))) p).trans hp) hq
  have hid : tvNum q p * tvNum q p ≤ 2 * d (Fin.last a) := by
    have he : d (Fin.last a) = sumFin n (fun g => gap B M (p g) (q g)) :=
      sumFin_congr (fun g => by rw [lazyGenerator_last, translate_one_apply])
    rw [he, tvNum_comm]
    exact tv_gap p q hn hM hp hq
  have hd : d i.castSucc + d (Fin.last a) ≤ sumFin (a+1) d := by
    rw [sumFin_succ]
    exact Nat.add_le_add_right (le_sumFin (fun j : Fin a => d j.castSucc) i) _
  have htv := Nat.le_trans (Nat.mul_self_le_mul_self (tvNum_triangle (translate G (S i) p) q p))
    (Nat.le_trans (add_sq_le _ _) (Nat.mul_le_mul_left 2 (Nat.add_le_add hi hid)))
  rw [← Nat.mul_add, ← Nat.mul_assoc] at htv
  have hfull := Nat.le_trans htv (Nat.mul_le_mul_left 4 hd)
  refine Nat.le_trans (Nat.add_le_add_right hfull _) (Nat.le_of_eq ?_)
  rw [← Nat.mul_add]
  exact congrArg (fun z => 4 * z) (step_identity B M G S p q hstep)

end SWP.Dyadic
