import SWP.S03GroupWords.Walk.DyadicTV
import SWP.S03GroupWords.Walk.EscapeFull
import SWP.S03GroupWords.Walk.WalkHorizon
import SWP.S02Identities.StopLaw

/-! # Short positive walks by a finite dyadic potential

For Lemma 3.1 (`lem:walk`), use the paper's uniform random time and lazy
steps. The proof replaces real entropy with a sum of clipped quadratics.
All laws including the last successor live at mass `2^B * (a+1)^N` while
telescoping. The extra factor `2^B * (a+1)` cancels before averaging.
-/

namespace SWP
open SWP.Probability SWP.PositiveWalk

section

namespace Dyadic

variable {a n B N : Nat}

private def factor (a B N t : Nat) := 2^B * (a+1)^(N-t)

private def scaled (G : FinGroup n) (S : Fin a → Fin n) (B N t : Nat) (g : Fin n) :=
  factor a B N t * walkNum G S t g

private theorem scaled_mass (G : FinGroup n) (S : Fin a → Fin n) (B : Nat)
    {t : Nat} (ht : t ≤ N) :
    sumFin n (scaled G S B N t) = 2^B * (a+1)^N := by
  unfold scaled factor
  rw [sumFin_mul_const, sumFin_walkNum, Nat.mul_assoc,
    ← Nat.pow_add, Nat.sub_add_cancel ht]

private theorem factor_step (a B : Nat) {t : Nat} (ht : t < N) :
    factor a B N t = (a+1) * factor a B N (t+1) := by
  have e : N-t = N-(t+1)+1 := by
    apply Nat.sub_eq_of_eq_add
    rw [Nat.add_assoc, Nat.add_comm 1 t, Nat.sub_add_cancel ht]
  unfold factor
  rw [e, Nat.pow_succ, Nat.mul_comm _ (a+1), Nat.mul_left_comm]

private theorem scaled_step (G : FinGroup n) (S : Fin a → Fin n) (B : Nat)
    {t : Nat} (ht : t < N) (g : Fin n) :
    stepNum G S (scaled G S B N t) g = (a+1) * scaled G S B N (t+1) g := by
  change factor a B N t * walkNum G S t g +
      sumFin a (fun i => factor a B N t * translate G (S i) (walkNum G S t) g) =
    (a+1) * (factor a B N (t+1) * stepNum G S (walkNum G S t) g)
  rw [sumFin_mul_const, ← Nat.mul_add, factor_step a B ht, Nat.mul_assoc]
  rfl

/-- Finite descent only needs the potential through the last successor. -/
private theorem descent (X E : Nat → Nat) (N : Nat)
    (h : ∀ t, t < N → X t + E (t+1) ≤ E t) :
    sumFin N (fun t => X t.val) + E N ≤ E 0 := by
  induction N with
  | zero =>
    rw [sumFin_zero, Nat.zero_add]
  | succ N ih =>
    rw [sumFin_succ, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (h N (Nat.lt_succ_self N)) _)
      (ih (fun t ht => h t (Nat.lt_succ_of_lt ht)))

private theorem scaled_variation (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (N : Nat) (hn : n ≤ 2^B) :
    let x := fun t => factor a B N t * tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t)
    let D := 2^B * (a+1)^N
    sumFin N (fun t => x t.val * x t.val) ≤ 8 * (a+1) * (B+1) * (D * D) := by
  intro x D
  let E := fun t => 4 * ((a+1) * total B ((a+1)^N) (scaled G S B N t))
  have step (t : Nat) (ht : t < N) : x t * x t + E (t+1) ≤ E t := by
    have h := step_bound G S i _ _ hn (Nat.pow_pos (Nat.succ_pos a))
      (scaled_mass G S B (Nat.le_of_lt ht)) (scaled_mass G S B ht) (scaled_step G S B ht)
    have tv : tvNum (translate G (S i) (scaled G S B N t)) (scaled G S B N t) = x t :=
      tvNum_scale (factor a B N t) (translate G (S i) (walkNum G S t)) (walkNum G S t)
    rw [tv] at h
    exact h
  refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (descent _ E N step) ?_)
  have h0 := total_bound B _ _ (scaled_mass G S B (Nat.zero_le N))
  refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (a+1) h0)) (Nat.le_of_eq ?_)
  change 4 * ((a+1) * (2 * (B+1) * D * D)) = _
  rw [Nat.mul_assoc _ D D, Nat.mul_assoc 2, Nat.mul_left_comm (a+1) 2,
    ← Nat.mul_assoc 4 2, ← Nat.mul_assoc _ (a+1), ← Nat.mul_assoc _ (B+1)]

private theorem factor_time (a B : Nat) (t : Fin N) :
    factor a B N t.val = (2^B * (a+1)) * timeScale a t := by
  rw [factor_step a B t.isLt, Nat.mul_assoc, Nat.mul_left_comm (2^B)]
  unfold factor timeScale
  cases N with
  | zero => exact Fin.elim0 t
  | succ N => rw [Nat.succ_sub_succ, Nat.succ_sub_one]

/-- The squared translation errors at the actual, equally weighted times.
The bound on normalized squared TV distances is `2*(a+1)*(B+1)`, since
`tvNum` measures the full L¹ distance and has not been divided by two. -/
theorem walk_variation (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (N : Nat) (hn : n ≤ 2^B) :
    let x := fun t : Fin N =>
      timeScale a t * tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t)
    let m := (a+1)^(N-1)
    sumFin N (fun t => x t * x t) ≤ 8 * (a+1) * (B+1) * (m * m) := by
  intro x m
  let c := 2^B * (a+1)
  have hc : 0 < c := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos a)
  have hm : 2^B * (a+1)^N ≤ c * m := by
    unfold c m
    cases N with
    | zero =>
      rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (Nat.succ_pos a))
    | succ N =>
      rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm _ (a+1), Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left (c := c*c) _ (Nat.mul_pos hc hc)
  let y := fun t : Fin N =>
    factor a B N t * tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t)
  have hy (t : Fin N) : (c*c) * (x t*x t) = y t*y t := by
    have he : y t = c*x t := by
      unfold y
      rw [factor_time, Nat.mul_assoc (2^B * (a+1))]
    rw [he, mul_mul_mul_comm c c]
  rw [← sumFin_mul_const, sumFin_congr hy]
  refine Nat.le_trans (scaled_variation G S i N hn)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)) (Nat.le_of_eq ?_))
  rw [mul_mul_mul_comm c m, Nat.mul_left_comm]

end Dyadic

private theorem summed_variation {n a B : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (N : Nat) (hn : n ≤ 2^B) :
    let x := sumFin N (fun t =>
      timeScale a t * tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t))
    let m := (a+1)^(N-1)
    x*x ≤ N * (8 * (a+1) * (B+1) * (m*m)) := by
  have hc := timeScale_sum_sq_le_card (a := a) (N := N)
    (fun t => tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t))
  exact Nat.le_trans hc (Nat.mul_le_mul_left N (Dyadic.walk_variation G S i N hn))

private theorem variation_to_tolerance {x a B N m u v : Nat}
    (hx : x*x ≤ N * (8 * (a+1) * (B+1) * (m*m)))
    (hN : 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u)) :
    x * v ≤ 2 * (N*m) * u := by
  apply Nat.mul_self_le_mul_self_iff.mp
  have he : 8 * (a+1) * (B+1) = (2*2) * (2 * (a+1) * (B+1)) := by
    rw [← Nat.mul_assoc (2*2), ← Nat.mul_assoc (2*2)]
  calc
    (x*v)*(x*v) = (x*x)*(v*v) := mul_mul_mul_comm _ _ _ _
    _ ≤ N * (8 * (a+1) * (B+1) * (m*m)) * (v*v) := Nat.mul_le_mul_right _ hx
    _ = N * ((m*m) * ((2*2) * (2 * (a+1) * (B+1) * (v*v)))) := by
      rw [he, Nat.mul_comm _ (m*m), Nat.mul_assoc N, Nat.mul_assoc (m*m),
        Nat.mul_assoc (2*2)]
    _ ≤ N * ((m*m) * ((2*2) * (N * (u*u)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN))
    _ = (2*(N*m)*u)*(2*(N*m)*u) := by ring

/-- Tolerance of the induced law at every sufficient horizon. No generation
or diameter assumption is needed. For a probability law take `N, v > 0`. -/
theorem short_walk_tolerates {n a B N u v : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (hn : n ≤ 2^B) (hN : 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u)) :
    Tolerates G S (averageInducedNum G S N) u v := by
  apply averageInduced_tolerates
  apply average_tolerates_of_sum
  intro i
  exact variation_to_tolerance (summed_variation G S i N hn) hN

end

section
open SWP.Probability.StopLaw (Atom branches branches_sum prepend prepend_sum mass)

/-! ## A single finite sample space for Lemma 3.1

The list of positive words and integer weights is fixed before the group,
its order and the assignment. Duplicate atoms are intentional. A lazy step
leaves the word alone or prepends one of the alphabet positions.
-/

namespace ShortLaw

variable {a n N : Nat}

private def fixedTime (a c : Nat) : Nat → List (Atom a)
  | 0 => [([], c)]
  | t+1 =>
    let xs := fixedTime a c t
    xs ++ branches a (fun i => xs.map (prepend 1 i))

private theorem fixedTime_mass (a c t : Nat) (f : PositiveWord a → Nat) :
    mass f (fixedTime a c t) = c * wordSum a t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    have hb (i : Fin a) :
        mass f ((fixedTime a c t).map (prepend 1 i)) =
          c * wordSum a t (fun w => f (i :: w)) := by
      rw [prepend_sum, Nat.one_mul, ih]
    rw [fixedTime]
    refine (Sampling.wsum_append _ _ _).trans ?_
    change mass f (fixedTime a c t) +
      mass f (branches a (fun i => (fixedTime a c t).map (prepend 1 i))) = _
    rw [branches_sum, sumFin_congr hb, sumFin_mul_const, ih, ← Nat.mul_add]
    rfl

private theorem branch_member {α : Type} {k : Nat} {x : α} {g : Fin k → List α}
    (h : x ∈ branches k g) : ∃ i, x ∈ g i := by
  induction k with
  | zero => cases h
  | succ k ih =>
    rw [branches] at h
    rcases List.mem_append.mp h with l | r
    · obtain ⟨i, hi⟩ := ih l
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, r⟩

private theorem fixedTime_support {c t : Nat} {x : Atom a}
    (h : x ∈ fixedTime a c t) : x.1.length ≤ t ∧ x.2 = c := by
  induction t generalizing x with
  | zero =>
    rw [fixedTime] at h
    cases h with
    | head => exact ⟨Nat.le_refl _, rfl⟩
    | tail _ h => cases h
  | succ t ih =>
    rw [fixedTime] at h
    rcases List.mem_append.mp h with l | r
    · exact ⟨Nat.le_trans (ih l).1 (Nat.le_succ _), (ih l).2⟩
    · obtain ⟨i, hi⟩ := branch_member r
      obtain ⟨y, hy, rfl⟩ := Sweep.mem_map_cases hi
      exact ⟨Nat.succ_le_succ (ih hy).1, (Nat.one_mul _).trans (ih hy).2⟩

/-- At time `t`, give each draw the multiplicity of its unused suffixes. -/
def samples (a N : Nat) : List (Atom a) :=
  branches N (fun t => fixedTime a (timeScale a t) t.val)

theorem support {x : Atom a} (hx : x ∈ samples a N) :
    x.1.length < N ∧ 0 < x.2 := by
  obtain ⟨t, ht⟩ := branch_member hx
  obtain ⟨hlen, hw⟩ := fixedTime_support ht
  refine ⟨Nat.lt_of_le_of_lt hlen t.isLt, ?_⟩
  rw [hw]
  exact Nat.pow_pos (Nat.succ_pos a)

theorem sample_mass (a N : Nat) (f : PositiveWord a → Nat) :
    mass f (samples a N) = sumFin N (fun t => timeScale a t * wordSum a t f) := by
  rw [samples, branches_sum]
  exact sumFin_congr fun _ => fixedTime_mass _ _ _ _

theorem total_mass (a N : Nat) :
    Sampling.wsum Prod.snd (samples a N) = averageDenominator a N := by
  have h : Sampling.wsum Prod.snd (samples a N) = mass (fun _ => 1) (samples a N) :=
    Sampling.wsum_congr (fun x _ => (Nat.mul_one x.2).symm)
  rw [h, sample_mass]
  refine Eq.trans (sumFin_congr (g := fun _ => (a+1)^(N-1)) ?_) (sumFin_const _ _)
  intro t
  rw [wordSum_const, equal_time_mass]

/-- Evaluate a list of weighted words on an arbitrary assignment. -/
def values (xs : List (Atom a)) (G : FinGroup n) (S : Fin a → Fin n) (g : Fin n) :=
  mass (fun w => if evalPositive G S w = g then 1 else 0) xs

theorem values_eq (a N : Nat) (G : FinGroup n) (S : Fin a → Fin n) (g : Fin n) :
    values (samples a N) G S g = averageInducedNum G S N g :=
  sample_mass a N (fun w => if evalPositive G S w = g then 1 else 0)

theorem tolerates {B u v : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (hn : n ≤ 2^B) (hN : 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u)) :
    Tolerates G S (values (samples a N) G S) u v := by
  have he := values_eq a N G S
  intro i
  have ht : ∀ g, translate G (S i) (values (samples a N) G S) g =
      translate G (S i) (averageInducedNum G S N) g := fun g => he (G.mul (G.inv (S i)) g)
  rw [tvNum_congr_left ht, tvNum_congr_right he, sumFin_congr he]
  exact short_walk_tolerates G S hn hN i

end ShortLaw

/-- Lemma 3.1 for positive rational tolerance `u/v`. The length bound applies
to every sampled word, including the empty word. All assignments share
one sample list, with no generation or diameter premise. -/
theorem short_positive_word_law (a B : Nat) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    ∃ xs : List (Atom a), 0 < Sampling.wsum Prod.snd xs ∧
      (∀ x ∈ xs, x.1.length * (u*u) < 2 * (a+1) * (B+1) * (v*v) ∧ 0 < x.2) ∧
      ∀ (n : Nat) (G : FinGroup n) (S : Fin a → Fin n), n ≤ 2^B →
        sumFin n (ShortLaw.values xs G S) = Sampling.wsum Prod.snd xs ∧
        Tolerates G S (ShortLaw.values xs G S) u v := by
  obtain ⟨N, hpos, hN, hcut⟩ := exists_walk_horizon a B hu hv
  refine ⟨ShortLaw.samples a N, ?_, ?_, ?_⟩
  · rw [ShortLaw.total_mass]
    exact averageDenominator_pos hpos
  · intro x hx
    obtain ⟨hlen, hw⟩ := ShortLaw.support hx
    exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hlen)) hcut, hw⟩
  · intro n G S hn
    refine ⟨?_, ShortLaw.tolerates G S hn hN⟩
    rw [sumFin_congr (ShortLaw.values_eq a N G S), sumFin_averageInducedNum, ShortLaw.total_mass]

end

/-!
## Uniform approximation and subgroup escape with the short positive walk

Corollary 3.2 and Lemma 3.3 of `periods.tex`, in integer masses.
For escape, the time bound and the denominator depend only on the
alphabet size and the order bound. The same word law applies after
conditioning on a history.
-/

private theorem sufficient_mass_pos {a B N u v : Nat} (hv : 0 < v)
    (hN : 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u)) :
    0 < averageDenominator a N := by
  have hp : 0 < N * (u*u) := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos a))
      (Nat.succ_pos B)) (Nat.mul_pos hv hv)) hN
  have hpos : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hp
    exact Nat.lt_irrefl 0 hp
  exact averageDenominator_pos hpos

/-- Corollary 3.2 applied to the induced short word law. The two scaled
distributions each have mass `n * averageDenominator a N`. -/
theorem short_walk_uniform {B N u v d : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (hn : n ≤ 2^B) (hv : 0 < v)
    (hN : 2 * (a+1) * (B+1) * (v*v) ≤ N * (u*u)) (hd : SignedDiameterLe G S d) :
    tvNum (fun i => n * averageInducedNum G S N i)
      (fun _ => averageDenominator a N) * v ≤ 2 * (n * averageDenominator a N) * (u * d) := by
  exact uniform_approximation_scaled G S _ u v d _ (short_walk_tolerates G S hn hN)
    hd (sumFin_averageInducedNum G S N) (sufficient_mass_pos hv hN)

/-- Draw a time in `[0, shortEscapeHorizon a B)` with tolerance
`1/(4*(B+1)^2)`. The time bound is `32*(a+1)*(B+1)^5`. -/
def shortEscapeHorizon (a B : Nat) : Nat :=
  let v := 4 * (B+1) * (B+1)
  2 * (a+1) * (B+1) * (v*v)

theorem shortEscapeHorizon_eq (a B : Nat) :
    shortEscapeHorizon a B = 32 * (a+1) * (B+1)^5 := by
  have sq (x : Nat) : x^2 = x*x := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  change 2 * (a+1) * (B+1) * (4 * (B+1) * (B+1) * (4 * (B+1) * (B+1))) = _
  rw [Nat.mul_assoc 4, ← sq (B+1), ← sq, Nat.mul_pow,
    ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_right_comm (2 * (a+1)),
    Nat.mul_right_comm 2 (a+1), Nat.mul_assoc (2 * 4^2 * (a+1)),
    Nat.mul_comm (B+1), ← Nat.pow_succ]

def shortEscapeLaw (G : FinGroup n) (S : Fin a → Fin n) (B : Nat) : Fin n → Nat :=
  averageInducedNum G S (shortEscapeHorizon a B)

theorem shortEscapeLaw_mass (G : FinGroup n) (S : Fin a → Fin n) (B : Nat) :
    sumFin n (shortEscapeLaw G S B) = averageDenominator a (shortEscapeHorizon a B) :=
  sumFin_averageInducedNum G S _

private theorem escape_den_pos (B : Nat) : 0 < 4 * (B+1) * (B+1) :=
  Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos B)) (Nat.succ_pos B)

theorem short_escape_mass_pos (a B : Nat) :
    0 < averageDenominator a (shortEscapeHorizon a B) :=
  sufficient_mass_pos (u := 1) (B := B) (escape_den_pos B) (by
    rw [Nat.mul_one]
    exact Nat.le_refl _)

theorem short_escape_tolerates (G : FinGroup n) (S : Fin a → Fin n)
    {B : Nat} (hn : n ≤ 2^B) :
    Tolerates G S (shortEscapeLaw G S B) 1 (4 * (B+1) * (B+1)) := by
  apply short_walk_tolerates G S hn
  rw [Nat.mul_one]
  exact Nat.le_refl _

/-- Lemma 3.3 with the tolerance denominator cancelled. The escape
probability is at least `1/(2*(B+1))` for every fixed left multiplier. -/
theorem short_escape_mass (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U] (z w : Fin n)
    (hU : FiniteSubgroup G U) (hgen : Generates G S) {B : Nat} (hn : n ≤ 2^B)
    (hw : ∃ g, ¬ U (conjugate G g w)) :
    averageDenominator a (shortEscapeHorizon a B) ≤
      2 * (B+1) * eventMass (shortEscapeLaw G S B) (shiftedBad G U z w) := by
  have h := constructed_escape_mass_sharp_z G S U z hU hgen (shortEscapeLaw G S B)
    B hn (short_escape_tolerates G S hn) w hw
  rw [shortEscapeLaw_mass, ← Nat.mul_assoc 2 (B+1), ← Nat.mul_assoc (2 * (B+1))] at h
  exact Nat.le_of_mul_le_mul_right h (escape_den_pos B)

/-- Left multiplication is invertible, so a repetition of the forward
orbit produces a return to the identity within the first `n` steps. -/
private theorem forward_return (G : FinGroup n) (s : Fin n) :
    ∃ k, k < n ∧ walk (G.mulLeft s) G.one (k+1) = G.one := by
  let f := G.mulLeft s
  have cancel (t : Nat) (x y : Fin n) : walk f x t = walk f y t → x = y := by
    induction t with
    | zero => exact fun h => h
    | succ t ih =>
      intro h
      apply ih
      have e := congrArg (G.mulLeft (G.inv s)) h
      change G.mulLeft (G.inv s) (G.mulLeft s (walk f x t)) =
        G.mulLeft (G.inv s) (G.mulLeft s (walk f y t)) at e
      rwa [G.mulLeft_inv_left, G.mulLeft_inv_left] at e
  obtain ⟨i, j, hij, hj, he⟩ := SWP.repetition n (fun t => (walk f G.one t).val)
    (fun t _ => (walk f G.one t).isLt)
  obtain ⟨k, hk⟩ := SWP.gap hij
  have hki : k+1+i = j := by
    rw [Nat.add_comm, Nat.add_comm k, ← Nat.add_assoc]
    exact hk
  refine ⟨k, Nat.le_trans (Nat.le_add_right (k+1) i) ?_, cancel i _ _ ?_⟩
  · rw [hki]
    exact hj
  · rw [← walk_add, hki]
    exact Fin.ext he.symm

/-- A generator inverse has a positive spelling of length at most `n-1`.
This only changes the generation premise, never the sampled words. -/
theorem positive_inverse_generator (G : FinGroup n) (S : Fin a → Fin n) (i : Fin a) :
    ∃ k, k < n ∧ evalPositive G S (List.replicate k i) = G.inv (S i) := by
  obtain ⟨k, hk, hret⟩ := forward_return G (S i)
  have eval (t : Nat) :
      evalPositive G S (List.replicate t i) = walk (G.mulLeft (S i)) G.one t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ]
      exact congrArg (G.mul (S i)) ih
  refine ⟨k, hk, ?_⟩
  have e : G.mul (S i) (evalPositive G S (List.replicate k i)) = G.one := by
    rw [eval k]
    exact hret
  have h := (evalPositive_mul_eq_iff G S i _ G.one).mp e
  rwa [G.mul_one] at h

/-- Signed generation suffices for the positive spellings used by the
normal-core argument, even when a generator is the identity. -/
theorem generates_of_signed (G : FinGroup n) (S : Fin a → Fin n)
    (hgen : ∀ g, ∃ w : SignedWord a, evalWord G S w = g) : Generates G S := by
  intro g
  obtain ⟨w, rfl⟩ := hgen g
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons l w ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨i,b⟩ := l
    cases b with
    | true => exact ⟨i :: v, congrArg (G.mul (S i)) hv⟩
    | false =>
      obtain ⟨k, _, hu⟩ := positive_inverse_generator G S i
      refine ⟨List.replicate k i ++ v, ?_⟩
      rw [word_eval_append, hu, hv]
      rfl

/-- Lemma 3.3 with ordinary group generation by signed words. -/
theorem short_escape_mass_of_signed (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U] (z w : Fin n)
    (hU : FiniteSubgroup G U)
    (hgen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g)
    {B : Nat} (hn : n ≤ 2^B) (hw : ∃ g, ¬ U (conjugate G g w)) :
    averageDenominator a (shortEscapeHorizon a B) ≤
      2 * (B+1) * eventMass (shortEscapeLaw G S B) (shiftedBad G U z w) :=
  short_escape_mass G S U z w hU (generates_of_signed G S hgen) hn hw

end SWP
