import SWP.Foundations.Mathlib.FiniteSets

/-!
# Finite probability and stopped walks

All weights have common denominator `D^(r+1) * K^r`. At each visit the
walk stops with probability `1/D`, or continues along a uniform letter.
The overflow term accounts for paths still running at the horizon.
-/

namespace SWP.Probability

theorem pred_mul_add (K M : Nat) (hK : 1 ≤ K) :
    (K - 1) * M + M = K * M := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]

theorem add_pred_mul (D A : Nat) (hD : 1 ≤ D) :
    A + (D - 1) * A = D * A := by
  rw [Nat.add_comm, pred_mul_add _ _ hD]

/-- The recursive presentation keeps the two truncation equations definitional. -/
def sumFin : (K : Nat) → (Fin K → Nat) → Nat
  | 0, _ => 0
  | K + 1, f => sumFin K (fun i => f i.castSucc) + f (Fin.last K)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (K : Nat) (f : Fin (K + 1) → Nat) :
    sumFin (K + 1) f =
      sumFin K (fun i => f i.castSucc) + f (Fin.last K) := rfl

theorem sumFin_eq {K : Nat} (f : Fin K → Nat) : sumFin K f = ∑ i, f i := by
  induction K with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin_succ, ih, Fin.sum_univ_castSucc]

theorem sumFin_mono {K : Nat} {f g : Fin K → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin K f ≤ sumFin K g := by
  rw [sumFin_eq, sumFin_eq]
  exact Finset.sum_le_sum fun i _ => h i

theorem sumFin_const (K c : Nat) : sumFin K (fun _ => c) = K * c := by
  simp [sumFin_eq]

theorem sumFin_const_le {K : Nat} {f : Fin K → Nat} {M : Nat} (h : ∀ i, f i ≤ M) :
    sumFin K f ≤ K * M :=
  (sumFin_mono (g := fun _ => M) h).trans_eq (sumFin_const K M)

theorem sumFin_congr {K : Nat} {f g : Fin K → Nat} (h : ∀ i, f i = g i) :
    sumFin K f = sumFin K g := congrArg (sumFin K) (funext h)

theorem sumFin_add {K : Nat} (f g : Fin K → Nat) :
    sumFin K (fun i => f i + g i) = sumFin K f + sumFin K g := by
  simp only [sumFin_eq, Finset.sum_add_distrib]

theorem sumFin_mul_const {K : Nat} (c : Nat) (f : Fin K → Nat) :
    sumFin K (fun i => c * f i) = c * sumFin K f := by
  simp only [sumFin_eq, Finset.mul_sum]

theorem sumFin_swap {N K : Nat} (f : Fin N → Fin K → Nat) :
    sumFin N (fun t => sumFin K (fun a => f t a)) =
      sumFin K (fun a => sumFin N (fun t => f t a)) := by
  simp only [sumFin_eq]
  exact Finset.sum_comm

theorem sumFin_delta {N : Nat} (s : Fin N) (w : Nat) :
    sumFin N (fun t => if s = t then w else 0) = w := by
  simp [sumFin_eq]

/-- Single out the term at `a`, then bound each of the other terms by `M`. -/
theorem sumFin_spec_le {K : Nat} (f : Fin K → Nat) (a : Fin K) {M : Nat}
    (h : ∀ i, f i ≤ M) : sumFin K f ≤ f a + (K - 1) * M := by
  rw [sumFin_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  apply Nat.add_le_add_left
  simpa [Finset.card_erase_of_mem] using
    (Finset.univ.erase a).sum_le_card_nsmul f M (fun i _ => h i)

def denom (D K r : Nat) : Nat := D ^ (r + 1) * K ^ r

theorem denom_succ (D K r : Nat) :
    denom D K (r + 1) = D * denom D K r * K := by
  unfold denom
  rw [Nat.pow_succ D (r + 1), Nat.pow_succ K r]
  ac_rfl

theorem stopWeight_eq (D K r : Nat) :
    D ^ (r + 1) * K ^ (r + 1) = denom D K r * K := by
  unfold denom
  rw [Nat.pow_succ K r]
  exact (Nat.mul_assoc (D ^ (r + 1)) (K ^ r) K).symm

theorem denom_pos {D K r : Nat} (hD : 0 < D) (hK : 0 < K) :
    0 < denom D K r := by
  unfold denom
  exact Nat.mul_pos (Nat.pow_pos hD) (Nat.pow_pos hK)

/-- Weight of the event that the walk from `s` first stops at `t` within `r`
steps.  At each visit to `s` the walk stops with weight `1` out of `D`; with
the remaining `D-1` parts it continues uniformly over the `K` letters.  The
horizon is finite, so this is a pure natural-number recursion. -/
def G (D : Nat) {N K : Nat} (step : Fin N → Fin K → Fin N) :
    Nat → Fin N → Fin N → Nat
  | 0, s, t => if s = t then 1 else 0
  | r + 1, s, t =>
      (if s = t then D ^ (r + 1) * K ^ (r + 1) else 0) +
        (D - 1) * sumFin K (fun a => G D step r (step s a) t)

/-- Weight of the overflow event `N > r` from `s`, with the same denominator. -/
def overflow (D : Nat) {N K : Nat} (step : Fin N → Fin K → Fin N) :
    Nat → Fin N → Nat
  | 0, _ => D - 1
  | r + 1, s =>
      (D - 1) * sumFin K (fun a => overflow D step r (step s a))

theorem sumFin_G_succ {N K D : Nat} (step : Fin N → Fin K → Fin N)
    (r : Nat) (s : Fin N) :
    sumFin N (fun t => G D step (r + 1) s t) =
      D ^ (r + 1) * K ^ (r + 1) +
        (D - 1) * sumFin K (fun a =>
          sumFin N (fun t => G D step r (step s a) t)) := by
  simp only [G, sumFin_add, sumFin_delta, sumFin_mul_const]
  rw [sumFin_swap (fun t a => G D step r (step s a) t)]

/-- Stopping and overflow together exhaust the probability mass. -/
theorem sumFin_G_add_overflow {N K D : Nat} (step : Fin N → Fin K → Fin N)
    (hD : 1 ≤ D) (r : Nat) (s : Fin N) :
    sumFin N (fun t => G D step r s t) + overflow D step r s = denom D K r := by
  induction r generalizing s with
  | zero => simpa [G, overflow, denom, sumFin_delta] using Nat.add_sub_of_le hD
  | succ r ih =>
    rw [sumFin_G_succ, overflow, Nat.add_assoc, ← Nat.mul_add, ← sumFin_add]
    simp only [ih, sumFin_const]
    rw [Nat.mul_comm K, stopWeight_eq, add_pred_mul _ _ hD, ← Nat.mul_assoc, denom_succ]

section

/-! ## Stopped walks and first visits

A visit carries weight relative to `(D*K)^h`, while a stop carries
weight relative to `D*(D*K)^h`. Working with the numerators keeps
the key inequalities valid at horizon zero.
-/

theorem sumFin_mul_right_const {K : Nat} (f : Fin K → Nat) (c : Nat) :
    sumFin K (fun i => f i * c) = sumFin K f * c := by
  simp only [sumFin_eq, Finset.sum_mul]

theorem le_sumFin {K : Nat} (f : Fin K → Nat) (i : Fin K) : f i ≤ sumFin K f := by
  rw [sumFin_eq]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Evaluate a word over the alphabet `Fin K` in a graph with transition
function `step`. -/
def stepWord {N K : Nat} (step : Fin N → Fin K → Fin N) :
    Fin N → List (Fin K) → Fin N
  | s, [] => s
  | s, a :: w => stepWord step (step s a) w

/-- Evaluate a word one letter at a time starting from a state. -/
theorem stepWord_cons {N K : Nat} (step : Fin N → Fin K → Fin N)
    (s : Fin N) (a : Fin K) (w : List (Fin K)) :
    stepWord step s (a :: w) = stepWord step (step s a) w := rfl

/-! ## Stopped-walk and first-visit weights -/

/-- First-visit weight: the sum, over all words that first hit `t` at some
time `<= h` while surviving until then, of the corresponding numerator with
denominator `(D*K)^h`.  If `s = t` the first hit is at time `0`. -/
def hitWeight (D : Nat) {N K : Nat} (step : Fin N → Fin K → Fin N) :
    Nat → Fin N → Fin N → Nat
  | 0, s, t => if s = t then 1 else 0
  | r + 1, s, t =>
      (if s = t then (D * K) ^ (r + 1) else 0) +
        (if s = t then 0 else
          (D - 1) * sumFin K (fun a => hitWeight D step r (step s a) t))
variable {N K D : Nat} (step : Fin N → Fin K → Fin N)

theorem hitWeight_self_eq (h : Nat) (s : Fin N) :
    hitWeight D step h s s = (D * K)^h := by
  cases h <;> simp [hitWeight]

theorem hitWeight_le_pow (_hD : 1 ≤ D) (h : Nat) (s t : Fin N) :
    hitWeight D step h s t ≤ (D * K)^h := by
  induction h generalizing s with
  | zero => simp [hitWeight]; split <;> decide
  | succ h ih =>
    by_cases e : s = t
    · subst s
      exact (hitWeight_self_eq step _ _).le
    simp only [hitWeight, ite_eq_right e, Nat.zero_add]
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (sumFin_const_le fun a => ih (step s a))

theorem G_step (h : Nat) (s t : Fin N) :
    G D step (h+1) s t = (if s = t then (D*K)^(h+1) else 0) +
      (D-1) * sumFin K (fun a => G D step h (step s a) t) := by
  rw [G, Nat.mul_pow]

/-- Extending the horizon can only increase the probability of stopping at t. -/
theorem G_scaled_step (_hD : 1 ≤ D) (r : Nat) (s t : Fin N) :
    D * K * G D step r s t ≤ G D step (r + 1) s t := by
  induction r generalizing s with
  | zero =>
    rw [G_step, G]
    split <;> simp
  | succ r ih =>
    rw [G_step step (r+1), G_step step r, Nat.mul_add,
      Nat.mul_left_comm _ (D-1), ← sumFin_mul_const]
    exact Nat.add_le_add (by split <;> simp [Nat.pow_succ'])
      (Nat.mul_le_mul_left _ (sumFin_mono fun a => ih (step s a)))

/-- Decompose the walk at the first visit to t. -/
theorem G_mul_pow_le (hD : 1 ≤ D) (h : Nat) (s t : Fin N) :
    G D step h s t * (D * K)^h ≤ G D step h t t * hitWeight D step h s t := by
  induction h generalizing s with
  | zero => simp [G, hitWeight]
  | succ h ih =>
    by_cases e : s = t
    · subst s
      rw [hitWeight_self_eq]
    let U := sumFin K (fun a => G D step h (step s a) t)
    let V := sumFin K (fun a => hitWeight D step h (step s a) t)
    have hs := sumFin_mono fun a => ih (step s a)
    rw [sumFin_mul_right_const, sumFin_mul_const] at hs
    rw [G_step step h s, hitWeight, ite_eq_right e, ite_eq_right e, Nat.zero_add, Nat.zero_add]
    calc
      _ = (D-1) * (D*K) * (U * (D*K)^h) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (D-1) * (D*K) * (G D step h t t * V) := Nat.mul_le_mul_left _ hs
      _ = (D*K * G D step h t t) * ((D-1) * V) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (G_scaled_step step hD h t t)

theorem G_le_self (hD : 1 ≤ D) (hK : 1 ≤ K) (h : Nat) (s t : Fin N) :
    G D step h s t ≤ G D step h t t :=
  Nat.le_of_mul_le_mul_right ((G_mul_pow_le step hD h s t).trans
    (Nat.mul_le_mul_left _ (hitWeight_le_pow step hD h s t))) (Nat.pow_pos (Nat.mul_pos hD hK))

theorem G_le_denom (hD : 1 ≤ D) (h : Nat) (s t : Fin N) :
    G D step h s t ≤ denom D K h :=
  (le_sumFin (fun x => G D step h s x) t).trans
    (Nat.le.intro (sumFin_G_add_overflow step hD h s))

theorem sum_nonheavy_le
    (hD : 1 ≤ D) (hK : 1 ≤ K) (h : Nat)
    (heavy : Fin N → Prop) [DecidablePred heavy]
    (hheavy : ∀ t, ¬ heavy t →
      8 * (N * N) * G D step h t t < denom D K h) :
    8 * sumFin N (fun s => sumFin N (fun t =>
        if heavy t then 0 else G D step h s t)) ≤ denom D K h := by
  by_cases zero : N = 0
  · subst N
    simp [sumFin]
  let f := fun s t => if heavy t then 0 else G D step h s t
  have point (s t) : 8 * (N*N) * f s t ≤ denom D K h := by
    unfold f
    split
    · simp
    · exact (Nat.mul_le_mul_left _ (G_le_self step hD hK h s t)).trans (hheavy _ ‹_›).le
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.pos_of_ne_zero zero) (Nat.pos_of_ne_zero zero))
  rw [← Nat.mul_assoc, Nat.mul_comm (N*N) 8, Nat.mul_assoc N N]
  simp only [← sumFin_mul_const]
  exact sumFin_const_le fun s => sumFin_const_le fun t => point s t

end

section
variable {N K D : Nat} (step : Fin N → Fin K → Fin N)

/-! ## Propagation of the deficit in a stopped walk

The one-letter inequality tracks a distinguished path. Its error term
telescopes along that path. For transfer between two starting points we
instead propagate the complementary weight, including overflow.
-/

private theorem stop_mass (D K h : Nat) :
    (D*K)^(h+1) = K * denom D K h := by
  rw [denom, Nat.mul_pow, Nat.pow_succ K h]
  ac_rfl

private theorem scale_total (hD : 1 ≤ D) (K B : Nat) :
    K*B + (D-1)*(K*B) = D*K*B := by
  rw [add_pred_mul _ _ hD, Nat.mul_assoc]

/-- Reserve one letter for the path and bound the other endpoints by the return weight. -/
private theorem one_letter (hD : 1 ≤ D) (hK : 1 ≤ K) (h : Nat)
    (t z : Fin N) (a : Fin K) :
    (D-1) * (G D step h t t - G D step h (step z a) t) ≤
      D*K * (G D step h t t - G D step h z t) +
      K * (denom D K h - G D step h t t) := by
  let T := G D step h t t
  let B := denom D K h
  have p := G_scaled_step step hD h z t
  rw [G_step, stop_mass] at p
  have bound := p.trans (Nat.add_le_add
    (show (if z = t then K*B else 0) ≤ K*B by split <;> simp)
    (Nat.mul_le_mul_left (D-1) (sumFin_spec_le _ a
      (fun i => G_le_self step hD hK h (step z i) t))))
  rw [Nat.mul_add] at bound
  have eq : (D-1)*T + (D-1)*((K-1)*T) = (D-1)*(K*T) := by
    rw [← Nat.mul_add, add_pred_mul _ _ hK]
  have sc := scale_total hD K T
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
  unfold T B at *
  omega

private theorem gap_succ {A R : Nat} (le : A ≤ R) (e : K+A = R) (r : Nat) :
    R^(r+1) - A^(r+1) = R^r*K + A*(R^r - A^r) := by
  have hi := Nat.mul_le_mul_left A (Nat.pow_le_pow_left le r)
  have eq : R^r * K + A * R^r = R^r * R := by
    rw [Nat.mul_comm A, ← Nat.mul_add, e]
  rw [Nat.pow_succ R, Nat.pow_succ', Nat.mul_sub]
  omega

private theorem path_bound (hD : 1 ≤ D) (hK : 1 ≤ K) (h : Nat)
    (t z : Fin N) (w : List (Fin K)) :
    (D-1)^w.length * (G D step h t t - G D step h (stepWord step z w) t) ≤
      (D*K)^w.length * (G D step h t t - G D step h z t) +
        ((D*K)^w.length - ((D-1)*K)^w.length) * (denom D K h - G D step h t t) := by
  induction w generalizing z with
  | nil => simp [stepWord]
  | cons a w ih =>
    let X := G D step h t t - G D step h z t
    let Y := denom D K h - G D step h t t
    let R := D*K
    let A := (D-1)*K
    let E := R^w.length - A^w.length
    have le : A ≤ R := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have da : D-1 ≤ A := Nat.le_mul_of_pos_right _ hK
    rw [List.length_cons, stepWord_cons, Nat.pow_succ', Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ (ih (step z a))).trans
    rw [Nat.mul_add, Nat.mul_left_comm (D-1) (R^w.length)]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (one_letter step hD hK h t z a))
      (Nat.mul_le_mul_right _ da)).trans_eq
    change R^w.length * (R*X + K*Y) + A*(E*Y) =
      R^(w.length+1)*X + (R^(w.length+1) - A^(w.length+1))*Y
    rw [gap_succ le (add_pred_mul _ _ hD) w.length, Nat.pow_succ, Nat.mul_add,
      Nat.add_mul]
    simp only [R, A, E, Nat.mul_assoc, Nat.add_assoc]

theorem deficit_general
    (hD : 1 ≤ D) (hK : 1 ≤ K)
    (h : Nat) (t : Fin N) (w : List (Fin K)) :
    ((D * K) ^ w.length - ((D - 1) * K) ^ w.length) *
        G D step h t t +
      (D - 1) ^ w.length *
        (G D step h t t - G D step h (stepWord step t w) t) ≤
    ((D * K) ^ w.length - ((D - 1) * K) ^ w.length) *
        denom D K h := by
  have bound := path_bound step hD hK h t t w
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_sub _ (denom D K h)] at bound
  have le := Nat.mul_le_mul_left
    ((D*K)^w.length - ((D-1)*K)^w.length) (G_le_denom step hD h t t)
  omega

private def loss (D h : Nat) (s t : Fin N) := denom D K h - G D step h s t

private theorem loss_upper (hD : 1 ≤ D) (h : Nat) (s t : Fin N) :
    loss step D (h+1) s t ≤ D*K * loss step D h s t := by
  unfold loss
  rw [denom_succ, Nat.mul_right_comm, Nat.mul_sub]
  exact Nat.sub_le_sub_left (G_scaled_step step hD h s t) _

private theorem loss_lower (hD : 1 ≤ D) (h : Nat) (s t : Fin N) :
    (D-1) * sumFin K (fun a => loss step D h (step s a) t) ≤ loss step D (h+1) s t := by
  unfold loss
  apply Nat.le_sub_of_add_le
  rw [G_step, Nat.add_left_comm, ← Nat.mul_add, ← sumFin_add,
    stop_mass, denom_succ, Nat.mul_right_comm D]
  simp only [Nat.sub_add_cancel (G_le_denom step hD h _ t), sumFin_const]
  rw [← scale_total hD]
  exact Nat.add_le_add_right (by split <;> simp) _

/-- Transfer the complementary weight via the first visit to s. -/
private theorem hit_loss (hD : 1 ≤ D) (h : Nat) (z s t : Fin N) :
    hitWeight D step h z s * loss step D h s t ≤ (D*K)^h * loss step D h z t := by
  induction h generalizing z with
  | zero =>
    by_cases e : z = s <;> simp [hitWeight, e]
  | succ h ih =>
    by_cases e : z = s
    · subst z
      rw [hitWeight_self_eq]
    let V := sumFin K (fun a => hitWeight D step h (step z a) s)
    let W := sumFin K (fun a => loss step D h (step z a) t)
    have hs := sumFin_mono fun a => ih (step z a)
    rw [sumFin_mul_right_const, sumFin_mul_const] at hs
    rw [hitWeight, ite_eq_right e, ite_eq_right e, Nat.zero_add]
    calc
      _ ≤ (D-1)*V * (D*K * loss step D h s t) :=
        Nat.mul_le_mul_left _ (loss_upper step hD h s t)
      _ = (D-1)*(D*K) * (V * loss step D h s t) := by ac_rfl
      _ ≤ (D-1)*(D*K) * ((D*K)^h * W) := Nat.mul_le_mul_left _ hs
      _ = (D*K)^(h+1) * ((D-1)*W) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (loss_lower step hD h z t)

theorem G_transfer_le
    (hD : 1 ≤ D) (_hK : 1 ≤ K) :
    ∀ (h : Nat) (z s t : Fin N),
      (D * K) ^ h * G D step h z t ≤
        hitWeight D step h z s * G D step h s t +
        ((D * K) ^ h - hitWeight D step h z s) * denom D K h := by
  intro h z s t
  have hhit := hit_loss step hD h z s t
  unfold loss at hhit
  rw [Nat.mul_sub, Nat.mul_sub] at hhit
  have hz := Nat.mul_le_mul_left ((D*K)^h) (G_le_denom step hD h z t)
  have hw := Nat.mul_le_mul_right (denom D K h) (hitWeight_le_pow step hD h z s)
  rw [Nat.sub_mul]
  omega

end

section

/-! ## Simultaneous entry into the finite heavy set

We stop one random word at a common horizon and apply it to all starting
vertices. The count of bad images bounds the indicator that any one of
them is outside the heavy set. -/

section SimultaneousEntry

variable {N K D : Nat}

/-- Number of current images `f s` that lie outside the heavy set. -/
def entryBadCount {N : Nat} (heavy : Fin N → Prop) [DecidablePred heavy]
    (f : Fin N → Fin N) : Nat :=
  sumFin N (fun s => if heavy (f s) then 0 else 1)

/-- Common-denominator weight of the event that stopping within `h` moves
catches at least one image outside the heavy set, with `f` recording the
images of all starting vertices after the common prefix. -/
def entryBadWeight (D : Nat) {N K : Nat} (step : Fin N → Fin K → Fin N)
    (heavy : Fin N → Prop) [DecidablePred heavy] :
    Nat → (Fin N → Fin N) → Nat
  | 0, f => if 0 < entryBadCount heavy f then 1 else 0
  | r + 1, f =>
      (if 0 < entryBadCount heavy f then
          D ^ (r + 1) * K ^ (r + 1) else 0) +
        (D - 1) * sumFin K (fun a =>
          entryBadWeight D step heavy r (fun s => step (f s) a))

private theorem nonheavy_delta
    (heavy : Fin N → Prop) [DecidablePred heavy] (u : Fin N) (Q : Nat) :
    sumFin N (fun t => if heavy t then 0 else if u = t then Q else 0) =
      (if heavy u then 0 else 1) * Q := by
  rw [← sumFin_delta u ((if heavy u then 0 else 1) * Q)]
  apply sumFin_congr
  intro t
  by_cases e : u = t
  · subst t
    simp [ite_mul]
  · simp [e]

/-- The immediate stopping mass is counted once for each bad image.
For the continuation, sum over the common first letter before the states. -/
theorem sum_nonheavy_G_succ
    (step : Fin N → Fin K → Fin N)
    (heavy : Fin N → Prop) [DecidablePred heavy]
    (h : Nat) (f : Fin N → Fin N) :
    sumFin N (fun s => sumFin N (fun t =>
      if heavy t then 0 else G D step (h + 1) (f s) t))
      = entryBadCount heavy f * (D ^ (h + 1) * K ^ (h + 1)) +
        (D - 1) * sumFin K (fun a =>
          sumFin N (fun s => sumFin N (fun t =>
            if heavy t then 0 else G D step h (step (f s) a) t))) := by
  let Q := D ^ (h + 1) * K ^ (h + 1)
  have expand (u t : Fin N) :
      (if heavy t then 0 else G D step (h+1) u t) =
        (if heavy t then 0 else if u = t then Q else 0) +
        (D - 1) * sumFin K (fun a => if heavy t then 0 else G D step h (step u a) t) := by
    by_cases ht : heavy t <;> simp [ht, G, Q, sumFin_const]
  simp only [expand, sumFin_add, nonheavy_delta, sumFin_mul_const, sumFin_mul_right_const,
    entryBadCount]
  congr 2
  simp only [sumFin_eq]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin N))
    (f := fun (a : Fin K) (s : Fin N) => ∑ t, if heavy t then 0 else G D step h (step (f s) a) t)]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Union bound, keeping the same sampled word at each starting vertex. -/
theorem entryBadWeight_le_nonheavy_sum
    (step : Fin N → Fin K → Fin N)
    (heavy : Fin N → Prop) [DecidablePred heavy] (h : Nat) (f : Fin N → Fin N) :
    entryBadWeight D step heavy h f ≤ sumFin N (fun s => sumFin N (fun t =>
      if heavy t then 0 else G D step h (f s) t)) := by
  induction h generalizing f with
  | zero =>
    simp only [entryBadWeight, G, nonheavy_delta, mul_one]
    have count (n : Nat) : (if 0 < n then 1 else 0) ≤ n := by split <;> omega
    exact count (entryBadCount heavy f)
  | succ h ih =>
    rw [entryBadWeight, sum_nonheavy_G_succ]
    apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (sumFin_mono fun _ => ih _))
    split
    · exact Nat.le_mul_of_pos_left _ (by assumption)
    · exact Nat.zero_le _

/-- Finite-horizon simultaneous entry bound: if every nonheavy vertex has
return weight below `denom / (8 N^2)`, then one common stopped word has bad
simultaneous-entry weight at most `denom / 8`. -/
theorem simultaneous_entry_heavy_le
    (step : Fin N → Fin K → Fin N) (hD : 1 ≤ D) (hK : 1 ≤ K) (h : Nat)
    (heavy : Fin N → Prop) [DecidablePred heavy]
    (hheavy : ∀ t, ¬ heavy t → 8 * (N * N) * G D step h t t < denom D K h) :
    8 * entryBadWeight D step heavy h (fun s => s) ≤ denom D K h := by
  have hle := entryBadWeight_le_nonheavy_sum (D := D) step heavy h
    (fun s => s)
  have hsum := sum_nonheavy_le (D := D) step hD hK h heavy hheavy
  exact Nat.le_trans (Nat.mul_le_mul_left 8 hle) hsum

end SimultaneousEntry

end

end SWP.Probability
