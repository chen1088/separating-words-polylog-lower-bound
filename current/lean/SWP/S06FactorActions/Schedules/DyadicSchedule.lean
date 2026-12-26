import SWP.S02Identities.GrowthStage
import SWP.S02Identities.ProbabilityCore
import SWP.Foundations.Sampling

/-! # Squared scales over positive rounds (Lemma 6.6)

At most T/d rounds can carry a particular scale d. We use the integral
form d times the number of hits ≤ T, also when the final block is partial.
-/

namespace SWP.DyadicCalendar
open SWP.Sampling

section
variable {T d i j : Nat} {g : Nat → Nat}

def roundsSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => roundsSum f t + f (t+1)

theorem sum_le {f h : Nat → Nat} (le : ∀ t, 0 < t → t ≤ T → f t ≤ h t) :
    roundsSum f T ≤ roundsSum h T := by
  induction T with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    exact Nat.add_le_add (ih fun s hs st => le s hs (Nat.le_succ_of_le st))
      (le _ (Nat.succ_pos _) (Nat.le_refl _))

theorem sum_add (f h : Nat → Nat) (T : Nat) :
    roundsSum (fun t => f t + h t) T = roundsSum f T + roundsSum h T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [roundsSum,roundsSum,roundsSum,ih,Nat.add_add_add_comm]

theorem sum_const (c T : Nat) : roundsSum (fun _ => c) T = T*c := by
  induction T with
  | zero => exact (Nat.zero_mul _).symm
  | succ t ih => rw [roundsSum,ih,Nat.succ_mul]

theorem two_pow_lt (h : i < j) : 2^i < 2^j := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  rw [Nat.pow_succ,Nat.mul_comm,Nat.two_mul]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem of_two_pow_le (h : 2^i ≤ 2^j) : i ≤ j :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (two_pow_lt lt)

def hit (g : Nat → Nat) (d t : Nat) := if g t = d then 1 else 0

theorem hit_count (dv : ∀ t, 0 < t → t ≤ T → g t ∣ t) (d : Nat) :
    roundsSum (hit g d) T * d ≤ T := by
  induction T with
  | zero => exact Nat.le_of_eq (Nat.zero_mul d)
  | succ t ih =>
    have h := ih (fun s hs st => dv s hs (Nat.le_succ_of_le st))
    rw [roundsSum]
    unfold hit at *
    by_cases e : g (t+1) = d
    · rw [ite_eq_left e]
      have hd := dv (t+1) (Nat.succ_pos t) (Nat.le_refl _)
      rw [e] at hd
      obtain ⟨k,hk⟩ := hd
      have lt := Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le h) hk
      rw [Nat.mul_comm _ d] at lt
      rw [Nat.mul_comm _ d]
      exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.lt_of_mul_lt_mul_left lt)) (Nat.le_of_eq hk.symm)
    · rw [ite_eq_right e]
      exact Nat.le_succ_of_le h

def layer (g : Nat → Nat) (d t : Nat) := hit g d t * d^2

theorem layer_le (dv : ∀ t, 0 < t → t ≤ T → g t ∣ t) (d : Nat) :
    roundsSum (layer g d) T ≤ T*d := by
  have e : roundsSum (layer g d) T = roundsSum (hit g d) T * d^2 := by
    induction T with
    | zero => exact (Nat.zero_mul _).symm
    | succ t ih =>
      rw [roundsSum,roundsSum,Nat.add_mul,ih (fun s hs st => dv s hs (Nat.le_succ_of_le st))]
      rfl
  rw [e,Nat.pow_succ,Nat.pow_one,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hit_count dv d)

def truncated (g : Nat → Nat) (k t : Nat) := if g t ≤ 2^k then g t ^ 2 else 0

theorem truncated_step {t : Nat} (dy : ∃ j, g t = 2^j) (k : Nat) :
    truncated g (k+1) t ≤ truncated g k t + layer g (2^(k+1)) t := by
  obtain ⟨j,e⟩ := dy
  unfold truncated layer hit
  rw [e]
  by_cases le : 2^j ≤ 2^(k+1)
  · rw [ite_eq_left le]
    rcases Nat.eq_or_lt_of_le (of_two_pow_le le) with eq | lt
    · subst j
      rw [ite_eq_left rfl,Nat.one_mul]; exact Nat.le_add_left _ _
    · rw [ite_eq_left (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt_succ lt))]
      exact Nat.le_add_right _ _
  · rw [ite_eq_right le]; exact Nat.zero_le _

theorem truncated_budget (dy : ∀ t, 0 < t → t ≤ T → ∃ j, g t = 2^j)
    (dv : ∀ t, 0 < t → t ≤ T → g t ∣ t) (k : Nat) :
    roundsSum (truncated g k) T + T ≤ 2*T*2^k := by
  induction k with
  | zero =>
    have le : roundsSum (truncated g 0) T ≤ roundsSum (fun _ => 1) T := by
      apply sum_le
      intro t _ _
      unfold truncated
      by_cases ht : g t ≤ 2^0
      · rw [ite_eq_left ht]; exact Nat.pow_le_pow_left ht 2
      · rw [ite_eq_right ht]; exact Nat.zero_le _
    rw [sum_const,Nat.mul_one] at le
    rw [Nat.pow_zero,Nat.mul_one,Nat.two_mul]
    exact Nat.add_le_add_right le _
  | succ k ih =>
    have le : roundsSum (truncated g (k+1)) T ≤
        roundsSum (fun t => truncated g k t + layer g (2^(k+1)) t) T :=
      sum_le (fun t ht hT => truncated_step (dy t ht hT) k)
    rw [sum_add] at le
    apply Nat.le_trans (Nat.add_le_add_right le _)
    rw [Nat.add_right_comm]
    apply Nat.le_trans (Nat.add_le_add ih (layer_le dv (2^(k+1))))
    rw [Nat.pow_succ, ← Nat.mul_assoc T, ← Nat.mul_assoc (2*T),Nat.mul_comm 2 T,
      Nat.mul_right_comm T 2 (2^k),Nat.mul_comm _ 2,Nat.two_mul,Nat.mul_comm _ 2,Nat.two_mul]

/-- Generic square budget, with no need for g(t) to be the largest
permitted divisor. Time zero is excluded throughout. -/
theorem square_budget (dy : ∀ t, 0 < t → t ≤ T → ∃ j, g t = 2^j)
    (dv : ∀ t, 0 < t → t ≤ T → g t ∣ t)
    (cap : ∀ t, 0 < t → t ≤ T → g t ≤ 2^i) :
    roundsSum (fun t => g t ^ 2) T ≤ 2*T*2^i := by
  have le : roundsSum (fun t => g t ^ 2) T ≤ roundsSum (truncated g i) T := by
    apply sum_le
    intro t ht hT
    rw [truncated,ite_eq_left (cap t ht hT)]
  exact Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _) (truncated_budget dy dv i))

end

section
variable {k i j x : Nat}

/-! ## Exact binary rounding for the orbit schedule

ceilLog x is the least natural j with x ≤ 2^j. Thus the upper dyadic
scale for k is 2^(ceilLog (ceilLog k)), and the exact round count is
ceilLog (k^10), including when k is not a power of two.
-/

private def seek (x i : Nat) : Nat → Nat
  | 0 => i
  | s+1 => if x ≤ 2^i then i else seek x (i+1) s

private theorem seek_spec (x i s : Nat) (bound : x ≤ 2^(i+s)) :
    x ≤ 2^(seek x i s) ∧ ∀ j, i ≤ j → x ≤ 2^j → seek x i s ≤ j := by
  induction s generalizing i with
  | zero => exact ⟨bound,fun _ h _ => h⟩
  | succ s ih =>
    rw [seek]
    by_cases h : x ≤ 2^i
    · rw [ite_eq_left h]; exact ⟨h,fun _ le _ => le⟩
    · rw [ite_eq_right h]
      have next := ih (i+1) (by rw [Nat.add_right_comm i 1]; exact bound)
      refine ⟨next.1,?_⟩
      intro j le hj
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst j; exact (h hj).elim
      · exact next.2 _ lt hj

def ceilLog (x : Nat) := seek x 0 x
def capIndex (k : Nat) := ceilLog (ceilLog k)
def cap (k : Nat) := 2^(capIndex k)
def rounds (k : Nat) := ceilLog (k^10)

theorem ceilLog_spec (x : Nat) : x ≤ 2^(ceilLog x) ∧ ∀ j, x ≤ 2^j → ceilLog x ≤ j := by
  have h := seek_spec x 0 x (by rw [Nat.zero_add]; exact Growth.le_two_pow _)
  exact ⟨h.1,fun j => h.2 j (Nat.zero_le _)⟩

theorem ceilLog_le : ceilLog x ≤ i ↔ x ≤ 2^i :=
  ⟨fun le => Nat.le_trans (ceilLog_spec x).1 (Nat.pow_le_pow_right (by decide) le),
   (ceilLog_spec x).2 _⟩

theorem ceilLog_mono (le : i ≤ j) : ceilLog i ≤ ceilLog j :=
  ceilLog_le.mpr (Nat.le_trans le (ceilLog_spec j).1)

theorem ceilLog_positive (hx : 2 ≤ x) : 0 < ceilLog x := by
  apply Nat.pos_of_ne_zero
  intro e
  have h := (ceilLog_spec x).1
  rw [e] at h
  exact Nat.not_succ_le_self 1 (Nat.le_trans hx h)

theorem prior_lt (h : i < ceilLog x) : 2^i < x :=
  Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (ceilLog_le.mpr le) h

theorem ceilLog_upper (hx : 0 < x) : 2^(ceilLog x) ≤ 2*x := by
  cases e : ceilLog x with
  | zero => exact Nat.mul_pos (by decide) hx
  | succ i =>
    have lt : i < ceilLog x := by rw [e]; exact Nat.lt_succ_self _
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (prior_lt lt))

theorem capIndex_le : capIndex k ≤ i ↔ k ≤ 2^(2^i) := ceilLog_le.trans ceilLog_le

theorem cap_minimal : cap k ≤ 2^i ↔ k ≤ 2^(2^i) :=
  ⟨fun le => capIndex_le.mp (of_two_pow_le le),fun h =>
    Nat.pow_le_pow_right (by decide) (capIndex_le.mpr h)⟩

theorem cap_covers (k : Nat) : k ≤ 2^(cap k) := capIndex_le.mp (Nat.le_refl _)

theorem cap_mono (le : i ≤ j) : cap i ≤ cap j :=
  Nat.pow_le_pow_right (by decide) (ceilLog_mono (ceilLog_mono le))

theorem cap_le (hk : 2 ≤ k) : cap k ≤ 2*ceilLog k := ceilLog_upper (ceilLog_positive hk)

/-- Exact integer version of cap k ≤ 2 log₂ k, without rounding the right side. -/
theorem cap_unrounded (hk : 2 ≤ k) : 2^(cap k) ≤ k^2 := by
  unfold cap
  cases e : capIndex k with
  | zero => exact Nat.le_trans hk (by
      have h := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (show 0 < 2 by decide) hk) (show 1 ≤ 2 by decide)
      rw [Nat.pow_one] at h; exact h)
  | succ i =>
    have lt : 2^(2^i) < k := Nat.lt_of_not_ge fun le =>
      Nat.not_succ_le_self _ (e ▸ capIndex_le.mpr le : i+1 ≤ i)
    rw [Nat.pow_succ 2 i,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt lt) _

theorem rounds_le_iff : rounds k ≤ i ↔ k^10 ≤ 2^i := ceilLog_le

theorem rounds_bound (k : Nat) : rounds k ≤ 10 * ceilLog k := by
  apply rounds_le_iff.mpr
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (ceilLog_spec k).1 _

end

section
variable {d t j k μ : Nat}

/-! ## The capped dyadic scale of the orbit schedule

Only positive rounds are used. The same count of complete blocks both
decides divisibility and locates the next multiple strictly after a boundary.
-/

def blocks (d : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => let q := blocks d b
           if b+1 = d*(q+1) then q+1 else q

theorem block_bounds (hd : 0 < d) (t : Nat) :
    d * blocks d t ≤ t ∧ t < d * (blocks d t + 1) := by
  induction t with
  | zero =>
    rw [blocks,Nat.mul_one]
    exact ⟨Nat.le_refl _,hd⟩
  | succ t ih =>
    rw [blocks]
    dsimp only
    by_cases e : t+1 = d*(blocks d t + 1)
    · rw [ite_eq_left e]
      refine ⟨Nat.le_of_eq e.symm,?_⟩
      rw [Nat.mul_succ d (blocks d t + 1),← e]
      exact Nat.lt_add_of_pos_right hd
    · rw [ite_eq_right e]
      exact ⟨Nat.le_succ_of_le ih.1, Nat.lt_of_le_of_ne ih.2 e⟩

theorem full_block (hd : 0 < d) : t = d * blocks d t ↔ d ∣ t := by
  refine ⟨fun e => ⟨_,e⟩, ?_⟩
  rintro ⟨q,hq⟩
  have h := Nat.lt_of_le_of_lt (Nat.le_of_eq hq.symm) (block_bounds hd t).2
  exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq hq)
    (Nat.mul_le_mul_left d (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)))) (block_bounds hd t).1

/-- Largest permitted exponent when testing only through j. -/
def exponent (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if t = 2^(i+1) * blocks (2^(i+1)) t then i+1 else exponent t i

theorem exponent_spec (t j : Nat) :
    exponent t j ≤ j ∧ 2^(exponent t j) ∣ t ∧
      ∀ i, i ≤ j → 2^i ∣ t → i ≤ exponent t j := by
  induction j with
  | zero => exact ⟨Nat.le_refl _,⟨t,(Nat.one_mul _).symm⟩,fun _ le _ => le⟩
  | succ j ih =>
    rw [exponent]
    have h := full_block (t := t) (Nat.pow_pos (show 0 < 2 by decide) (n := j+1))
    by_cases e : t = 2^(j+1)*blocks (2^(j+1)) t
    · rw [ite_eq_left e]
      exact ⟨Nat.le_refl _,h.mp e,fun _ le _ => le⟩
    · rw [ite_eq_right e]
      refine ⟨Nat.le_succ_of_le ih.1, ih.2.1, ?_⟩
      intro i le dv
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst i; exact (e (h.mpr dv)).elim
      · exact ih.2.2 _ (Nat.le_of_lt_succ lt) dv

def valuation (t : Nat) := exponent t t

theorem valuation_spec (ht : 0 < t) :
    2^(valuation t) ∣ t ∧ ∀ i, 2^i ∣ t → i ≤ valuation t := by
  refine ⟨(exponent_spec t t).2.1,?_⟩
  intro i dv
  apply (exponent_spec t t).2.2 i _ dv
  obtain ⟨q,e⟩ := dv
  have hq : 0 < q := by
    cases q with
    | zero => rw [e,Nat.mul_zero] at ht; exact ht
    | succ => exact Nat.succ_pos _
  have le := Nat.mul_le_mul_left (2^i) hq
  rw [Nat.mul_one,← e] at le
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) le

/-- Round zero is a sentinel and is never tested for eligibility. -/
def scale (k t : Nat) := if t = 0 then 0 else min (2^(valuation t)) (cap k)

theorem scale_eq (ht : 0 < t) (k : Nat) :
    scale k t = min (2^(valuation t)) (cap k) := ite_eq_right (Nat.ne_of_gt ht)

theorem scale_spec (ht : 0 < t) (k : Nat) :
    (∃ i, scale k t = 2^i) ∧ scale k t ∣ t ∧ scale k t ≤ cap k := by
  rw [scale_eq ht,Nat.min_def]
  have dv := (valuation_spec ht).1
  by_cases le : 2^(valuation t) ≤ cap k
  · rw [ite_eq_left le]
    exact ⟨⟨_,rfl⟩,dv,le⟩
  · rw [ite_eq_right le]
    refine ⟨⟨capIndex k,rfl⟩,?_,Nat.le_refl _⟩
    have hi : capIndex k ≤ valuation t := of_two_pow_le (Nat.le_of_not_ge le)
    obtain ⟨q,e⟩ := dv
    refine ⟨2^(valuation t-capIndex k)*q,?_⟩
    unfold cap
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hi,← e]

theorem eligible_multiple (ht : 0 < t) (hμ : μ ≤ k) (dv : cap μ ∣ t) :
    μ ≤ 2^(scale k t) := by
  apply Nat.le_trans (cap_covers μ)
  apply Nat.pow_le_pow_right (by decide)
  rw [scale_eq ht,Nat.min_def]
  by_cases h : 2^(valuation t) ≤ cap k
  · rw [ite_eq_left h]
    exact Nat.pow_le_pow_right (by decide) ((valuation_spec ht).2 _ dv)
  · rw [ite_eq_right h]; exact cap_mono hμ

def total (k : Nat) := roundsSum (fun t => scale k t ^ 2) (rounds k)

theorem orbit_budget (k : Nat) : total k ≤ 2*rounds k*cap k :=
  square_budget (fun _ h _ => (scale_spec h k).1)
    (fun _ h _ => (scale_spec h k).2.1) (fun _ h _ => (scale_spec h k).2.2)

/-- Lemma 6.6 with an absolute constant and integer binary logarithms. -/
theorem orbit_calendar (hk : 2 ≤ k) : total k ≤ 40*(ceilLog k)^2 := by
  apply Nat.le_trans (orbit_budget k)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (rounds_bound k)) (cap_le hk))
  rw [← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_right_comm _ (ceilLog k) 2,
    Nat.mul_assoc _ (ceilLog k),Nat.pow_succ,Nat.pow_one]

end

section
variable {k μ t d b : Nat}

/-! ## Waiting-time arithmetic of Lemma 6.5

The group-theoretic premises about sections and their annihilation are
separate. The input list here only stores degrees and abelian flags.
-/

/-- Eligibility at a positive round is exactly a divisibility test. -/
theorem eligible_iff (ht : 0 < t) (hμ : μ ≤ k) :
    μ ≤ 2^(scale k t) ↔ cap μ ∣ t := by
  refine ⟨?_, eligible_multiple ht hμ⟩
  intro le
  obtain ⟨⟨i,e⟩,dv,_⟩ := scale_spec ht k
  rw [e] at le dv
  obtain ⟨q,eq⟩ := dv
  refine ⟨2^(i-capIndex μ)*q,?_⟩
  unfold cap
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (capIndex_le.mpr le),← eq]

def delay (d b : Nat) := d * (blocks d b + 1) - b

theorem first_multiple (hd : 0 < d) (b : Nat) :
    0 < delay d b ∧ delay d b ≤ d ∧ d ∣ b + delay d b ∧
    ∀ a, 0 < a → d ∣ b + a → delay d b ≤ a := by
  obtain ⟨lo,hi⟩ := block_bounds hd b
  have e : b + delay d b = d * (blocks d b + 1) := Nat.add_sub_of_le (Nat.le_of_lt hi)
  refine ⟨?_,?_,⟨_,e⟩,?_⟩
  · apply Nat.le_of_add_le_add_left (a := b)
    rw [e]; exact hi
  · apply Nat.le_of_add_le_add_left (a := b)
    rw [e,Nat.mul_succ]
    exact Nat.add_le_add_right lo _
  · rintro a ha ⟨q,hq⟩
    have lt := Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt lo (Nat.lt_add_of_pos_right ha)) hq
    apply Nat.le_of_add_le_add_left (a := b)
    rw [e,hq]
    exact Nat.mul_le_mul_left d (Nat.lt_of_mul_lt_mul_left lt)

theorem first_eligible (h₂ : 2 ≤ μ) (hμ : μ ≤ k) (b : Nat) :
    let a := delay (cap μ) b
    0 < a ∧ a ≤ cap μ ∧ 2^a ≤ μ^2 ∧ μ ≤ 2^(scale k (b+a)) ∧
    ∀ c, 0 < c → μ ≤ 2^(scale k (b+c)) → a ≤ c := by
  have addpos : ∀ {a}, 0 < a → 0 < b+a := fun h => Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  obtain ⟨pos,le,dv,early⟩ := first_multiple (show 0 < cap μ from Nat.pow_pos (by decide)) b
  exact ⟨pos,le,Nat.le_trans (Nat.pow_le_pow_right (by decide) le) (cap_unrounded h₂),
    eligible_multiple (addpos pos) hμ dv,
    fun c hc e => early c hc ((eligible_iff (addpos hc) hμ).mp e)⟩

end

end SWP.DyadicCalendar
