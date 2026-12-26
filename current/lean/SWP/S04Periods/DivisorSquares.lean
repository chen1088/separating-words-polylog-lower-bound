import SWP.Foundations.Mathlib.Arithmetic
import SWP.Foundations.WordLemmas
import SWP.S02Identities.ProbabilityCore
import SWP.Foundations.Sampling

/-! # The finite divisor-square estimate (Lemma 4.2)

List divisors by their complementary factors m. For each cutoff k ≥ 1,
the sum S through k satisfies k S + h² ≤ 2 k h². This is the integral
form of telescoping 1/m² ≤ 1/(m-1) - 1/m for m ≥ 2.
-/

namespace SWP.Periods

section
open SWP.Probability
open SWP.Sampling (wsum wsum_cons)

theorem dvd_positive {a h : Nat} (hh : 0 < h) (hd : a ∣ h) : 0 < a :=
  Nat.pos_of_dvd_of_pos hd hh

def divides (d h : Nat) : Bool := decide (d ∣ h)

theorem divides_iff (d h : Nat) : divides d h = true ↔ d ∣ h := decide_eq_true_iff

/-- Visit the complementary divisors through the cutoff, starting at one. -/
def divisorsTo (h k : Nat) :=
  ((List.range k).filter fun i => divides (i + 1) h).map fun i => h / (i + 1)

def divisors (h : Nat) := divisorsTo h h

theorem divisor_mem {d h : Nat} (hh : 0 < h) : d ∈ divisors h ↔ d ∣ h := by
  simp only [divisors, divisorsTo, List.mem_map, List.mem_filter, List.mem_range, divides_iff]
  constructor
  · rintro ⟨i,⟨_, dvd⟩,rfl⟩
    exact Nat.div_dvd_of_dvd dvd
  · rintro ⟨m,rfl⟩
    have pos := Nat.pos_of_mul_pos_left hh
    have le := Nat.le_of_dvd hh (Nat.dvd_mul_left m d)
    refine ⟨m-1, ⟨by omega, ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel pos]; exact Nat.dvd_mul_left m d
    · rw [Nat.sub_add_cancel pos, Nat.mul_div_cancel _ pos]

private theorem advance {k S X A : Nat} (hk : 0 < k) (hs : k*S + X ≤ k*(2*X))
    (ha : k*(k+1)*A ≤ X) : (k+1)*(A+S) + X ≤ (k+1)*(2*X) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k * ((k+1)*(A+S)+X) = k*(k+1)*A + k*X + (k+1)*(k*S) := by
      rw [Nat.mul_add, Nat.mul_add (k+1), Nat.mul_add, ← Nat.mul_assoc k (k+1) A,
        Nat.mul_left_comm k (k+1) S, Nat.add_right_comm]
    _ ≤ X + k*X + (k+1)*(k*S) :=
      Nat.add_le_add_right (Nat.add_le_add_right ha _) _
    _ = (k+1)*(k*S + X) := by
      rw [Nat.add_comm X, ← Nat.succ_mul, Nat.add_comm, Nat.mul_add]
    _ ≤ (k+1)*(k*(2*X)) := Nat.mul_le_mul_left _ hs
    _ = k*((k+1)*(2*X)) := Nat.mul_left_comm _ _ _

private theorem squares_step (h k : Nat) :
    wsum (fun d => d^2) (divisorsTo h (k+1)) =
      (if k+1 ∣ h then (h / (k+1))^2 else 0) + wsum (fun d => d^2) (divisorsTo h k) := by
  by_cases hd : k+1 ∣ h <;>
    simp [divisorsTo, List.range_succ, divides, hd, Sampling.wsum_eq, Nat.add_comm]

theorem divisor_partial (h k : Nat) (hk : 0 < k) :
    k * wsum (fun d => d^2) (divisorsTo h k) + h^2 ≤ k * (2*h^2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [squares_step]
    cases k with
    | zero => simp [divisorsTo, Sampling.wsum_eq, two_mul]
    | succ k =>
      apply advance (Nat.succ_pos _) (ih (Nat.succ_pos _))
      split
      · calc
          _ ≤ (k+2)^2 * (h/(k+2))^2 :=
            Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
          _ = ((k+2)*(h/(k+2)))^2 := (Nat.mul_pow _ _ _).symm
          _ ≤ h^2 := Nat.pow_le_pow_left (Nat.mul_div_le _ _) _
      · simp

theorem divisor_square {h : Nat} (hh : 0 < h) :
    wsum (fun d => d^2) (divisors h) < 2*h^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a := h)
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pow_pos hh)) (divisor_partial h h hh)

end

section
variable {a b c d p q x y : Nat}

/-! ## Divisibility and cancellation for prime-power tests -/

theorem dvd_zero (a : Nat) : a ∣ 0 := Nat.dvd_zero a
theorem dvd_sub (ha : d ∣ a) (hb : d ∣ b) : d ∣ a-b := Nat.dvd_sub ha hb
theorem dvd_add (ha : d ∣ a) (hb : d ∣ b) : d ∣ a+b := Nat.dvd_add ha hb
theorem dvd_cancel_left (ha : 0 < a) (h : a*b ∣ a*c) : b ∣ c :=
  Nat.dvd_of_mul_dvd_mul_left ha h
theorem dvd_mul_left (h : b ∣ c) (a : Nat) : a*b ∣ a*c := Nat.mul_dvd_mul_left a h
theorem dvd_bound (h : a ∣ 1) : a = 1 := Nat.eq_one_of_dvd_one h

def Coprime (a b : Nat) := ∀ d : Nat, d ∣ a → d ∣ b → d = 1

theorem Coprime.toNat (h : Coprime a b) : Nat.Coprime a b :=
  h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem coprime_product (_ha : 0 < a) (_hb : 0 < b) (co : Coprime a b)
    (ac : a ∣ c) (bc : b ∣ c) : a*b ∣ c :=
  co.toNat.mul_dvd_of_dvd_of_dvd ac bc

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem Prime.toNat (h : Prime p) : Nat.Prime p := Nat.prime_def.mpr h

theorem Prime.pos (h : Prime p) : 0 < p := h.toNat.pos

theorem Prime.not_divides (hp : Prime p) (hq : Prime q) (hne : p ≠ q) : ¬p ∣ q :=
  fun h => hne ((hq.2 p h).resolve_left (Nat.ne_of_gt hp.1))

theorem Prime.cancel (hp : Prime p) (hx : ¬p ∣ x) (h : p ∣ x*y) : p ∣ y :=
  (hp.toNat.dvd_mul.mp h).resolve_left hx

theorem Prime.not_power (hp : Prime p) (hq : Prime q) (hne : p ≠ q) (k : Nat) :
    ¬p ∣ q^k := fun h => hp.not_divides hq hne (hp.toNat.dvd_of_dvd_pow h)

theorem power_dvd {e f : Nat} (he : e ≤ f) (p : Nat) : p^e ∣ p^f := Nat.pow_dvd_pow p he

theorem Prime.power_cancel (hp : Prime p) (hx : ¬p ∣ x) {k : Nat}
    (h : p^k ∣ x*y) : p^k ∣ y :=
  ((hp.toNat.coprime_iff_not_dvd.mpr hx).pow_left k).dvd_of_dvd_mul_left h

theorem Prime.power_product (hp : Prime p) (hx : ¬p ∣ x) {k : Nat}
    (h : p^k ∣ y) (hd : x ∣ y) : p^k*x ∣ y :=
  ((hp.toNat.coprime_iff_not_dvd.mpr hx).pow_left k).mul_dvd_of_dvd_of_dvd h hd

end

section
open SWP.Sampling

/-! ## Pairs of periods and remaining exceptions

Ordinary and exceptional contributions are first counted with multiplicity.
At a child we keep each reachable pair once, including when several parents
give the same contribution.
-/

abbrev Pair := Nat × Nat
abbrev Node := List Pair

def Admissible (R h : Nat) := 0 < h ∧ h ≤ R ∧ ¬ 2 ∣ h
def Valid (R E : Nat) (xs : Node) := ∀ p ∈ xs, Admissible R p.1 ∧ p.2 ≤ E
def weight (p : Pair) := p.1 ^ 2 * 256 ^ p.2
def mass (xs : Node) := wsum weight xs
def measure (f : Nat → Bool) (xs : Node) := masked weight (fun p => f p.1) xs

variable {R E : Nat} {xs : Node}

theorem admissible_divisor {h d : Nat} (h₀ : Admissible R h) (hd : d ∣ h) :
    Admissible R d :=
  ⟨dvd_positive h₀.1 hd,Nat.le_trans (Nat.le_of_dvd h₀.1 hd) h₀.2.1,
   fun h => h₀.2.2 (Nat.dvd_trans h hd)⟩

theorem mass_cons (p : Pair) (ys : Node) : mass (p :: ys) = weight p + mass ys := rfl

theorem mass_positive (v : Valid R E xs) (hne : xs ≠ []) : 0 < mass xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := (v p (List.Mem.head ps)).1.1
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos (by decide)))
      (Nat.le_add_right (weight p) (mass ps))

theorem measure_le (f : Nat → Bool) (xs : Node) : measure f xs ≤ mass xs :=
  masked_le_wsum _ _ _

theorem measure_congr {f g : Nat → Bool} (h : ∀ p ∈ xs, f p.1 = g p.1) :
    measure f xs = measure g xs := by
  apply wsum_congr
  intro p hp
  unfold maskWeight
  dsimp only
  rw [h p hp]

def compl (f : Nat → Bool) := fun h => notBool (f h)

theorem measure_partition (f : Nat → Bool) (xs : Node) :
    measure f xs + measure (compl f) xs = mass xs :=
  failureWeight_partition weight xs (fun p => f p.1)

theorem unique_one {X : Type} {x y : X} (h : x ∈ [y]) : x = y := by
  rcases List.mem_cons.mp h with e | hn
  · exact e
  · cases hn

def present {X : Type} [DecidableEq X] (p : X) : List X → Bool
  | [] => false
  | q :: qs => if p = q then true else present p qs

theorem present_iff {X : Type} [DecidableEq X] (p : X) (ps : List X) :
    present p ps = true ↔ p ∈ ps := by
  induction ps with
  | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | cons q qs ih =>
    change (if p = q then true else present p qs) = true ↔ p ∈ q :: qs
    by_cases e : p = q
    · subst q; rw [ite_eq_left rfl]
      exact ⟨fun _ => List.Mem.head _,fun _ => rfl⟩
    · rw [ite_eq_right e]
      exact ⟨fun h => List.Mem.tail _ (ih.mp h),fun h => ih.mpr ((List.mem_cons.mp h).resolve_left e)⟩

def unique {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | p :: ps => if present p ps then unique ps else p :: unique ps

theorem unique_cons {X : Type} [DecidableEq X] (p : X) (ps : List X) :
    unique (p :: ps) = if present p ps then unique ps else p :: unique ps := rfl

theorem unique_mem {X : Type} [DecidableEq X] {p : X} {ps : List X} :
    p ∈ unique ps ↔ p ∈ ps := by
  induction ps with
  | nil => exact Iff.rfl
  | cons q qs ih =>
    rw [unique_cons]
    by_cases h : present q qs = true
    · rw [ite_eq_left h]
      refine ⟨fun e => List.Mem.tail _ (ih.mp e),fun e => ih.mpr ?_⟩
      rcases List.mem_cons.mp e with eq | ht
      · rw [eq]; exact (present_iff q qs).mp h
      · exact ht
    · rw [ite_eq_right h]
      constructor
      · intro e
        rcases List.mem_cons.mp e with eq | ht
        · rw [eq]; exact List.Mem.head _
        · exact List.Mem.tail _ (ih.mp ht)
      · intro e
        rcases List.mem_cons.mp e with eq | ht
        · rw [eq]; exact List.Mem.head _
        · exact List.Mem.tail _ (ih.mpr ht)

theorem unique_weight {X : Type} [DecidableEq X] (w : X → Nat) (ps : List X) :
    wsum w (unique ps) ≤ wsum w ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [unique_cons,wsum_cons]
    by_cases h : present q qs = true
    · rw [ite_eq_left h]; exact Nat.le_trans ih (Nat.le_add_left _ _)
    · rw [ite_eq_right h]; exact Nat.add_le_add_left ih _

end

section
open SWP.Sampling

/-! ## Full exceptional contributions to either child (Lemma 4.2) -/

def exceptional (p : Pair) : Node :=
  match p.2 with
  | 0 => []
  | j+1 => expand (divisors p.1) fun d => [(d,j)]

def exceptions (xs : Node) := expand xs exceptional

/-- The successor form enforces the budget even when the period stays
unchanged. The divisor must be positive. -/
def Drop (p q : Pair) : Prop := q.2 + 1 = p.2 ∧ 0 < q.1 ∧ q.1 ∣ p.1

theorem exceptional_mem {p q : Pair} (hp : 0 < p.1) :
    q ∈ exceptional p ↔ Drop p q := by
  obtain ⟨h,j⟩ := p
  cases j with
  | zero =>
    constructor
    · intro hx; cases hx
    · intro hx; exact (Nat.ne_of_gt (Nat.succ_pos _) hx.1).elim
  | succ j =>
    change q ∈ expand (divisors h) (fun d => [(d,j)]) ↔ Drop (h,j+1) q
    constructor
    · intro hq
      obtain ⟨d,hd,he⟩ := mem_expand_elim hq
      have k := (divisor_mem hp).mp hd
      rw [unique_one he]
      exact ⟨rfl,dvd_positive hp k,k⟩
    · intro hx
      apply mem_expand_intro ((divisor_mem hp).mpr hx.2.2)
      have e : q = (q.1,j) := Prod.ext rfl (Nat.succ.inj hx.1)
      exact e.symm ▸ List.Mem.head []

theorem exceptional_mass (h j : Nat) :
    mass (exceptional (h,j+1)) = wsum (fun d => d^2) (divisors h) * 256^j := by
  change wsum weight (expand (divisors h) (fun d => [(d,j)])) = _
  rw [wsum_expand,← wsum_mul_const_right]
  exact wsum_congr fun _ _ => rfl

theorem pair_exception_cost (p : Pair) (hp : 0 < p.1) :
    128 * mass (exceptional p) < weight p := by
  obtain ⟨h,j⟩ := p
  cases j with
  | zero =>
    change 128*0 < h^2 * 256^0
    exact Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos (by decide))
  | succ j =>
    rw [exceptional_mass]
    change 128 * (_ * 256^j) < h^2 * 256^(j+1)
    calc
      128 * (wsum (fun d => d^2) (divisors h)*256^j) <
          128 * (2*h^2*256^j) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_right (divisor_square hp) (Nat.pow_pos (by decide))) (by decide)
      _ = h^2 * 256^(j+1) := by
        rw [Nat.pow_succ 256 j, ← Nat.mul_assoc 128, ← Nat.mul_assoc 128, Nat.mul_comm (128*2),
          Nat.mul_assoc, Nat.mul_comm (128*2)]

/-- This estimate even counts every parent separately before deduplication. -/
theorem exception_cost {xs : Node} (hp : ∀ p ∈ xs, 0 < p.1) :
    128 * mass (exceptions xs) ≤ mass xs := by
  unfold exceptions mass
  rw [wsum_expand,← wsum_mul_const_left]
  exact wsum_le fun p hm => Nat.le_of_lt (pair_exception_cost p (hp p hm))

theorem drop_valid {R E : Nat} {p q : Pair} (hp : Admissible R p.1 ∧ p.2 ≤ E)
    (e : Drop p q) : Admissible R q.1 ∧ q.2 ≤ E :=
  ⟨admissible_divisor hp.1 e.2.2,
    Nat.le_trans (Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq e.1))) hp.2⟩

/-- Ordinary survivors on branch b, where true denotes T and false denotes S. -/
def ordinary (f : Nat → Bool) (b : Bool) (xs : Node) :=
  expand xs (fun p => if f p.1 = b then [p] else [])

def child (f : Nat → Bool) (b : Bool) (xs : Node) :=
  unique (ordinary f b xs ++ exceptions xs)

theorem ordinary_mem {p : Pair} {xs : Node} {f : Nat → Bool} {b : Bool} :
    p ∈ ordinary f b xs ↔ p ∈ xs ∧ f p.1 = b := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_expand_elim h
    by_cases e : f q.1 = b
    · rw [ite_eq_left e] at he
      rw [unique_one he]
      exact ⟨hq,e⟩
    · rw [ite_eq_right e] at he; cases he
  · rintro ⟨hp,e⟩
    apply mem_expand_intro hp
    rw [ite_eq_left e]; exact List.Mem.head _

theorem child_mem {R E : Nat} {xs : Node} (v : Valid R E xs) {q : Pair} {f : Nat → Bool}
    {b : Bool} : q ∈ child f b xs ↔
      (q ∈ xs ∧ f q.1 = b) ∨ ∃ p ∈ xs, Drop p q := by
  constructor
  · intro h
    rcases List.mem_append.mp (unique_mem.mp h) with he | he
    · exact Or.inl (ordinary_mem.mp he)
    · obtain ⟨p,hp,e⟩ := mem_expand_elim he
      exact Or.inr ⟨p,hp,(exceptional_mem (v p hp).1.1).mp e⟩
  · rintro (h | ⟨p,hp,e⟩)
    · exact unique_mem.mpr (mem_append_left (ordinary_mem.mpr h) _)
    · exact unique_mem.mpr (mem_append_right _
        (mem_expand_intro hp ((exceptional_mem (v p hp).1.1).mpr e)))

theorem child_valid {R E : Nat} {xs : Node} (v : Valid R E xs) (f : Nat → Bool)
    (b : Bool) : Valid R E (child f b xs) := by
  intro q hq
  rcases (child_mem v).mp hq with ⟨h,_⟩ | ⟨p,hp,e⟩
  · exact v q h
  · exact drop_valid (v p hp) e

def branch (f : Nat → Bool) (b : Bool) : Nat → Bool :=
  fun h => if b then f h else notBool (f h)

theorem ordinary_mass (f : Nat → Bool) (b : Bool) (xs : Node) :
    mass (ordinary f b xs) = measure (branch f b) xs := by
  unfold ordinary mass
  rw [wsum_expand]
  apply wsum_congr
  intro p _
  unfold branch maskWeight
  dsimp only
  cases b <;> cases f p.1 <;> rfl

theorem child_bound {R E : Nat} {xs : Node} (v : Valid R E xs) (f : Nat → Bool) (b : Bool) :
    128 * mass (child f b xs) ≤ 128 * measure (branch f b) xs + mass xs := by
  have h := unique_weight weight (ordinary f b xs ++ exceptions xs)
  rw [wsum_append] at h
  change mass (child f b xs) ≤ mass (ordinary f b xs) + mass (exceptions xs) at h
  rw [ordinary_mass] at h
  apply Nat.le_trans (Nat.mul_le_mul_left 128 h)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (exception_cost (fun p hp => (v p hp).1.1)) _

end

end SWP.Periods
