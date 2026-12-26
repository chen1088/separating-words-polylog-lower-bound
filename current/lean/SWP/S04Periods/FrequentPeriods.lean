import SWP.S04Periods.DivisorSquares

/-! # Odd primes and the prime-power criterion for divisibility -/

namespace SWP.Periods

section
variable {X : Type} {p h R : Nat}

def anyHit (f : X → Bool) (xs : List X) := xs.any f

theorem hit_iff {f : X → Bool} {xs : List X} :
    anyHit f xs = true ↔ ∃ x ∈ xs, f x = true := List.any_eq_true

def upTo : Nat → List Nat
  | 0 => []
  | k+1 => (k+1) :: upTo k

theorem upTo_mem : h ∈ upTo R ↔ 0 < h ∧ h ≤ R := by
  induction R with
  | zero => simp [upTo]; omega
  | succ R ih => rw [upTo, List.mem_cons, ih]; omega

theorem upTo_unique (R : Nat) : (upTo R).Nodup := by
  induction R with
  | zero => exact .nil
  | succ R ih => simp [upTo, upTo_mem, ih]

theorem upTo_length (R : Nat) : (upTo R).length = R := by
  induction R <;> simp_all [upTo]

def keep (f : X → Bool) (xs : List X) := xs.filter f

theorem keep_mem {f : X → Bool} {x : X} {xs : List X} :
    x ∈ keep f xs ↔ x ∈ xs ∧ f x = true := List.mem_filter

theorem keep_unique (f : X → Bool) {xs : List X} (u : xs.Nodup) : (keep f xs).Nodup :=
  u.filter f

def isPrime (p : Nat) : Bool := decide (Nat.Prime p)

theorem isPrime_iff : isPrime p = true ↔ Prime p :=
  decide_eq_true_iff.trans Nat.prime_def

theorem prime_factor (hh : 1 < h) : ∃ p, Prime p ∧ p ∣ h := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hh)
  exact ⟨p, Nat.prime_def.mp hp, hd⟩

def oddPrime (p : Nat) := if p = 2 then false else isPrime p
def primes (R : Nat) := keep oddPrime (upTo R)

theorem prime_mem : p ∈ primes R ↔ Prime p ∧ p ≠ 2 ∧ p ≤ R := by
  rw [primes, keep_mem, upTo_mem]
  by_cases h : p = 2
  · simp [oddPrime, h]
  simp only [oddPrime, ite_eq_right h, isPrime_iff]
  exact ⟨fun ⟨⟨_,le⟩,hp⟩ => ⟨hp,h,le⟩, fun ⟨hp,_,le⟩ => ⟨⟨hp.pos,le⟩,hp⟩⟩

theorem primes_unique (R : Nat) : (primes R).Nodup := keep_unique _ (upTo_unique R)

theorem dvd_of_powers {D : Nat} (_hh : 0 < h)
    (powers : ∀ p, Prime p → ∀ e : Nat, 0 < e → p^e ∣ h → p^e ∣ D) : h ∣ D := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd D h).mpr
  rintro p (_ | e) hp hd
  · simp
  · exact powers p (Nat.prime_def.mp hp) _ (Nat.succ_pos _) hd

end

section
open SWP.Probability
variable {p h R : Nat} {ps : List Nat}

/-! ## Products over finite lists of distinct primes -/

def powers (a : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: ps => p^(a p) * powers a ps

def AllPrime (ps : List Nat) : Prop := ∀ p ∈ ps, Prime p

theorem primes_all (R : Nat) : AllPrime (primes R) :=
  fun _ hp => (prime_mem.mp hp).1

theorem AllPrime.tail (ap : AllPrime (p :: ps)) : AllPrime ps :=
  fun q hq => ap q (List.Mem.tail _ hq)

theorem powers_pos (a : Nat → Nat) (ap : AllPrime ps) : 0 < powers a ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.pow_pos (ap p (List.Mem.head _)).pos) (ih ap.tail)

theorem powers_zero (a : Nat → Nat) (hz : ∀ p ∈ ps, a p = 0) : powers a ps = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [powers,hz p (List.Mem.head _),Nat.pow_zero,Nat.one_mul]
    exact ih (fun q hq => hz q (List.Mem.tail _ hq))

theorem powers_mem (a : Nat → Nat) (hp : p ∈ ps) : p^(a p) ∣ powers a ps := by
  induction hp with
  | head => exact Nat.dvd_mul_right _ _
  | tail _ _ ih => exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

theorem not_in_powers (a : Nat → Nat) (ap : AllPrime ps) (hp : Prime p)
    (hne : p ∉ ps) : ¬ p ∣ powers a ps := by
  induction ps with
  | nil => exact fun h => Nat.ne_of_gt hp.1 (dvd_bound h)
  | cons q qs ih =>
    have ne : p ≠ q := by intro e; subst q; exact hne (List.Mem.head _)
    intro h
    exact ih ap.tail (fun m => hne (List.Mem.tail _ m))
      (hp.cancel (hp.not_power (ap q (List.Mem.head _)) ne (a q)) h)

theorem powers_divide (a : Nat → Nat) (ap : AllPrime ps) (nd : ps.Nodup)
    (hdiv : ∀ p ∈ ps, p^(a p) ∣ h) : powers a ps ∣ h := by
  induction ps with
  | nil => exact Nat.one_dvd _
  | cons p ps ih =>
    cases nd with
    | cons hn hu =>
      have hp := ap p (List.Mem.head _)
      have absent : p ∉ ps := fun m => hn p m rfl
      exact hp.power_product (not_in_powers a ap.tail hp absent) (hdiv p (List.Mem.head _))
        (ih ap.tail hu (fun q hq => hdiv q (List.Mem.tail _ hq)))

theorem extract_power (a : Nat → Nat) (ap : AllPrime ps) (nd : ps.Nodup)
    (m : p ∈ ps) : ∃ F, powers a ps = p^(a p)*F ∧ ¬p ∣ F := by
  have hp := ap p m
  induction ps with
  | nil => cases m
  | cons q qs ih =>
    cases nd with
    | cons hn hu =>
      rcases List.mem_cons.mp m with e | ht
      · subst q
        exact ⟨powers a qs,rfl,not_in_powers a ap.tail hp (fun h => hn p h rfl)⟩
      · obtain ⟨F,hf,ne⟩ := ih ap.tail hu ht
        have pq : p ≠ q := Ne.symm (hn _ ht)
        refine ⟨q^(a q)*F,?_,fun h => ne (hp.cancel
          (hp.not_power (ap q (List.Mem.head _)) pq (a q)) h)⟩
        rw [powers,hf,Nat.mul_left_comm]

theorem next_not_dvd (a : Nat → Nat) (ap : AllPrime ps) (nd : ps.Nodup)
    (m : p ∈ ps) : ¬p^(a p+1) ∣ powers a ps := by
  obtain ⟨F,hf,hn⟩ := extract_power a ap nd m
  intro hd
  rw [Nat.pow_succ,hf] at hd
  exact hn (dvd_cancel_left (Nat.pow_pos (ap p m).pos) hd)

/-- A table of exponents includes zeroes for primes absent from D. -/
def product (R : Nat) (a : Nat → Nat) := powers a (primes R)

def threshold (a : Nat → Nat) (p : Nat) := p^(a p+1)

/-- Every missing factor of h is detected by the first unused power of
an odd prime. Such a power automatically fits in the period range. -/
theorem missing_power (a : Nat → Nat) (hh : Admissible R h)
    (hn : ¬h ∣ product R a) :
    ∃ p ∈ primes R, threshold a p ≤ R ∧ threshold a p ∣ h := by
  let f := fun p => divides (threshold a p) h
  cases e : anyHit f (primes R) with
  | true =>
    obtain ⟨p,hp,t⟩ := hit_iff.mp e
    have hd := (divides_iff _ _).mp t
    exact ⟨p,hp,Nat.le_trans (Nat.le_of_dvd hh.1 hd) hh.2.1,hd⟩
  | false =>
    apply False.elim
    apply hn
    apply dvd_of_powers hh.1
    intro p hp k hk hd
    have ph : p ∣ h := by
      have pd := power_dvd hk p
      rw [Nat.pow_one] at pd
      exact Nat.dvd_trans pd hd
    have p2 : p ≠ 2 := fun eq => hh.2.2 (eq ▸ ph)
    have pm := prime_mem.mpr ⟨hp,p2,Nat.le_trans (Nat.le_of_dvd hh.1 ph) hh.2.1⟩
    rcases Nat.lt_or_ge (a p) k with lt | le
    · have bad : f p = true := (divides_iff _ _).mpr (Nat.dvd_trans (power_dvd lt p) hd)
      have he := hit_iff.mpr ⟨p,pm,bad⟩
      rw [e] at he; cases he
    · exact Nat.dvd_trans (power_dvd le p) (powers_mem a pm)

theorem threshold_excludes (a : Nat → Nat) (pm : p ∈ primes R) (hd : threshold a p ∣ h) :
    ¬h ∣ product R a :=
  fun he => next_not_dvd a (primes_all R) (primes_unique R) pm (Nat.dvd_trans hd he)

end

section
open SWP.Sampling
variable {R E : Nat} {xs : Node} {ps : List Nat}

/-! ## Integer form of the weighted log estimate (Lemma 4.3)

Charge each pair the product of the selected powers dividing its period.
Compute the weighted geometric product by rows and by prime columns.
No logarithms or rounded real weights are used.
-/

def charge (f : Nat → Nat) : Node → Nat
  | [] => 1
  | p :: xs => (f p.1)^(weight p) * charge f xs

theorem charge_const (k : Nat) (xs : Node) : charge (fun _ => k) xs = k^(mass xs) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => rw [charge,ih,mass_cons,Nat.pow_add]

theorem charge_le {f g : Nat → Nat} (le : ∀ p ∈ xs, f p.1 ≤ g p.1) :
    charge f xs ≤ charge g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le _ (List.Mem.head _)) _)
      (ih (fun q hq => le q (List.Mem.tail p hq)))

theorem charge_mul (xs : Node) (f g : Nat → Nat) :
    charge (fun h => f h * g h) xs = charge f xs * charge g xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [charge, ih, Nat.mul_pow, charge, charge,
      Nat.mul_assoc, Nat.mul_left_comm (g p.1 ^ weight p), ← Nat.mul_assoc]

def cell (a : Nat → Nat) (h p : Nat) := if divides (p^(a p)) h then a p else 0

theorem cell_divides (a : Nat → Nat) (h p : Nat) : p^(cell a h p) ∣ h := by
  unfold cell
  by_cases e : divides (p^(a p)) h = true
  · rw [ite_eq_left e]; exact (divides_iff _ _).mp e
  · rw [ite_eq_right e,Nat.pow_zero]; exact Nat.one_dvd _

theorem row_le (a : Nat → Nat) (ap : AllPrime ps) (nd : ps.Nodup)
    (v : Valid R E xs) : charge (fun h => powers (cell a h) ps) xs ≤ R^(mass xs) := by
  rw [← charge_const]
  apply charge_le
  intro x hx
  have h := (v x hx).1
  exact Nat.le_trans (Nat.le_of_dvd h.1 (powers_divide _ ap nd (fun p _ => cell_divides a x.1 p))) h.2.1

theorem column_eq (a : Nat → Nat) (p : Nat) (xs : Node) :
    charge (fun h => p^(cell a h p)) xs =
      (p^(a p))^(measure (divides (p^(a p))) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let f := divides (p^(a p))
    have step : measure f (x :: xs) =
        (match f x.1 with | true => weight x | false => 0) + measure f xs := rfl
    rw [charge,ih,step,Nat.pow_add]
    unfold cell
    cases e : divides (p^(a p)) x.1 with
    | true =>
      have he : f x.1 = true := e
      rw [he]; rfl
    | false =>
      have he : f x.1 = false := e
      rw [he]
      change (p^0)^weight x * _ = (p^(a p))^0 * _
      rw [Nat.pow_zero,Nat.one_pow,Nat.pow_zero]

def Frequent (xs : Node) (q : Nat) : Prop :=
  0 < mass xs ∧ mass xs ≤ 8 * measure (divides q) xs

/-- Compare the two geometric products one column at a time. -/
theorem columns_le (a : Nat → Nat) (ap : AllPrime ps)
    (hf : ∀ p ∈ ps, Frequent xs (p^(a p))) :
    (powers a ps)^(mass xs) ≤ (charge (fun h => powers (cell a h) ps) xs)^8 := by
  induction ps with
  | nil =>
    change 1^(mass xs) ≤ (charge (fun _ => 1) xs)^8
    rw [charge_const,Nat.one_pow]; exact Nat.le_refl _
  | cons p ps ih =>
    have hp := ap p (List.Mem.head _)
    have hcol : (p^(a p))^(mass xs) ≤ (charge (fun h => p^(cell a h p)) xs)^8 := by
      rw [column_eq,← Nat.pow_mul (p^(a p)) _ 8,Nat.mul_comm _ 8]
      exact Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (hf p (List.Mem.head _)).2
    change (p^(a p) * powers a ps)^(mass xs) ≤
      (charge (fun h => p^(cell a h p) * powers (cell a h) ps) xs)^8
    rw [Nat.mul_pow, charge_mul xs (fun h => p^(cell a h p)) (fun h => powers (cell a h) ps),
      Nat.mul_pow]
    exact Nat.mul_le_mul hcol (ih ap.tail (fun q hq => hf q (List.Mem.tail p hq)))

theorem pow_le_cancel {a b k : Nat} (hk : 0 < k) (h : a^k ≤ b^k) : a ≤ b := by
  rcases Nat.lt_or_ge b a with lt | le
  · cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      have ha := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
      have cmp := Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_of_lt lt) k))
        (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos ha))
      rw [Nat.pow_succ,Nat.pow_succ] at h
      exact (Nat.not_lt_of_ge h cmp).elim
  · exact le

theorem frequent_product_le (a : Nat → Nat) (ap : AllPrime ps) (nd : ps.Nodup)
    (v : Valid R E xs) (pos : 0 < mass xs) (hf : ∀ p ∈ ps, Frequent xs (p^(a p))) :
    powers a ps ≤ R^8 := by
  apply pow_le_cancel pos
  rw [← Nat.pow_mul, Nat.mul_comm 8, Nat.pow_mul]
  exact Nat.le_trans (columns_le a ap hf) (Nat.pow_le_pow_left (row_le a ap nd v) _)

end

section
open SWP.Sampling
variable {xs : Node} {p q e R E : Nat}

/-! ## Maximal frequent exponents, the product D and the first rare powers -/

theorem measure_witness {f : Nat → Bool} (pos : 0 < measure f xs) :
    ∃ x ∈ xs, f x.1 = true := by
  cases eq : anyHit (fun x : Pair => f x.1) xs with
  | true => exact hit_iff.mp eq
  | false =>
    have zero : measure f xs = 0 := by
      refine Eq.trans ?_ (wsum_zero xs)
      apply wsum_congr
      intro x hx
      unfold maskWeight
      dsimp only
      cases h : f x.1 with
      | false => rfl
      | true =>
        have he : anyHit (fun x : Pair => f x.1) xs = true := hit_iff.mpr ⟨x,hx,h⟩
        rw [eq] at he; cases he
    rw [zero] at pos
    exact (Nat.lt_irrefl _ pos).elim

theorem measure_one (xs : Node) : measure (divides 1) xs = mass xs := by
  apply wsum_congr
  intro x _
  unfold maskWeight
  dsimp only
  rw [(divides_iff _ _).mpr (Nat.one_dvd x.1)]

theorem Frequent.witness (hf : Frequent xs q) : ∃ x ∈ xs, q ∣ x.1 := by
  have pos : 0 < measure (divides q) xs := by
    apply Nat.pos_of_ne_zero
    intro e
    have h := hf.2
    rw [e,Nat.mul_zero] at h
    exact Nat.not_lt_of_ge h hf.1
  obtain ⟨x,hx,h⟩ := measure_witness pos
  exact ⟨x,hx,(divides_iff _ _).mp h⟩

theorem Frequent.bound (hf : Frequent xs q) (v : Valid R E xs) : q ≤ R := by
  obtain ⟨x,hx,h⟩ := hf.witness
  exact Nat.le_trans (Nat.le_of_dvd (v x hx).1.1 h) (v x hx).1.2.1

theorem Frequent.range (hp : Prime p) (hf : Frequent xs (p^e)) (v : Valid R E xs) :
    e ≤ R :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left hp.1 _) (hf.bound v))

/-- Check positive exponents only. If there are no hits the exponent is zero. -/
private def latest (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if P (k+1) then k+1 else latest P k

private theorem latest_spec (P : Nat → Bool) (k : Nat) :
    (latest P k = 0 ∨ P (latest P k) = true) ∧
      ∀ i, i ≤ k → P i = true → i ≤ latest P k := by
  induction k with
  | zero => exact ⟨Or.inl rfl,fun _ h _ => h⟩
  | succ k ih =>
    rw [latest]
    by_cases e : P (k+1) = true
    · rw [ite_eq_left e]
      exact ⟨Or.inr e,fun _ h _ => h⟩
    · rw [ite_eq_right e]
      refine ⟨ih.1,?_⟩
      intro i h hi
      rcases Nat.eq_or_lt_of_le h with eq | lt
      · subst i; exact (e hi).elim
      · exact ih.2 i (Nat.le_of_lt_succ lt) hi

def frequentAt (xs : Node) (p k : Nat) : Bool :=
  decide (0 < mass xs ∧ mass xs ≤ 8 * measure (divides (p^k)) xs)

def exponent (R : Nat) (xs : Node) (p : Nat) := latest (frequentAt xs p) R

def common (R : Nat) (xs : Node) := product R (exponent R xs)

theorem exponent_spec (R : Nat) (xs : Node) (p : Nat) :
    exponent R xs p = 0 ∨ Frequent xs (p^(exponent R xs p)) := by
  rcases (latest_spec (frequentAt xs p) R).1 with h | h
  · exact Or.inl h
  · right; unfold Frequent; exact of_decide_eq_true h

theorem exponent_max (hp : Prime p) (v : Valid R E xs) (hf : Frequent xs (p^e)) :
    e ≤ exponent R xs p :=
  (latest_spec (frequentAt xs p) R).2 e (hf.range hp v) (decide_eq_true hf)

theorem exponent_frequent (R : Nat) (pos : 0 < mass xs) (p : Nat) :
    Frequent xs (p^(exponent R xs p)) := by
  rcases exponent_spec R xs p with eq | hf
  · rw [eq,Nat.pow_zero]
    refine ⟨pos,?_⟩
    rw [measure_one]
    have le := Nat.mul_le_mul_right (mass xs) (show 1 ≤ 8 by decide)
    rw [Nat.one_mul] at le
    exact le
  · exact hf

theorem next_rare (hp : Prime p) (v : Valid R E xs) (pos : 0 < mass xs) :
    8 * measure (divides (threshold (exponent R xs) p)) xs < mass xs := by
  apply Nat.lt_of_not_ge
  intro le
  exact Nat.not_succ_le_self _ (exponent_max hp v (e := exponent R xs p+1) ⟨pos,le⟩)

theorem common_pos (R : Nat) (xs : Node) : 0 < common R xs :=
  powers_pos _ (primes_all R)

theorem common_empty (R : Nat) : common R [] = 1 := by
  apply powers_zero
  intro p _
  rcases exponent_spec R [] p with h | h
  · exact h
  · exact (Nat.lt_irrefl _ h.1).elim

/-- Lemma 4.3 for the actual product of maximal frequent prime powers. -/
theorem frequent_bound (hR : 0 < R) (v : Valid R E xs) : common R xs ≤ R^8 := by
  cases xs with
  | nil =>
    rw [common_empty]
    exact Nat.pow_pos hR
  | cons x xs =>
    have pos := mass_positive v (fun h => nomatch h)
    exact frequent_product_le _ (primes_all R) (primes_unique R) v pos
      (fun p _ => exponent_frequent R pos p)

end

section
open SWP.Sampling
variable {R E h d p : Nat} {xs : Node} {a : Nat → Nat} {ps : List Nat}

/-! ## Actual period tests

True denotes T and false denotes S. A test chooses distinct odd primes
and checks the first power above the assigned exponent of each one.
-/

set_option genInjectivity false in
structure Test where
  exp : Nat → Nat
  selected : List Nat

def Test.Legal (u : Test) (R : Nat) : Prop :=
  u.selected.Nodup ∧ ∀ p ∈ u.selected, p ∈ primes R ∧ threshold u.exp p ≤ R

def Test.answer (u : Test) (h : Nat) : Bool :=
  anyHit (fun p => divides (threshold u.exp p) h) u.selected

theorem Test.hit (u : Test) (h : Nat) :
    u.answer h = true ↔ ∃ p ∈ u.selected, threshold u.exp p ∣ h := by
  constructor
  · intro ht
    obtain ⟨p,hp,e⟩ := hit_iff.mp ht
    exact ⟨p,hp,(divides_iff _ _).mp e⟩
  · rintro ⟨p,hp,e⟩
    exact hit_iff.mpr ⟨p,hp,(divides_iff _ _).mpr e⟩

/-- A period can only lose a T answer when replaced by a divisor. -/
theorem Test.up (u : Test) (hd : d ∣ h) (he : u.answer d = true) : u.answer h = true := by
  obtain ⟨p,hp,e⟩ := (u.hit _).mp he
  exact (u.hit _).mpr ⟨p,hp,Nat.dvd_trans e hd⟩

def full (R : Nat) (a : Nat → Nat) : Test :=
  ⟨a,keep (fun p => decide (threshold a p ≤ R)) (primes R)⟩

theorem full_mem :
    p ∈ (full R a).selected ↔ p ∈ primes R ∧ threshold a p ≤ R := by
  constructor
  · intro hp
    obtain ⟨m,e⟩ := keep_mem.mp hp
    exact ⟨m,of_decide_eq_true e⟩
  · rintro ⟨m,e⟩
    exact keep_mem.mpr ⟨m,decide_eq_true e⟩

theorem full_legal (R : Nat) (a : Nat → Nat) : (full R a).Legal R :=
  ⟨keep_unique _ (primes_unique R), fun _ hp => full_mem.mp hp⟩

theorem full_T (a : Nat → Nat) (hh : Admissible R h) :
    (full R a).answer h = true ↔ ¬h ∣ product R a := by
  constructor
  · intro ht
    obtain ⟨p,hp,hd⟩ := ((full R a).hit h).mp ht
    exact threshold_excludes a (full_mem.mp hp).1 hd
  · intro hn
    obtain ⟨p,hp,le,hd⟩ := missing_power a hh hn
    exact ((full R a).hit h).mpr ⟨p,full_mem.mpr ⟨hp,le⟩,hd⟩

theorem full_S (a : Nat → Nat) (hh : Admissible R h) :
    (full R a).answer h = false ↔ h ∣ product R a := by
  constructor
  · intro hs
    cases e : divides h (product R a) with
    | true => exact (divides_iff _ _).mp e
    | false =>
      have hn : ¬ h ∣ product R a := by
        intro hd
        have t := (divides_iff _ _).mpr hd
        rw [e] at t; cases t
      have t := (full_T a hh).mpr hn
      rw [hs] at t; cases t
  · intro hd
    cases e : (full R a).answer h with
    | true => exact ((full_T a hh).mp e hd).elim
    | false => rfl

def fixed (R : Nat) (xs : Node) := full R (exponent R xs)
def divisorMass (D : Nat) (ys : Node) := measure (fun h => divides h D) ys
def AllDivide (D : Nat) (ys : Node) : Prop := ∀ y ∈ ys, y.1 ∣ D

theorem full_partition (a : Nat → Nat) (v : Valid R E xs) :
    measure (full R a).answer xs + divisorMass (product R a) xs = mass xs := by
  have e : measure (compl (full R a).answer) xs = divisorMass (product R a) xs := by
    apply measure_congr
    intro x hx
    have hh := (v x hx).1
    unfold compl
    cases he : (full R a).answer x.1 with
    | false => exact ((divides_iff _ _).mpr ((full_S a hh).mp he)).symm
    | true =>
      cases hd : divides x.1 (product R a) with
      | false => rfl
      | true => exact ((full_T a hh).mp he ((divides_iff _ _).mp hd)).elim
  rw [← e]
  exact measure_partition _ _

theorem terminal_decision (a : Nat → Nat) (v : Valid R E xs) :
    AllDivide (product R a) xs ∨ ∃ x ∈ xs, (full R a).answer x.1 = true := by
  cases he : anyHit (fun x : Pair => (full R a).answer x.1) xs with
  | true => exact Or.inr (hit_iff.mp he)
  | false =>
    left
    intro x hx
    apply (full_S a (v x hx).1).mp
    cases h : (full R a).answer x.1 with
    | false => rfl
    | true =>
      have ht : anyHit (fun y : Pair => (full R a).answer y.1) xs = true :=
        hit_iff.mpr ⟨x,hx,h⟩
      rw [he] at ht; cases ht

end

end SWP.Periods
