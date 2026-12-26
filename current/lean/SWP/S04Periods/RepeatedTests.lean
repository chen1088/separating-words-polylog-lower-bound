import SWP.S04Periods.FrequentPeriods

/-! # Weight retained under a fixed test

Track the total weight and the part that still answers T. On an S edge
the latter can only come from exceptional transitions of T parents.
-/

namespace SWP.Periods

section
open SWP.Sampling
variable {R E : Nat} {xs : Node} {p : Pair}

def hitWeight (u : Test) := maskWeight weight (fun p => u.answer p.1)

theorem hit_exception (u : Test) (hp : 0 < p.1) :
    128 * measure u.answer (exceptional p) ≤ hitWeight u p := by
  unfold hitWeight maskWeight
  dsimp only
  cases e : u.answer p.1 with
  | true =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (measure_le _ _))
      (Nat.le_of_lt (pair_exception_cost p hp))
  | false =>
    rcases Nat.eq_zero_or_pos (measure u.answer (exceptional p)) with hz | ht
    · rw [hz,Nat.mul_zero]
    · obtain ⟨q,hq,h⟩ := measure_witness ht
      have k := u.up ((exceptional_mem hp).mp hq).2.2 h
      rw [e] at k; cases k

theorem hit_exceptions (u : Test) (v : Valid R E xs) :
    128 * measure u.answer (exceptions xs) ≤ measure u.answer xs := by
  unfold measure exceptions
  rw [masked_expand,← wsum_mul_const_left]
  exact wsum_le fun p hp => hit_exception u (v p hp).1.1

theorem hit_ordinary_S (u : Test) (xs : Node) :
    measure u.answer (ordinary u.answer false xs) = 0 := by
  rcases Nat.eq_zero_or_pos (measure u.answer (ordinary u.answer false xs)) with h | h
  · exact h
  · obtain ⟨x,hx,he⟩ := measure_witness h
    rw [(ordinary_mem.mp hx).2] at he; cases he

theorem hit_child (u : Test) (xs : Node) (b : Bool) :
    measure u.answer (child u.answer b xs) ≤
      measure u.answer (ordinary u.answer b xs) + measure u.answer (exceptions xs) := by
  have h := unique_weight (hitWeight u) (ordinary u.answer b xs ++ exceptions xs)
  rw [wsum_append] at h
  exact h

private theorem double_bound {x y : Nat} (h : 128*x ≤ 128*y+y) : x ≤ 2*y := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128 by decide)
  rw [Nat.two_mul,Nat.mul_add]
  apply Nat.le_trans h
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (show 1 ≤ 128 by decide))

theorem hit_S (u : Test) (v : Valid R E xs) :
    128 * measure u.answer (child u.answer false xs) ≤ measure u.answer xs := by
  have h := hit_child u xs false
  rw [hit_ordinary_S, Nat.zero_add] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (hit_exceptions u v)

theorem hit_T (u : Test) (v : Valid R E xs) :
    measure u.answer (child u.answer true xs) ≤ 2 * measure u.answer xs := by
  have h := Nat.le_trans (hit_child u xs true)
    (Nat.add_le_add_right (measure_le _ _) _)
  rw [ordinary_mass] at h
  apply double_bound
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (hit_exceptions u v) _

theorem total_S (u : Test) (v : Valid R E xs) :
    mass (child u.answer false xs) ≤ 2 * mass xs :=
  double_bound (Nat.le_trans (child_bound v _ _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (measure_le _ _)) _))

theorem total_T (u : Test) (v : Valid R E xs) :
    128 * mass (child u.answer true xs) ≤ 128 * measure u.answer xs + mass xs :=
  child_bound v _ _

/-- Every S before a surviving T has spent a unit of its budget. -/
def Budget (u : Test) (E s : Nat) (ys : Node) : Prop :=
  ∀ p ∈ ys, u.answer p.1 = true → p.2 + s ≤ E

theorem budget_start (u : Test) (v : Valid R E xs) : Budget u E 0 xs :=
  fun p hp _ => (v p hp).2

theorem budget_S {s : Nat} {u : Test} (v : Valid R E xs) (h : Budget u E s xs) :
    Budget u E (s+1) (child u.answer false xs) := by
  intro q hq ht
  rcases (child_mem v).mp hq with ⟨_,e⟩ | ⟨p,hp,e⟩
  · rw [e] at ht; cases ht
  · rw [Nat.add_comm s 1,← Nat.add_assoc,e.1]
    exact h p hp (u.up e.2.2 ht)

theorem budget_T {s : Nat} {u : Test} (v : Valid R E xs) (h : Budget u E s xs) :
    Budget u E s (child u.answer true xs) := by
  intro q hq ht
  rcases (child_mem v).mp hq with ⟨hp,_⟩ | ⟨p,hp,e⟩
  · exact h q hp ht
  · have le : q.2 ≤ p.2 := Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq e.1)
    exact Nat.le_trans (Nat.add_le_add_right le _) (h p hp (u.up e.2.2 ht))

theorem budget_leaf {a : Nat → Nat} (v : Valid R E xs)
    (h : Budget (full R a) E (E+1) xs) : AllDivide (product R a) xs := by
  intro p hp
  apply (full_S a (v p hp).1).mp
  cases e : (full R a).answer p.1 with
  | false => rfl
  | true => exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (h p hp e))).elim

/-- Integer encoding of retention by a factor of at most (9/10)^m. -/
def Shrunk (m W V : Nat) : Prop := 10^m * V ≤ 9^m * W

theorem shrink_step {W V A : Nat} (h : 128*V ≤ 128*A+W) (ha : 8*A ≤ 7*W) :
    Shrunk 1 W V := by
  have e : 128*A ≤ 112*W := by
    have k := Nat.mul_le_mul_left 16 ha
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at k
    exact k
  have k := Nat.le_trans h (Nat.add_le_add_right e W)
  rw [← Nat.succ_mul] at k
  change 10*V ≤ 9*W
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128 by decide)
  rw [Nat.mul_left_comm 128 10]
  apply Nat.le_trans (Nat.mul_le_mul_left _ k)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem initial_T (v : Valid R E xs)
    (half : mass xs ≤ 2 * divisorMass (common R xs) xs) :
    Shrunk 1 (mass xs) (mass (child (fixed R xs).answer true xs)) := by
  let W := mass xs
  let A := measure (fixed R xs).answer xs
  let B := divisorMass (common R xs) xs
  have part : A + B = W := full_partition _ v
  have le : 2*A ≤ W := by
    apply Nat.le_of_add_le_add_right (b := 2*B)
    rw [← Nat.mul_add,part,Nat.two_mul W]
    exact Nat.add_le_add_left half _
  apply shrink_step (total_T _ v)
  have k := Nat.mul_le_mul_left 4 le
  rw [← Nat.mul_assoc] at k
  exact Nat.le_trans k (Nat.mul_le_mul_right _ (show 4 ≤ 7 by decide))

end

section
open SWP.Sampling
variable {R E s t m W : Nat} {u : Test} {xs ys : Node}

/-! ## Repeating the original test through the first tie (Lemma 4.4)

The invariant counts every T against a preceding S using the strict lead
before each T. It works directly on distinct pairs and avoids summing
over subsets of exceptional positions.
-/

/-- The two constructors that continue testing require a strict S lead
and a live S budget. Neither can cross an earlier tie. -/
inductive AfterS (u : Test) (E : Nat) (xs : Node) : Nat → Nat → Node → Prop where
  | first : AfterS u E xs 1 0 (child u.answer false xs)
  | moreS {s t : Nat} {ys : Node} : AfterS u E xs s t ys → t < s → s ≤ E →
      AfterS u E xs (s+1) t (child u.answer false ys)
  | moreT {s t : Nat} {ys : Node} : AfterS u E xs s t ys → t < s → s ≤ E →
      AfterS u E xs s (t+1) (child u.answer true ys)

theorem AfterS.counts (h : AfterS u E xs s t ys) :
    0 < s ∧ t ≤ s ∧ s ≤ E+1 ∧ t ≤ E := by
  induction h with
  | first => exact ⟨Nat.zero_lt_one, Nat.zero_le _, Nat.succ_pos _, Nat.zero_le _⟩
  | moreS _ _ cap ih =>
    exact ⟨Nat.succ_pos _,Nat.le_succ_of_le ih.2.1,Nat.succ_le_succ cap,ih.2.2.2⟩
  | moreT _ lt cap ih => exact ⟨ih.1,lt,ih.2.2.1,Nat.le_trans lt cap⟩

theorem AfterS.length (h : AfterS u E xs s t ys) : 1 ≤ s+t ∧ s+t ≤ 2*E+1 := by
  obtain ⟨pos,_,hs,ht⟩ := h.counts
  refine ⟨Nat.le_trans pos (Nat.le_add_right _ _),?_⟩
  rw [Nat.two_mul,Nat.add_right_comm E E 1]
  exact Nat.add_le_add hs ht

/-- A T nondivisor survives s S answers only after s exceptions. At a
prefix with t ≤ s, all survivors together pay at least the t paired losses. -/
structure Retained (u : Test) (R E W s t : Nat) (ys : Node) : Prop where
  valid : Valid R E ys
  budget : Budget u E s ys
  total : 128^t * mass ys ≤ 2^(s+t)*W
  hits : 128^s * measure u.answer ys ≤ 2^(s+t)*W

theorem retained_start (u : Test) (v : Valid R E xs) : Retained u R E (mass xs) 0 0 xs := by
  refine ⟨v,budget_start u v,Nat.le_refl _,?_⟩
  exact Nat.mul_le_mul_left 1 (measure_le _ _)

private theorem double_step {k n X Y : Nat} (h : 128^k*X ≤ 2^n*W) (h' : Y ≤ 2*X) :
    128^k*Y ≤ 2^(n+1)*W := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ h')
  rw [Nat.mul_left_comm,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h

theorem Retained.S (h : Retained u R E W s t ys) :
    Retained u R E W (s+1) t (child u.answer false ys) := by
  refine ⟨child_valid h.valid _ _,budget_S h.valid h.budget,?_,?_⟩
  · rw [Nat.add_right_comm s 1]
    exact double_step h.total (total_S u h.valid)
  · rw [Nat.pow_succ 128 s,Nat.mul_assoc, Nat.add_right_comm s 1]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hit_S u h.valid))
      (Nat.le_trans h.hits (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))

theorem Retained.T (h : Retained u R E W s t ys) (lt : t < s) :
    Retained u R E W s (t+1) (child u.answer true ys) := by
  refine ⟨child_valid h.valid _ _,budget_T h.valid h.budget,?_,double_step h.hits (hit_T u h.valid)⟩
  rw [Nat.pow_succ 128 t,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (total_T u h.valid))
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ]
  have pay := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0 < 128 by decide) lt)) h.hits
  rw [Nat.add_succ s t, Nat.pow_succ 2 (s+t),Nat.mul_comm (2^(s+t)),Nat.mul_assoc,Nat.two_mul]
  exact Nat.add_le_add pay h.total

theorem AfterS.retained (h : AfterS u E xs s t ys) (v : Valid R E xs) :
    Retained u R E (mass xs) s t ys := by
  induction h with
  | first => exact (retained_start u v).S
  | moreS _ _ _ ih => exact ih.S
  | moreT _ lt _ ih => exact ih.T lt

/-- At a first tie m = 2i the stronger factor 32⁻ⁱ holds. -/
theorem first_tie {i : Nat} (v : Valid R E xs) (h : AfterS u E xs i i ys) :
    0 < i ∧ i ≤ E ∧ 32^i * mass ys ≤ mass xs := by
  refine ⟨h.counts.1,h.counts.2.2.2,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := i+i) (by decide))
  rw [← Nat.mul_assoc,Nat.pow_add,← Nat.mul_pow,← Nat.mul_pow]
  have e : 2 * 2 * 32 = 128 := rfl
  rw [e, Nat.mul_pow 2 2, ← Nat.pow_add]
  exact (h.retained v).total

theorem tie_shrinks {i V : Nat} (h : 32^i*V ≤ W) : Shrunk (i+i) W V := by
  unfold Shrunk
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_pow,← Nat.mul_pow]
  calc
    (10*10)^i * V ≤ (9*9*32)^i * V :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = (9*9)^i * (32^i*V) := by rw [Nat.mul_pow (9*9) 32, Nat.mul_assoc]
    _ ≤ (9*9)^i * W := Nat.mul_le_mul_left _ h

/-- Stop on an initial T, the first tie, or the (E+1)st S. -/
inductive RepeatStop (u : Test) (E : Nat) (xs : Node) : Nat → Node → Prop where
  | firstT : RepeatStop u E xs 1 (child u.answer true xs)
  | tie {i : Nat} {ys : Node} : AfterS u E xs i i ys → RepeatStop u E xs (i+i) ys
  | cap {t : Nat} {ys : Node} : AfterS u E xs (E+1) t ys → RepeatStop u E xs (E+1+t) ys

/-- Every stopping history has the required quantitative dichotomy, including
E = 0. The test and its D belong to the initial node throughout. -/
theorem repeated_test (hR : 0 < R) (v : Valid R E xs)
    (half : mass xs ≤ 2 * divisorMass (common R xs) xs)
    (stop : RepeatStop (fixed R xs) E xs m ys) :
    1 ≤ m ∧ m ≤ 2*E+1 ∧ Valid R E ys ∧
      ((0 < common R xs ∧ common R xs ≤ R^8 ∧ AllDivide (common R xs) ys) ∨
        Shrunk m (mass xs) (mass ys)) := by
  cases stop with
  | firstT =>
    exact ⟨Nat.le_refl _,Nat.succ_pos _,child_valid v _ _,Or.inr (initial_T v half)⟩
  | tie h =>
    exact ⟨h.length.1,h.length.2,(h.retained v).valid,
      Or.inr (tie_shrinks (first_tie v h).2.2)⟩
  | cap h =>
    have hr := h.retained v
    exact ⟨h.length.1,h.length.2,hr.valid,Or.inl ⟨common_pos _ _,frequent_bound hR v,
      budget_leaf hr.valid hr.budget⟩⟩

end

section
variable {R E m s t : Nat} {u : Test} {xs ys : Node}

/-! ## Complete binary rounds for repeated tests

A pointwise estimate at a stop alone does not show that every branch
stops. The inductive predicate below requires both subtrees at each test.
-/

inductive Branches (u : Test) (P : Nat → Node → Prop) : Nat → Node → Prop where
  | stop {m : Nat} {ys : Node} : P m ys → Branches u P m ys
  | ask {m : Nat} {ys : Node} :
      Branches u P (m+1) (child u.answer false ys) →
      Branches u P (m+1) (child u.answer true ys) → Branches u P m ys

theorem Branches.map {P Q : Nat → Node → Prop} (h : Branches u P m ys)
    (f : ∀ {j z}, P j z → Q j z) : Branches u Q m ys := by
  induction h with
  | stop k => exact .stop (f k)
  | ask _ _ ihS ihT => exact .ask ihS ihT

private theorem finish_after_S (k : Nat) (h : AfterS u E xs s t ys)
    (budget : 2*E+1 ≤ s+t+k) : Branches u (RepeatStop u E xs) (s+t) ys := by
  induction k generalizing s t ys with
  | zero =>
    rcases Nat.eq_or_lt_of_le h.counts.2.1 with e | _
    · subst t; exact .stop (.tie h)
    rcases Nat.eq_or_lt_of_le h.counts.2.2.1 with e | lt
    · subst s; exact .stop (.cap h)
    have le := Nat.add_le_add (Nat.le_of_lt_succ lt) h.counts.2.2.2
    rw [← Nat.two_mul] at le
    exact (Nat.not_succ_le_self _ (Nat.le_trans budget le)).elim
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h.counts.2.1 with e | gap
    · subst t; exact .stop (.tie h)
    rcases Nat.eq_or_lt_of_le h.counts.2.2.1 with e | lt
    · subst s; exact .stop (.cap h)
    have cap := Nat.le_of_lt_succ lt
    have fit : 2*E+1 ≤ (s+t+1)+k := by
      rw [Nat.add_right_comm (s+t) 1]; exact budget
    apply Branches.ask
    · rw [Nat.add_right_comm s t 1]
      apply ih (h.moreS gap cap)
      rw [Nat.add_right_comm s 1]; exact fit
    · exact ih (s := s) (t := t+1) (h.moreT gap cap) fit

theorem complete_repetition (u : Test) (E : Nat) (xs : Node) :
    Branches u (RepeatStop u E xs) 0 xs := by
  apply Branches.ask
  · exact finish_after_S (s := 1) (t := 0) (2*E+1) .first (Nat.le_add_left _ _)
  · exact .stop .firstT

def GoodLabel (R D : Nat) (ys : Node) : Prop := 0 < D ∧ D ≤ R^8 ∧ AllDivide D ys

def Handoff (R E : Nat) (xs : Node) (m : Nat) (ys : Node) : Prop :=
  1 ≤ m ∧ m ≤ 2*E+1 ∧ Valid R E ys ∧
    (GoodLabel R (common R xs) ys ∨ Shrunk m (mass xs) (mass ys))

/-- Lemma 4.4 with a finite binary strategy and the exact first-tie rule. -/
theorem repeated_round (hR : 0 < R) (v : Valid R E xs)
    (half : mass xs ≤ 2 * divisorMass (common R xs) xs) :
    (fixed R xs).Legal R ∧
    Branches (fixed R xs) (fun m ys => RepeatStop (fixed R xs) E xs m ys ∧
      Handoff R E xs m ys) 0 xs :=
  ⟨full_legal _ _, (complete_repetition _ _ _).map
    (fun stop => ⟨stop,repeated_test hR v half stop⟩)⟩

end

section
open SWP.Sampling
variable {R E p : Nat} {xs : Node} {a : Nat → Nat} {ps : List Nat}

/-! ## Greedy split by rare prime powers (Theorem 4.1)

Sweep the legal primes from the end of the list. At the first crossing of
one eighth, the final increment has weight strictly below one eighth.
-/

private theorem union_step (a : Nat → Nat) (p : Nat) (ps : List Nat) (xs : Node) :
    measure (Test.mk a (p :: ps)).answer xs ≤
      measure (divides (threshold a p)) xs + measure (Test.mk a ps).answer xs := by
  apply Nat.le_trans _ (masked_or_le weight (fun x => divides (threshold a p) x.1)
    (fun x => (Test.mk a ps).answer x.1) xs)
  apply Nat.le_of_eq
  apply wsum_congr
  intro x _
  simp only [maskWeight, Test.answer, anyHit, List.any_cons]
  cases divides (threshold a p) x.1 <;> rfl

theorem greedy (leg : (Test.mk a ps).Legal R) (pos : 0 < mass xs)
    (rare : ∀ p ∈ ps, 8*measure (divides (threshold a p)) xs < mass xs)
    (cover : mass xs ≤ 8*measure (Test.mk a ps).answer xs) :
    ∃ bs, (Test.mk a bs).Legal R ∧
      mass xs ≤ 8*measure (Test.mk a bs).answer xs ∧
      8*measure (Test.mk a bs).answer xs < 2*mass xs := by
  induction ps with
  | nil =>
    have e : measure (Test.mk a []).answer xs = 0 := masked_false weight xs
    rw [e,Nat.mul_zero] at cover
    exact (Nat.not_lt_of_ge cover pos).elim
  | cons p ps ih =>
    rcases Nat.lt_or_ge (8*measure (Test.mk a ps).answer xs) (mass xs) with lt | ge
    · refine ⟨p :: ps,leg,cover,?_⟩
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (union_step a p ps xs))
      rw [Nat.mul_add,Nat.two_mul]
      exact Nat.add_lt_add (rare p (List.Mem.head _)) lt
    · have tail : (Test.mk a ps).Legal R := by
        refine ⟨?_,fun q hq => leg.2 q (List.Mem.tail p hq)⟩
        have nd : (p :: ps).Nodup := leg.1
        cases nd with
        | cons _ ht => exact ht
      exact ih tail (fun q hq => rare q (List.Mem.tail _ hq)) ge

theorem rare_split (v : Valid R E xs) (light : 2*divisorMass (common R xs) xs < mass xs) :
    ∃ u : Test, u.Legal R ∧ mass xs ≤ 8*measure u.answer xs ∧
      8*measure u.answer xs < 2*mass xs := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) light
  let u := fixed R xs
  let A := measure u.answer xs
  let B := divisorMass (common R xs) xs
  have part : A+B = mass xs := full_partition _ v
  have le : B ≤ A := by
    apply Nat.le_of_add_le_add_right (b := B)
    rw [part,← Nat.two_mul]
    exact Nat.le_of_lt light
  have cover : mass xs ≤ 8*A := by
    rw [← part]
    apply Nat.le_trans (Nat.add_le_add_left le A)
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have leg : u.Legal R := full_legal _ _
  obtain ⟨bs,hl,lo,hi⟩ := greedy (a := exponent R xs) (ps := u.selected) leg pos
    (fun p hp => next_rare (prime_mem.mp (leg.2 p hp).1).1 v pos) cover
  exact ⟨_,hl,lo,hi⟩

theorem split_shrinks {u : Test} (v : Valid R E xs)
    (lo : mass xs ≤ 8 * measure u.answer xs)
    (hi : 8*measure u.answer xs < 2*mass xs) (b : Bool) :
    Shrunk 1 (mass xs) (mass (child u.answer b xs)) := by
  apply shrink_step (child_bound v _ _)
  cases b with
  | true => exact Nat.le_trans (Nat.le_of_lt hi) (Nat.mul_le_mul_right _ (by decide))
  | false =>
    change 8*measure (compl u.answer) xs ≤ 7*mass xs
    apply Nat.le_of_add_le_add_left (a := 8*measure u.answer xs)
    rw [← Nat.mul_add,measure_partition,Nat.add_comm _ (7*mass xs)]
    have e : 8*mass xs = 7*mass xs + mass xs := Nat.succ_mul 7 _
    rw [e]
    exact Nat.add_le_add_left lo _

/-- A legal round is always available. The empty-node convention is
compatible with the same statement, though construction stops there. -/
theorem round_exists (hR : 0 < R) (v : Valid R E xs) :
    ∃ u : Test, u.Legal R ∧ Branches u (Handoff R E xs) 0 xs := by
  rcases Nat.lt_or_ge (2*divisorMass (common R xs) xs) (mass xs) with lt | half
  · obtain ⟨u,hu,lo,hi⟩ := rare_split v lt
    have stop : ∀ b, Handoff R E xs 1 (child u.answer b xs) :=
      fun b => ⟨Nat.le_refl _,Nat.succ_pos _,child_valid v _ _,Or.inr (split_shrinks v lo hi b)⟩
    exact ⟨u,hu,.ask (.stop (stop false)) (.stop (stop true))⟩
  · obtain ⟨hu,branches⟩ := repeated_round hR v half
    exact ⟨_,hu,branches.map (fun h => h.2)⟩

end

section
open SWP.Sampling
variable {N k m W V : Nat}

/-! ## Discrete depth accounting

The strict inequality 9^N W < 10^N is a certificate that fewer than N
tests can have elapsed at a nonempty restart. A round of m tests consumes
exactly m units of the certificate, regardless of the other branch.
-/

def Fits (N W : Nat) : Prop := 9^N * W < 10^N

theorem Fits.next (h : Fits N W) : Fits (N+1) W := by
  unfold Fits
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (9^N),Nat.mul_assoc,Nat.mul_comm (10^N)]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (show 0 < 9 by decide))
    (Nat.mul_le_mul_right _ (by decide))

theorem Fits.mono (h : Fits N W) (le : N ≤ m) : Fits m W := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.next

theorem Fits.positive (h : Fits N W) (hw : 0 < W) : 0 < N := by
  cases N with
  | zero =>
    change 1*W < 1 at h
    rw [Nat.one_mul] at h
    exact (Nat.not_lt_of_ge hw h).elim
  | succ _ => exact Nat.succ_pos _

theorem Fits.consume (h : Fits N W) (sh : Shrunk m W V) (hv : 0 < V) :
    ∃ d, N = m+d ∧ Fits d V ∧ 0 < d := by
  have lt : m < N := by
    rcases Nat.lt_or_ge m N with lt | ge
    · exact lt
    · have hm : 10^m ≤ 9^m*W :=
        Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
          (Nat.mul_le_mul_left _ hv)) sh
      exact (Nat.not_lt_of_ge hm (h.mono ge)).elim
  let d := N-m
  have eq : m+d = N := Nat.add_sub_of_le (Nat.le_of_lt lt)
  have next : Fits d V := by
    unfold Fits
    apply Nat.lt_of_mul_lt_mul_left (a := 10^m)
    calc
      10^m*(9^d*V) = 9^d*(10^m*V) := Nat.mul_left_comm _ _ _
      _ ≤ 9^d*(9^m*W) := Nat.mul_le_mul_left _ sh
      _ = 9^N*W := by rw [← Nat.mul_assoc,Nat.mul_comm (9^d),← Nat.pow_add,eq]
      _ < 10^N := h
      _ = 10^m * 10^d := by rw [← Nat.pow_add,eq]
  exact ⟨d,eq.symm,next,next.positive hv⟩

/-- Seven factors of 9/10 are enough to halve the weight. -/
theorem fits_dyadic (le : W ≤ 2^k) : Fits (7*k+1) W := by
  have h : 9^(7*k) * W ≤ 10^(7*k) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ le)
    rw [Nat.pow_mul,← Nat.mul_pow,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  unfold Fits
  rw [Nat.pow_succ 9,Nat.pow_succ 10,Nat.mul_comm (9^(7*k)),Nat.mul_assoc,
    Nat.mul_comm (10^(7*k))]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))

end

end SWP.Periods
