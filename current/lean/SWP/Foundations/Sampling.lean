import SWP.Foundations.Mathlib.FiniteSets

/-! # Weighted sampling on lists

List entries carry natural weights. A tuple has product weight, so the
weight of simultaneous failures factors. A union bound then supplies one
tuple meeting every requirement.
-/
namespace SWP.Sampling

variable {α β : Type}

def wsum (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + wsum w xs

theorem wsum_nil (w : α → Nat) : wsum w [] = 0 := rfl

theorem wsum_cons (w : α → Nat) (x : α) (xs : List α) :
    wsum w (x :: xs) = w x + wsum w xs := rfl

theorem wsum_eq (w : α → Nat) (xs : List α) : wsum w xs = (xs.map w).sum := by
  induction xs <;> simp_all [wsum]

theorem wsum_congr {u v : α → Nat} {xs : List α}
    (h : ∀ x, x ∈ xs → u x = v x) : wsum u xs = wsum v xs := by
  rw [wsum_eq, wsum_eq, List.map_congr_left h]

theorem wsum_append (w : α → Nat) (xs ys : List α) :
    wsum w (xs ++ ys) = wsum w xs + wsum w ys := by
  simp only [wsum_eq, List.map_append, List.sum_append]

theorem wsum_zero (xs : List α) : wsum (fun _ => 0) xs = 0 := by
  simp [wsum_eq]

theorem wsum_add (u v : α → Nat) (xs : List α) :
    wsum (fun x => u x + v x) xs = wsum u xs + wsum v xs := by
  simp only [wsum_eq, List.sum_map_add]

theorem wsum_le {u v : α → Nat} {xs : List α}
    (h : ∀ x, x ∈ xs → u x ≤ v x) : wsum u xs ≤ wsum v xs := by
  rw [wsum_eq, wsum_eq]
  exact List.sum_le_sum h

theorem wsum_const (c : Nat) (xs : List α) :
    wsum (fun _ => c) xs = c * xs.length := by
  simp [wsum_eq, List.map_const', Nat.mul_comm]

theorem wsum_mul_const_left (c : Nat) (v : α → Nat) (xs : List α) :
    wsum (fun x => c * v x) xs = c * wsum v xs := by
  simp only [wsum_eq, List.sum_map_mul_left]

theorem wsum_mul_const_right (v : α → Nat) (c : Nat) (xs : List α) :
    wsum (fun x => v x * c) xs = wsum v xs * c := by
  simp only [wsum_eq, List.sum_map_mul_right]

/-! ### Masked weights / event weights -/

def maskWeight (w : α → Nat) (p : α → Bool) (x : α) : Nat :=
  match p x with
  | true => w x
  | false => 0

def masked (w : α → Nat) (p : α → Bool) (xs : List α) : Nat :=
  wsum (maskWeight w p) xs

theorem masked_false (w : α → Nat) (xs : List α) :
    masked w (fun _ => false) xs = 0 := by
  exact wsum_zero xs

theorem masked_le_wsum (w : α → Nat) (p : α → Bool) (xs : List α) :
    masked w p xs ≤ wsum w xs := by
  apply wsum_le
  intro x _
  unfold maskWeight
  cases p x with
  | true => exact Nat.le_refl (w x)
  | false => exact Nat.zero_le (w x)

theorem maskWeight_or_le (w : α → Nat) (p q : α → Bool) (x : α) :
    maskWeight w (fun y => match p y with
      | true => true
      | false => q y) x ≤ maskWeight w p x + maskWeight w q x := by
  unfold maskWeight
  change (match (match p x with
      | true => true
      | false => q x) with
      | true => w x
      | false => 0) ≤
    (match p x with | true => w x | false => 0) +
      (match q x with | true => w x | false => 0)
  cases p x with
  | true =>
      exact Nat.le_add_right (w x)
        (match q x with | true => w x | false => 0)
  | false =>
      rw [Nat.zero_add]

theorem masked_or_le (w : α → Nat) (p q : α → Bool) (xs : List α) :
    masked w (fun x => match p x with
      | true => true
      | false => q x) xs ≤ masked w p xs + masked w q xs := by
  unfold masked
  rw [← wsum_add]
  apply wsum_le
  intro x _
  exact maskWeight_or_le w p q x

/-! ### List expansion and sample sequences -/

def expand (xs : List α) (f : α → List β) : List β :=
  match xs with
  | [] => []
  | x :: tail => f x ++ expand tail f

theorem mem_append_left {a : α} {s : List α} (h : a ∈ s) (t : List α) : a ∈ s ++ t :=
  List.mem_append_left t h

theorem mem_append_right {a : α} {t : List α} (s : List α) (h : a ∈ t) : a ∈ s ++ t :=
  List.mem_append_right s h

theorem expand_eq (xs : List α) (f : α → List β) : expand xs f = xs.flatMap f := by
  induction xs <;> simp_all [expand]

theorem mem_expand_intro {a : α} {xs : List α} {f : α → List β} {y : β}
    (ha : a ∈ xs) (hy : y ∈ f a) : y ∈ expand xs f := by
  rw [expand_eq]
  exact List.mem_flatMap.mpr ⟨a, ha, hy⟩

theorem mem_expand_elim {xs : List α} {f : α → List β} {y : β}
    (h : y ∈ expand xs f) : ∃ a, a ∈ xs ∧ y ∈ f a := by
  rwa [expand_eq, List.mem_flatMap] at h

theorem wsum_expand (w : β → Nat) (xs : List α) (f : α → List β) :
    wsum w (expand xs f) = wsum (fun x => wsum w (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [expand, wsum_append, ih, wsum_cons]

theorem masked_expand (w : β → Nat) (p : β → Bool) (xs : List α)
    (f : α → List β) :
    masked w p (expand xs f) = wsum (fun x => masked w p (f x)) xs := by
  unfold masked
  exact wsum_expand _ xs f

def seqs (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => expand (seqs xs n) (fun v => expand xs (fun a => [a :: v]))

theorem seqs_succ (xs : List α) (n : Nat) :
    seqs xs (n+1) = expand (seqs xs n) (fun v => expand xs (fun a => [a :: v])) := rfl

theorem seqs_mem_inv {xs : List α} {n : Nat} {u : List α}
    (h : u ∈ seqs xs n) : u.length = n ∧ ∀ a, a ∈ u → a ∈ xs := by
  induction n generalizing u with
  | zero =>
      have hu : u = [] := by
        cases h with
        | head => rfl
        | tail _ h' => cases h'
      subst hu
      exact ⟨rfl, fun a ha => by cases ha⟩
  | succ n ih =>
      rw [seqs_succ] at h
      obtain ⟨v, hv, hu⟩ := mem_expand_elim h
      obtain ⟨a, ha, hau⟩ := mem_expand_elim hu
      have heq : u = a :: v := by
        cases hau with
        | head => rfl
        | tail _ h' => cases h'
      subst heq
      obtain ⟨hlen, hmem⟩ := ih hv
      constructor
      · change v.length + 1 = n + 1
        rw [hlen]
      · intro b hb
        cases hb with
        | head => exact ha
        | tail _ hbv => exact hmem b hbv

def tupleWeight (w : α → Nat) : List α → Nat
  | [] => 1
  | a :: rest => w a * tupleWeight w rest

theorem tupleWeight_cons (w : α → Nat) (a : α) (rest : List α) :
    tupleWeight w (a :: rest) = w a * tupleWeight w rest := rfl

theorem wsum_tupleWeight_seqs (w : α → Nat) (xs : List α) (n : Nat) :
    wsum (tupleWeight w) (seqs xs n) = (wsum w xs) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seqs_succ, wsum_expand, wsum_cons, wsum_nil, Nat.add_zero, tupleWeight_cons]
    simp only [wsum_mul_const_right, wsum_mul_const_left, ih, Nat.pow_succ']

/-! ### Failure predicates and failure weights -/

def notBool : Bool → Bool
  | true => false
  | false => true

def allFail (p : α → Bool) : List α → Bool
  | [] => true
  | a :: rest =>
      match p a with
      | true => false
      | false => allFail p rest

theorem allFail_cons (p : α → Bool) (a : α) (rest : List α) :
    allFail p (a :: rest) = match p a with
      | true => false
      | false => allFail p rest := rfl

def failureWeight (w : α → Nat) (xs : List α) (p : α → Bool) : Nat :=
  masked w (fun a => notBool (p a)) xs

theorem failureWeight_partition (w : α → Nat) (xs : List α) (p : α → Bool) :
    masked w p xs + failureWeight w xs p = wsum w xs := by
  unfold failureWeight masked
  rw [← wsum_add]
  apply wsum_congr
  intro x _
  cases hx : p x <;> simp [maskWeight, hx, notBool]

/-- Restricting to failures commutes with taking products. -/
theorem productFailureWeight (w : α → Nat) (xs : List α) (p : α → Bool) (n : Nat) :
    masked (tupleWeight w) (allFail p) (seqs xs n) = (failureWeight w xs p) ^ n := by
  unfold failureWeight masked
  rw [← wsum_tupleWeight_seqs]
  apply wsum_congr
  intro u _
  suffices ∀ v : List α, maskWeight (tupleWeight w) (allFail p) v =
      tupleWeight (maskWeight w (fun a => notBool (p a))) v from this u
  intro v
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [tupleWeight_cons, ← ih]
    cases hx : p x <;> cases hv : allFail p v <;>
      simp [maskWeight,tupleWeight,allFail,hx,hv,notBool]

def anyFailReq (reqs : List (α → Bool)) (u : List α) : Bool :=
  match reqs with
  | [] => false
  | r :: rs =>
      match allFail r u with
      | true => true
      | false => anyFailReq rs u

theorem masked_or_fail_req_le (w : List α → Nat) (r : α → Bool)
    (rs : List (α → Bool)) (us : List (List α)) :
    masked w (fun u => anyFailReq (r :: rs) u) us ≤
      masked w (fun u => allFail r u) us +
      masked w (fun u => anyFailReq rs u) us := by
  have hor := masked_or_le w (fun u => allFail r u) (fun u => anyFailReq rs u) us
  exact hor

theorem masked_union_le (w : List α → Nat) (reqs : List (α → Bool))
    (us : List (List α)) :
    masked w (fun u => anyFailReq reqs u) us ≤
      wsum (fun r => masked w (fun u => allFail r u) us) reqs := by
  induction reqs with
  | nil =>
      change masked w (fun _ => false) us ≤ 0
      rw [masked_false]
  | cons r rs ih =>
      have hstep := masked_or_fail_req_le w r rs us
      have htail := ih
      have hsum := Nat.add_le_add_left htail (masked w (fun u => allFail r u) us)
      exact Nat.le_trans hstep hsum

/-! ### Extracting a good tuple from strict weight inequalities -/

theorem exists_false_of_masked_lt_wsum (w : β → Nat) (p : β → Bool) (xs : List β)
    (h : masked w p xs < wsum w xs) :
    ∃ x, x ∈ xs ∧ p x = false ∧ 0 < w x := by
  induction xs with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons x xs ih =>
      change (match p x with | true => w x | false => 0) + masked w p xs
        < w x + wsum w xs at h
      cases hp : p x with
      | true =>
          rw [hp] at h
          have hrest : masked w p xs < wsum w xs := Nat.lt_of_add_lt_add_left h
          obtain ⟨y, hy, hpy, hwy⟩ := ih hrest
          exact ⟨y, List.Mem.tail x hy, hpy, hwy⟩
      | false =>
          rw [hp] at h
          rw [Nat.zero_add] at h
          cases Nat.eq_zero_or_pos (w x) with
          | inl hzero =>
              rw [hzero, Nat.zero_add] at h
              obtain ⟨y, hy, hpy, hwy⟩ := ih h
              exact ⟨y, List.Mem.tail x hy, hpy, hwy⟩
          | inr hpos =>
              exact ⟨x, List.Mem.head xs, hp, hpos⟩

theorem exists_true_of_allFail_false (p : α → Bool) (u : List α)
    (h : allFail p u = false) : ∃ a, a ∈ u ∧ p a = true := by
  induction u with
  | nil => cases h
  | cons a rest ih =>
      rw [allFail_cons] at h
      cases hp : p a with
      | true => exact ⟨a, List.Mem.head rest, hp⟩
      | false =>
          rw [hp] at h
          obtain ⟨b, hb, hpb⟩ := ih h
          exact ⟨b, List.Mem.tail a hb, hpb⟩

theorem exists_true_of_anyFailReq_false (reqs : List (α → Bool)) (u : List α)
    (h : anyFailReq reqs u = false) :
    ∀ r, r ∈ reqs → ∃ a, a ∈ u ∧ r a = true := by
  induction reqs with
  | nil =>
      intro r hr
      cases hr
  | cons q qs ih =>
      rw [anyFailReq] at h
      cases hq : allFail q u with
      | true =>
          rw [hq] at h
          cases h
      | false =>
          rw [hq] at h
          intro r hr
          cases hr with
          | head => exact exists_true_of_allFail_false q u hq
          | tail _ hrq => exact ih h r hrq

/-! ### Scaled `1/D` success-probability corollary -/

theorem failure_mul_le_pred (D G F W : Nat) (_hD : 0 < D)
    (hpart : G + F = W) (hsucc : W ≤ D * G) :
    D * F ≤ (D - 1) * W := by
  have hs := Nat.add_le_add_left hsucc (D * F)
  rw [Nat.add_comm (D*F) (D*G), ← Nat.mul_add, hpart] at hs
  rw [Nat.sub_mul, Nat.one_mul]
  exact Nat.le_sub_of_add_le hs

end SWP.Sampling
