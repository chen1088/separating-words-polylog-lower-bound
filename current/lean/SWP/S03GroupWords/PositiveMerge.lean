import SWP.S03GroupWords.Walk.CoreCut

/-! # Positive expansion and exact padding (Lemma 3.32)

All choices of letters, expansions and padding multiplicities precede
evaluation. Degree zero compares the two sign counts across the alphabet.
-/

namespace SWP.WordMerge

section
open SWP.PositiveWalk SWP.Probability
open SWP (word_eval_append)
variable {a n : Nat}

abbrev Candidate (a : Nat) := Fin a → PositiveWord a

def Succeeds (G : FinGroup n) (S : Fin a → Fin n) (P : Candidate a) : Prop :=
  ∀ y, G.mul (S y) (evalPositive G S (P y)) = G.one

def expand (P : Candidate a) : SignedWord a → PositiveWord a
  | [] => []
  | (i,true) :: w => i :: expand P w
  | (i,false) :: w => P i ++ expand P w

theorem eval_expand (G : FinGroup n) (S : Fin a → Fin n) (P : Candidate a)
    (hp : Succeeds G S P) (w : SignedWord a) :
    evalPositive G S (expand P w) = evalWord G S w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    cases b with
    | true => exact congrArg (G.mul (S i)) ih
    | false =>
      change evalPositive G S (P i ++ expand P w) = G.mul (G.inv (S i)) (evalWord G S w)
      rw [word_eval_append, ih, inv_eq_of_mul_eq_one G (hp i)]

def signCount (b : Bool) : SignedWord a → Nat
  | [] => 0
  | l :: w => if l.2 = b then signCount b w + 1 else signCount b w

def DegreeZero (w : SignedWord a) : Prop := signCount true w = signCount false w

theorem expand_length (P : Candidate a) (u : Nat) (hp : ∀ i, (P i).length = u)
    (w : SignedWord a) :
    (expand P w).length = signCount true w + u * signCount false w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    cases b with
    | true =>
      change (expand P w).length + 1 = (signCount true w + 1) + u * signCount false w
      rw [ih, Nat.add_right_comm]
    | false =>
      change (P i ++ expand P w).length = signCount true w + u * (signCount false w + 1)
      rw [List.length_append, hp, ih, Nat.mul_succ, Nat.add_comm u, Nat.add_assoc]

theorem degree_zero_dvd (P : Candidate a) (u : Nat) (hp : ∀ i, (P i).length = u)
    (v : SignedWord a) (hv : DegreeZero v) : u+1 ∣ (expand P v).length := by
  refine ⟨signCount false v, ?_⟩
  unfold DegreeZero at hv
  rw [expand_length P u hp, hv, Nat.succ_mul, Nat.add_comm]

/-- The upper bound also works for a candidate with nonuniform lengths. -/
theorem expand_length_le (P : Candidate a) (u : Nat) (hp : ∀ i, (P i).length ≤ u)
    (w : SignedWord a) : (expand P w).length ≤ w.length * (u+1) := by
  induction w with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl _
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    rw [List.length_cons, Nat.succ_mul]
    cases b with
    | true => exact Nat.add_le_add ih (Nat.succ_pos u)
    | false =>
      change (P i ++ expand P w).length ≤ _
      rw [List.length_append, Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_succ_of_le (hp i))

private theorem residue (u d : Nat) :
    ∃ t q : Nat, t ≤ u ∧ d = t + (u+1)*q := by
  induction d with
  | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
  | succ d ih =>
    obtain ⟨t,q,ht,rfl⟩ := ih
    cases Nat.eq_or_lt_of_le ht with
    | inl h =>
      subst t
      refine ⟨0,q+1,Nat.zero_le _,?_⟩
      rw [Nat.zero_add, Nat.mul_succ, Nat.add_comm u ((u+1)*q), Nat.add_assoc]
    | inr h =>
      exact ⟨t+1,q,h,(Nat.succ_add t _).symm⟩

/-- A length congruent to one fills every residue with at most u copies. -/
theorem padding_counts {u l d : Nat} (hl : u+1 ∣ l) (hd : u * (1+l) ≤ d) :
    ∃ t j : Nat, t ≤ u ∧ d = t * (1+l) + j * (u+1) := by
  obtain ⟨k,rfl⟩ := hl
  obtain ⟨t,q,ht,e⟩ := residue u d
  have et : t * (1+(u+1)*k) = t + (u+1)*(t*k) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have h := Nat.le_trans (Nat.mul_le_mul_right _ ht) hd
  rw [et, e] at h
  have hq := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (Nat.succ_pos u)
  obtain ⟨j, hj⟩ := SWP.gap hq
  refine ⟨t,j,ht,?_⟩
  rw [et, Nat.mul_comm j, Nat.add_assoc, ← Nat.mul_add, hj, e]

def copies (w : PositiveWord a) : Nat → PositiveWord a
  | 0 => []
  | j+1 => copies w j ++ w

theorem copies_length (w : PositiveWord a) (j : Nat) :
    (copies w j).length = j * w.length := by
  induction j with
  | zero => exact (Nat.zero_mul _).symm
  | succ j ih => rw [copies, List.length_append, ih, Nat.succ_mul]

theorem copies_one (G : FinGroup n) (S : Fin a → Fin n)
    (w : PositiveWord a) (hw : evalPositive G S w = G.one) (j : Nat) :
    evalPositive G S (copies w j) = G.one := by
  induction j with
  | zero => rfl
  | succ j ih => rw [copies, word_eval_append, ih, G.one_mul, hw]

/-- One spelling for all assignments of every order satisfying the padding data.
Both neutral words use the fixed letter i. No positivity of u is required. -/
theorem exact_length (P : Candidate a) (u : Nat) (hp : ∀ y, (P y).length = u)
    (i : Fin a) (v : SignedWord a) (hv : DegreeZero v) (w : SignedWord a)
    (L : Nat) (hL : (expand P w).length + u * (1+(expand P v).length) ≤ L) :
    ∃ z : PositiveWord a, z.length = L ∧
      ∀ (n : Nat) (G : FinGroup n) (S : Fin a → Fin n), Succeeds G S P →
        evalWord G S v = G.inv (S i) → evalPositive G S z = evalWord G S w := by
  obtain ⟨d, hd⟩ := SWP.gap (Nat.le_trans (Nat.le_add_right _ _) hL)
  rw [← hd] at hL
  obtain ⟨t,j,_,he⟩ := padding_counts (degree_zero_dvd P u hp v hv)
    (Nat.le_of_add_le_add_left hL)
  refine ⟨expand P w ++ (copies (i :: expand P v) t ++ copies (i :: P i) j), ?_, ?_⟩
  · rw [List.length_append, List.length_append, copies_length, copies_length,
      List.length_cons, List.length_cons, hp, Nat.add_comm (expand P v).length 1, ← he, hd]
  · intro n G S hP hV
    have h : evalPositive G S (i :: expand P v) = G.one := by
      change G.mul (S i) (evalPositive G S (expand P v)) = _
      rw [eval_expand G S P hP, hV, G.mul_inv]
    rw [word_eval_append, word_eval_append, copies_one G S _ h,
      copies_one G S (i :: P i) (hP i), G.one_mul, G.mul_one, eval_expand G S P hP]

end

section
open SWP.PositiveWalk
open SWP (word_eval_append)
variable {a n : Nat}

/-! ## Merging inverse candidates (Lemma 3.29)

A coefficient list consists of a head and a possibly empty tail, so the
mixed law has positive length. The successful side supplies the law,
and the other side only has to respect equality of slot values.
-/

abbrev Coefficients (a : Nat) := SignedWord a × List (SignedWord a)

def arity (C : Coefficients a) := C.2.length + 1

/-- Right-associated product of pairs x Cᵢ. -/
def product (G : FinGroup n) (f : SignedWord a → Fin n) (x : Fin n) :
    List (SignedWord a) → Fin n
  | [] => G.one
  | c :: cs => G.mul x (G.mul (f c) (product G f x cs))

/-- Only the product equation of the mixed identity is used. In particular
the proof works without requiring the last coefficient to be the identity. -/
def Mixed (G : FinGroup n) (S : Fin a → Fin n) (C : Coefficients a) : Prop :=
  ∀ x, product G (evalWord G S) x (C.1 :: C.2) = G.one

def slots (P : Candidate a) (z : PositiveWord a) : List (SignedWord a) → PositiveWord a
  | [] => []
  | c :: cs => z ++ (expand P c ++ slots P z cs)

def template (C : Coefficients a) (P : Candidate a) (z : PositiveWord a) : PositiveWord a :=
  expand P C.1 ++ slots P z C.2

def merge (A B : Coefficients a) (P Q : Candidate a) (z : PositiveWord a) : PositiveWord a :=
  template A P (template B Q z ++ z) ++ template B Q (z ++ template A P [])

def merged (A B : Coefficients a) (P Q : Candidate a) : Candidate a :=
  fun i => merge A B P Q [i]

private theorem eval_slots (G : FinGroup n) (S : Fin a → Fin n) (P : Candidate a)
    (z : PositiveWord a) (cs : List (SignedWord a)) :
    evalPositive G S (slots P z cs) =
      product G (fun c => evalPositive G S (expand P c)) (evalPositive G S z) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [slots, word_eval_append, word_eval_append, ih, product]

theorem template_congr (G : FinGroup n) (S : Fin a → Fin n) (C : Coefficients a)
    (P : Candidate a) {z t : PositiveWord a} (h : evalPositive G S z = evalPositive G S t) :
    evalPositive G S (template C P z) = evalPositive G S (template C P t) := by
  unfold template
  rw [word_eval_append, word_eval_append, eval_slots, eval_slots, h]

private theorem expand_product (G : FinGroup n) (S : Fin a → Fin n)
    (P : Candidate a) (hp : Succeeds G S P) (x : Fin n) (cs : List (SignedWord a)) :
    product G (fun c => evalPositive G S (expand P c)) x cs =
      product G (evalWord G S) x cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [product, product, eval_expand G S P hp, ih]

theorem template_inv (G : FinGroup n) (S : Fin a → Fin n) (C : Coefficients a)
    (P : Candidate a) (hc : Mixed G S C) (hp : Succeeds G S P) (z : PositiveWord a) :
    evalPositive G S (template C P z) = G.inv (evalPositive G S z) := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [template, word_eval_append, eval_slots, eval_expand G S P hp, expand_product G S P hp]
  exact hc _

/-- The merged template inverts an arbitrary product, including the empty
word, on the union of the two success sets. -/
theorem merge_inv (G : FinGroup n) (S : Fin a → Fin n) (A B : Coefficients a)
    (P Q : Candidate a) (z : PositiveWord a)
    (h : (Mixed G S A ∧ Succeeds G S P) ∨ (Mixed G S B ∧ Succeeds G S Q)) :
    evalPositive G S (merge A B P Q z) = G.inv (evalPositive G S z) := by
  rw [merge, word_eval_append]
  rcases h with ⟨ha,hp⟩ | ⟨hb,hq⟩
  · have e : evalPositive G S (z ++ template A P []) = evalPositive G S z := by
      rw [word_eval_append, template_inv G S A P ha hp, evalPositive, inv_one, G.mul_one]
    rw [template_congr G S B Q e, template_inv G S A P ha hp,
      word_eval_append, inv_mul_rev, G.mul_assoc, G.inv_mul, G.mul_one]
  · have e : evalPositive G S (template B Q z ++ z) = evalPositive G S [] := by
      rw [word_eval_append, template_inv G S B Q hb hq, G.inv_mul, evalPositive]
    rw [template_congr G S A P e, template_inv G S B Q hb hq,
      word_eval_append, inv_mul_rev, ← G.mul_assoc, G.mul_inv, G.one_mul]

theorem merge_succeeds (G : FinGroup n) (S : Fin a → Fin n) (A B : Coefficients a)
    (P Q : Candidate a) (hA : Mixed G S A) (hB : Mixed G S B)
    (h : Succeeds G S P ∨ Succeeds G S Q) : Succeeds G S (merged A B P Q) := by
  intro i
  have ok := h.elim (fun hp => Or.inl (And.intro hA hp)) (fun hq => Or.inr (And.intro hB hq))
  unfold merged
  rw [merge_inv G S A B P Q _ ok, evalPositive, evalPositive, G.mul_one, G.mul_inv]

end

section
open SWP.PositiveWalk SWP.Probability
variable {a : Nat} {R : Type} [Zero R] [Add R]

/-! ## Exact weight of a merge (Lemma 3.30)

Only commutative addition is needed. This permits any nonnegative weights
and also vector weights, such as separate counts for every letter.
-/

class WeightLaws (R : Type) [Zero R] [Add R] : Prop where
  zero_add : ∀ x : R, 0 + x = x
  comm : ∀ x y : R, x + y = y + x
  assoc : ∀ x y z : R, x + y + z = x + (y + z)

instance : WeightLaws Nat := ⟨Nat.zero_add, Nat.add_comm, Nat.add_assoc⟩

def weight {X : Type} (f : X → R) : List X → R
  | [] => 0
  | i :: w => f i + weight f w

def scale : Nat → R → R
  | 0, _ => 0
  | k+1, x => scale k x + x

def coefficientWeight (f : Fin a → R) (A : Coefficients a) (P : Candidate a) :=
  weight (fun c => weight f (expand P c)) (A.1 :: A.2)

variable [WeightLaws R]
open WeightLaws

private theorem add_zero_w (x : R) : x + 0 = x := by rw [WeightLaws.comm, WeightLaws.zero_add]

private theorem add_swap_w (x y z t : R) : (x+y)+(z+t) = (x+z)+(y+t) := by
  rw [assoc, ← assoc y, comm y z, assoc z y t, ← assoc]

private theorem scale_zero (k : Nat) : scale k (0 : R) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scale, ih, WeightLaws.zero_add]

private theorem scale_add (k : Nat) (x y : R) :
    scale k (x+y) = scale k x + scale k y := by
  induction k with
  | zero => rw [scale, scale, scale, WeightLaws.zero_add]
  | succ k ih => rw [scale, ih, scale.eq_2 x k, scale.eq_2 y k, add_swap_w]

private theorem scale_sum (k j : Nat) (x : R) :
    scale (k+j) x = scale k x + scale j x := by
  induction j with
  | zero => rw [Nat.add_zero, scale.eq_1, add_zero_w]
  | succ j ih => rw [Nat.add_succ, scale, ih, scale.eq_2 x j, assoc]

private theorem scale_mul (k j : Nat) (x : R) : scale (k*j) x = scale k (scale j x) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [Nat.succ_mul, scale_sum, ih, scale.eq_2 _ k]

theorem weight_append {X : Type} (f : X → R) (x y : List X) :
    weight f (x ++ y) = weight f x + weight f y := by
  induction x with
  | nil => exact (WeightLaws.zero_add _).symm
  | cons i x ih =>
    change f i + weight f (x ++ y) = (f i + weight f x) + weight f y
    rw [ih, assoc]

private theorem slots_weight (f : Fin a → R) (P : Candidate a) (z : PositiveWord a)
    (cs : List (SignedWord a)) :
    weight f (slots P z cs) = weight (fun c => weight f (expand P c)) cs +
      scale cs.length (weight f z) := by
  induction cs with
  | nil => exact (WeightLaws.zero_add _).symm
  | cons c cs ih =>
    rw [slots, weight_append, weight_append, ih, weight.eq_2 _ c cs,
      List.length_cons, scale, ← assoc (weight f (expand P c)), comm (weight f z), assoc]

theorem template_weight (f : Fin a → R) (A : Coefficients a) (P : Candidate a)
    (z : PositiveWord a) :
    weight f (template A P z) =
      coefficientWeight f A P + scale A.2.length (weight f z) := by
  rw [template, weight_append, slots_weight, ← assoc]
  rfl

private theorem square_pred (k : Nat) : (k+1)^2 - 1 = k*(k+2) := by
  apply Nat.sub_eq_of_eq_add
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.succ_mul,
    Nat.mul_succ k (k+1), Nat.add_assoc]

private theorem count_slots (α β z : R) (k : Nat) :
    (α + scale k ((β + scale k z) + z)) + (β + scale k (z + (α + scale k 0))) =
      scale (k+1) (α + β) + scale ((k+1)^2 - 1) z := by
  rw [scale_zero, add_zero_w, add_swap_w, ← scale_add,
    assoc β, comm z α, add_swap_w β, comm β α, ← scale.eq_2 z k,
    ← scale.eq_2 z (k+1), scale_add, ← assoc, comm (α+β), square_pred, scale_mul]
  rfl

/-- The argument word can have any length. The result includes the cost
of every copy, even through the nested templates. -/
theorem merge_weight (f : Fin a → R) (A B : Coefficients a) (P Q : Candidate a)
    (z : PositiveWord a) (h : arity A = arity B) :
    weight f (merge A B P Q z) =
      scale (arity A) (coefficientWeight f A P + coefficientWeight f B Q) +
      scale ((arity A)^2 - 1) (weight f z) := by
  have e : A.2.length = B.2.length := Nat.succ.inj h
  rw [merge, weight_append, template_weight, template_weight, weight_append, weight_append,
    template_weight, template_weight, weight_nil_aux, ← e]
  exact count_slots _ _ _ _
where
  weight_nil_aux : weight f [] = 0 := rfl

theorem nat_scale (k x : Nat) : scale k x = k*x := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih => rw [scale, ih, Nat.succ_mul]

theorem merge_weight_nat (f : Fin a → Nat) (A B : Coefficients a) (P Q : Candidate a)
    (z : PositiveWord a) (h : arity A = arity B) :
    weight f (merge A B P Q z) =
      arity A * (coefficientWeight f A P + coefficientWeight f B Q) +
      ((arity A)^2 - 1) * weight f z := by
  rw [merge_weight f A B P Q z h, nat_scale, nat_scale]

end

section
open SWP.PositiveWalk SWP.Probability
variable {a : Nat}

/-! ## Length and occurrence counts for the positive merge (Corollary 3.31)

The weight identity is exact before applying any upper bound. The
coefficient bounds and the candidate bounds are purely syntactic.
-/

def ShortCoefficients (C : Coefficients a) (s : Nat) : Prop :=
  ∀ c ∈ C.1 :: C.2, c.length ≤ s

theorem weight_one (w : PositiveWord a) : weight (fun _ => 1 : Fin a → Nat) w = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weight, ih, Nat.add_comm, List.length_cons]

private theorem weight_le {X : Type} (f : X → Nat) (xs : List X) (m : Nat)
    (h : ∀ x ∈ xs, f x ≤ m) : weight f xs ≤ xs.length * m := by
  induction xs with
  | nil => rw [weight, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
    rw [weight, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.Mem.tail _ hy)) (h x (List.Mem.head _))

theorem coefficient_length_le (A : Coefficients a) (P : Candidate a) {s u : Nat}
    (hA : ShortCoefficients A s) (hp : ∀ i, (P i).length ≤ u) :
    coefficientWeight (fun _ => 1 : Fin a → Nat) A P ≤ arity A * (s * (u+1)) := by
  apply weight_le _ (A.1 :: A.2)
  intro c hc
  rw [weight_one]
  exact Nat.le_trans (expand_length_le P u hp c) (Nat.mul_le_mul_right _ (hA c hc))

private theorem length_arithmetic (b s u : Nat) :
    b * (b * (s * (u+1)) + b * (s * (u+1))) + (b^2-1) ≤ 2 * b^2 * (s+1) * (u+1) := by
  have he : b^2 = b*b := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h : 1 ≤ 2 * (u+1) := Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos u)
  calc
    _ ≤ b * (b * (s * (u+1)) + b * (s * (u+1))) + b^2 :=
      Nat.add_le_add_left (Nat.sub_le _ _) _
    _ = b^2 * (2 * (s * (u+1)) + 1) := by
      rw [Nat.mul_add (b^2), Nat.mul_one, ← Nat.two_mul, Nat.mul_left_comm b 2,
        ← Nat.mul_assoc b b, ← he, Nat.mul_left_comm 2]
    _ ≤ b^2 * (2 * (s * (u+1)) + 2 * (u+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
    _ = _ := by
      rw [← Nat.mul_add, ← Nat.succ_mul, Nat.mul_left_comm _ 2,
        ← Nat.mul_assoc 2, ← Nat.mul_assoc]

/-- Unit weights give the explicit absolute constant 2 in Corollary 3.31. -/
theorem merge_length (A B : Coefficients a) (P Q : Candidate a)
    {s u : Nat} (hb : arity A = arity B) (hA : ShortCoefficients A s)
    (hB : ShortCoefficients B s) (hp : ∀ i, (P i).length ≤ u)
    (hq : ∀ i, (Q i).length ≤ u) (i : Fin a) :
    (merged A B P Q i).length ≤ 2 * (arity A)^2 * (s+1) * (u+1) := by
  have ha := coefficient_length_le A P hA hp
  have hβ := coefficient_length_le B Q hB hq
  rw [← hb] at hβ
  rw [← weight_one, merged, merge_weight_nat _ A B P Q _ hb, weight_one]
  change _ + _ * 1 ≤ _
  rw [Nat.mul_one]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add ha hβ)) _)
    (length_arithmetic _ _ _)

/-- An indicator weight records each individual letter multiplicity. -/
def count (i : Fin a) (w : PositiveWord a) := weight (fun j => if j = i then 1 else 0) w

end

end SWP.WordMerge
