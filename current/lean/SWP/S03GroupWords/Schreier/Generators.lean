import SWP.Foundations.Iteration
import SWP.Foundations.Sampling
import SWP.S02Identities.FiniteTables
import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Word lengths for Schreier generators -/

namespace SWP.CosetWords

section

open SWP.PositiveWalk SWP.Probability
variable {n r a m : Nat}

def SignedGenerates (G : FinGroup n) (S : Fin a → Fin n) : Prop :=
  ∀ g, ∃ w : SignedWord a, evalWord G S w = g

def cost (ω : Fin a → Nat) : SignedWord a → Nat
  | [] => 0
  | l :: w => ω l.1 + cost ω w

def flipSign (l : SignedLetter a) : SignedLetter a := (l.1, !l.2)

def inverse : SignedWord a → SignedWord a
  | [] => []
  | l :: w => inverse w ++ [flipSign l]

theorem eval_append (G : FinGroup n) (S : Fin a → Fin n) (v w : SignedWord a) :
    evalWord G S (v ++ w) = G.mul (evalWord G S v) (evalWord G S w) := by
  induction v with
  | nil => exact (G.one_mul _).symm
  | cons l v ih =>
    change G.mul (evalLetter G S l) (evalWord G S (v ++ w)) =
      G.mul (G.mul (evalLetter G S l) (evalWord G S v)) (evalWord G S w)
    rw [ih, G.mul_assoc]

theorem eval_single (G : FinGroup n) (S : Fin a → Fin n) (l : SignedLetter a) :
    evalWord G S [l] = evalLetter G S l := G.mul_one _

theorem eval_flip (G : FinGroup n) (S : Fin a → Fin n) (l : SignedLetter a) :
    evalLetter G S (flipSign l) = G.inv (evalLetter G S l) := by
  obtain ⟨i,b⟩ := l
  cases b with
  | false => exact (inv_inv G _).symm
  | true => rfl

theorem eval_inverse (G : FinGroup n) (S : Fin a → Fin n) (w : SignedWord a) :
    evalWord G S (inverse w) = G.inv (evalWord G S w) := by
  induction w with
  | nil => exact (inv_one G).symm
  | cons l w ih =>
    rw [inverse, eval_append, ih, eval_single, eval_flip, evalWord_cons, inv_mul_rev]

theorem cost_append (ω : Fin a → Nat) (v w : SignedWord a) :
    cost ω (v ++ w) = cost ω v + cost ω w := by
  induction v with
  | nil => exact (Nat.zero_add _).symm
  | cons l v ih =>
    change ω l.1 + cost ω (v ++ w) = ω l.1 + cost ω v + cost ω w
    rw [ih, Nat.add_assoc]

theorem cost_inverse (ω : Fin a → Nat) (w : SignedWord a) :
    cost ω (inverse w) = cost ω w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [inverse, cost_append, ih, Nat.add_comm]
    rfl

theorem cost_unit (w : SignedWord a) : cost (fun _ => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [cost, ih, List.length_cons, Nat.add_comm]

theorem inverse_length (w : SignedWord a) : (inverse w).length = w.length := by
  rw [← cost_unit, cost_inverse, cost_unit]

/-- Lifts from a new signed alphabet retain the sign of each occurrence. -/
def lift (D : Fin m → SignedWord a) : SignedWord m → SignedWord a
  | [] => []
  | (i,true) :: w => D i ++ lift D w
  | (i,false) :: w => inverse (D i) ++ lift D w

theorem lift_eval (G : FinGroup n) (S : Fin a → Fin n)
    (D : Fin m → SignedWord a) (w : SignedWord m) :
    evalWord G S (lift D w) = evalWord G (fun i => evalWord G S (D i)) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    cases b with
    | true => rw [lift, eval_append, ih]; rfl
    | false => rw [lift, eval_append, eval_inverse, ih]; rfl

theorem lift_length (D : Fin m → SignedWord a) {b : Nat} (hb : ∀ i, (D i).length ≤ b)
    (w : SignedWord m) : (lift D w).length ≤ w.length * b := by
  induction w with
  | nil => exact Nat.le_of_eq (Nat.zero_mul b).symm
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    cases s with
    | true => rw [lift, List.length_append]; exact Nat.add_le_add (hb i) ih
    | false =>
      rw [lift, List.length_append, inverse_length]
      exact Nat.add_le_add (hb i) ih

/-- A code for the right cosets. Unused labels are harmless, so r may
also be an upper bound for the index. -/
def RightCosets (G : FinGroup n) (H : Fin n → Prop) (c : Fin n → Fin r) : Prop :=
  ∀ x y, c x = c y ↔ H (G.mul x (G.inv y))

theorem RightCosets.right {G : FinGroup n} {H : Fin n → Prop} {c : Fin n → Fin r}
    (hc : RightCosets G H c) {x y : Fin n} (e : c x = c y) (z : Fin n) :
    c (G.mul x z) = c (G.mul y z) := by
  apply (hc _ _).mpr
  rw [inv_mul_rev, ← G.mul_assoc (G.mul x z), G.mul_assoc x z, G.mul_inv, G.mul_one]
  exact (hc x y).mp e

def Transversal (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) : Prop :=
  evalWord G S (T (c G.one)) = G.one ∧ ∀ x, c (evalWord G S (T (c x))) = c x

/-- Choose a finite vector of witnesses inside a proposition. -/
theorem finite_selection {X : Type} (P : Fin r → X → Prop)
    (h : ∀ i, ∃ x, P i x) : ∃ f : Fin r → X, ∀ i, P i (f i) := by
  induction r with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨f,hf⟩ := ih (fun i => P i.castSucc) (fun i => h i.castSucc)
    obtain ⟨x,hx⟩ := h (Fin.last r)
    refine ⟨Catalog.snoc f x, ?_⟩
    intro i
    unfold Catalog.snoc
    by_cases hi : i.val < r
    · rw [dite_eq_left hi]
      exact hf ⟨i.val,hi⟩
    · rw [dite_eq_right hi]
      have e : i = Fin.last r :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
      rw [e]
      exact hx

def letters (a : Nat) : List (SignedLetter a) :=
  Sampling.expand (Catalog.points a) (fun i => [(i,true),(i,false)])

theorem letter_mem (l : SignedLetter a) : l ∈ letters a := by
  obtain ⟨i,s⟩ := l
  apply Sampling.mem_expand_intro (Catalog.point i)
  cases s with
  | true => exact List.Mem.head _
  | false => exact List.Mem.tail _ (List.Mem.head _)

end

section

open SWP.PositiveWalk SWP.Probability
variable {n a r m : Nat}

def stepWord (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) (x : Fin n) (l : SignedLetter a) :=
  (T (c x) ++ [l]) ++ inverse (T (c (G.mul x (evalLetter G S l))))

theorem step_eval (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) (x : Fin n) (l : SignedLetter a) :
    evalWord G S (stepWord G S c T x l) =
      G.mul (G.mul (evalWord G S (T (c x))) (evalLetter G S l))
        (G.inv (evalWord G S (T (c (G.mul x (evalLetter G S l)))))) := by
  rw [stepWord, eval_append, eval_append, eval_single, eval_inverse]

theorem step_mem (G : FinGroup n) (S : Fin a → Fin n) {H : Fin n → Prop}
    {c : Fin n → Fin r} (hc : RightCosets G H c) {T : Fin r → SignedWord a}
    (ht : Transversal G S c T) (x : Fin n) (l : SignedLetter a) :
    H (evalWord G S (stepWord G S c T x l)) := by
  rw [step_eval]
  exact (hc _ _).mp ((hc.right (ht.2 x) (evalLetter G S l)).trans (ht.2 _).symm)

theorem step_cost (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) (ω : Fin a → Nat) {b w : Nat}
    (hb : ∀ i, ω i ≤ b) (hw : ∀ j, cost ω (T j) ≤ w) (x : Fin n) (l : SignedLetter a) :
    cost ω (stepWord G S c T x l) ≤ 2*w+b := by
  rw [stepWord, cost_append, cost_append, cost_inverse, Nat.two_mul, Nat.add_right_comm w w b]
  exact Nat.add_le_add (Nat.add_le_add (hw _) (hb l.1)) (hw _)

/-- The final representative is retained to handle any starting coset. -/
theorem telescope (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) (D : Fin m → SignedWord a)
    (hd : ∀ x l, ∃ i, D i = stepWord G S c T x l) (x : Fin n) (u : SignedWord a) :
    ∃ v : PositiveWord m, v.length = u.length ∧
      G.mul (evalPositive G (fun i => evalWord G S (D i)) v)
        (evalWord G S (T (c (G.mul x (evalWord G S u))))) =
      G.mul (evalWord G S (T (c x))) (evalWord G S u) := by
  induction u generalizing x with
  | nil =>
    refine ⟨[],rfl,?_⟩
    rw [evalPositive, evalWord, G.mul_one, G.mul_one, G.one_mul]
  | cons l u ih =>
    obtain ⟨i,hi⟩ := hd x l
    obtain ⟨v,hv,e⟩ := ih (G.mul x (evalLetter G S l))
    refine ⟨i :: v,congrArg Nat.succ hv,?_⟩
    rw [evalWord_cons, ← G.mul_assoc x, evalPositive, G.mul_assoc, e, hi, step_eval,
      G.mul_assoc (G.mul _ _), ← G.mul_assoc (G.inv _), G.inv_mul, G.one_mul, G.mul_assoc]

/-- The actual finite list over all group elements and signed letters. -/
def edges (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) : List (SignedWord a) :=
  Sampling.expand (Catalog.points n) fun x =>
    Sampling.expand (letters a) fun l => [stepWord G S c T x l]

private theorem edge_in (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) (x : Fin n) (l : SignedLetter a) :
    stepWord G S c T x l ∈ edges G S c T :=
  Sampling.mem_expand_intro (Catalog.point x)
    (Sampling.mem_expand_intro (letter_mem l) (List.Mem.head []))

private theorem edge_out (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (T : Fin r → SignedWord a) {w : SignedWord a} (hw : w ∈ edges G S c T) :
    ∃ x l, w = stepWord G S c T x l := by
  obtain ⟨x,_,hx⟩ := Sampling.mem_expand_elim hw
  obtain ⟨l,_,hl⟩ := Sampling.mem_expand_elim hx
  cases hl with
  | head => exact ⟨x,l,rfl⟩
  | tail _ h => cases h

/-- A finite generating list of actual ambient lifts. Positive products of
these lifts already suffice, since the ambient edges include both signs. -/
def GeneratesBy (G : FinGroup n) (S : Fin a → Fin n) (H : Fin n → Prop)
    (P : SignedWord a → Prop) : Prop :=
  ∃ m, ∃ D : Fin m → SignedWord a,
    (∀ i, H (evalWord G S (D i)) ∧ P (D i)) ∧
    ∀ g, H g → ∃ v : PositiveWord m, evalPositive G (fun i => evalWord G S (D i)) v = g

theorem schreier_by (G : FinGroup n) (S : Fin a → Fin n) (hg : SignedGenerates G S)
    {H : Fin n → Prop} {c : Fin n → Fin r} (hc : RightCosets G H c)
    {T : Fin r → SignedWord a} (ht : Transversal G S c T)
    (P : SignedWord a → Prop) (hP : ∀ x l, P (stepWord G S c T x l)) :
    GeneratesBy G S H P := by
  let L := edges G S c T
  refine ⟨L.length,L.get,?_,?_⟩
  · intro i
    obtain ⟨x,l,e⟩ := edge_out G S c T (L.get_mem i)
    rw [e]
    exact ⟨step_mem G S hc ht x l,hP x l⟩
  · intro g h
    have e : c g = c G.one := by
      apply (hc _ _).mpr
      rw [inv_one, G.mul_one]
      exact h
    obtain ⟨u,hu⟩ := hg g
    obtain ⟨v,_,hv⟩ := telescope G S c T L.get
      (fun x l => List.get_of_mem (edge_in G S c T x l)) G.one u
    rw [hu, G.one_mul, e, ht.1, G.mul_one, G.one_mul] at hv
    exact ⟨v,hv⟩

def GeneratorsAtCost (G : FinGroup n) (S : Fin a → Fin n) (H : Fin n → Prop)
    (ω : Fin a → Nat) (bound : Nat) : Prop :=
  GeneratesBy G S H (fun u => cost ω u ≤ bound)

theorem schreier_at_cost (G : FinGroup n) (S : Fin a → Fin n) (hg : SignedGenerates G S)
    {H : Fin n → Prop} {c : Fin n → Fin r} (hc : RightCosets G H c)
    {T : Fin r → SignedWord a} (ht : Transversal G S c T)
    (ω : Fin a → Nat) {b w : Nat} (hb : ∀ i, ω i ≤ b) (hw : ∀ j, cost ω (T j) ≤ w) :
    GeneratorsAtCost G S H ω (2*w+b) :=
  schreier_by G S hg hc ht _ (step_cost G S c T ω hb hw)

end

section

open SWP.PositiveWalk SWP.Probability
variable {a n r : Nat}

private theorem find_match (f : Nat → Fin r) (y : Fin r) (k : Nat) :
    (∃ i, i ≤ k ∧ f i = y) ∨ ∀ i, i ≤ k → f i ≠ y := by
  induction k with
  | zero =>
    by_cases h : f 0 = y
    · exact .inl ⟨0,Nat.le_refl _,h⟩
    · exact .inr fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ h
  | succ k ih =>
    by_cases h : f (k+1) = y
    · exact .inl ⟨k+1,Nat.le_refl _,h⟩
    rcases ih with ⟨i,hi,e⟩ | hprev
    · exact .inl ⟨i,Nat.le_succ_of_le hi,e⟩
    right
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · rw [eq]; exact h
    · exact hprev i (Nat.le_of_lt_succ lt)

/-- Vertices are indexed from zero through the length, including both ends. -/
def Simple (f : Nat → Fin r) (k : Nat) := ∀ i j, i < j → j ≤ k → f i ≠ f j

private theorem detect_loop (f : Nat → Fin r) (k : Nat) :
    (∃ i j, i < j ∧ j ≤ k ∧ f i = f j) ∨ Simple f k := by
  induction k with
  | zero => exact .inr (fun i j hij hj => (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hij hj)).elim)
  | succ k ih =>
    rcases ih with ⟨i,j,hij,hj,e⟩ | hs
    · exact .inl ⟨i,j,hij,Nat.le_succ_of_le hj,e⟩
    rcases find_match f (f (k+1)) k with ⟨i,hi,e⟩ | hn
    · exact .inl ⟨i,k+1,Nat.lt_succ_of_le hi,Nat.le_refl _,e⟩
    right
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hj with eq | lt
    · subst j; exact hn i (Nat.le_of_lt_succ hij)
    · exact hs i j hij (Nat.le_of_lt_succ lt)

theorem Simple.length_lt {f : Nat → Fin r} {k : Nat} (hs : Simple f k) : k < r := by
  cases Nat.lt_or_ge k r with
  | inl h => exact h
  | inr h =>
    obtain ⟨i,j,hij,hj,e⟩ := SWP.repetition r (fun i => (f i).val) (fun i _ => (f i).isLt)
    exact (hs i j hij (Nat.le_trans hj h) (Fin.ext e)).elim

def itinerary (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin r)
    (w : SignedWord a) (i : Nat) := c (evalWord G S (w.take i))

private theorem take_len {X : Type} (w : List X) {i : Nat} (hi : i ≤ w.length) :
    (w.take i).length = i := by
  induction w generalizing i with
  | nil => rw [Nat.eq_zero_of_le_zero hi]; rfl
  | cons x w ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ hi))

theorem delete_loop (G : FinGroup n) (S : Fin a → Fin n) {H : Fin n → Prop}
    {c : Fin n → Fin r} (hc : RightCosets G H c) (w : SignedWord a)
    {i j : Nat} (hij : i < j) (hj : j ≤ w.length)
    (e : itinerary G S c w i = itinerary G S c w j) :
    (w.take i ++ w.drop j).length < w.length ∧
      c (evalWord G S (w.take i ++ w.drop j)) = c (evalWord G S w) := by
  constructor
  · have len := congrArg List.length (List.take_append_drop j w)
    rw [List.length_append, take_len w hj] at len
    rw [List.length_append, take_len w (Nat.le_trans (Nat.le_of_lt hij) hj)]
    exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hij _) len
  · rw [eval_append]
    unfold itinerary at e
    refine (hc.right e _).trans ?_
    rw [← eval_append, List.take_append_drop]

/-- Remove loops with decreasing length as fuel. This constructs an actual
simple path, even if the original path had fewer than r edges. -/
theorem simple_path (G : FinGroup n) (S : Fin a → Fin n) {H : Fin n → Prop}
    {c : Fin n → Fin r} (hc : RightCosets G H c) (w : SignedWord a) :
    ∃ v : SignedWord a, c (evalWord G S v) = c (evalWord G S w) ∧
      Simple (itinerary G S c v) v.length ∧ v.length ≤ r-1 := by
  suffices h : ∀ k, ∀ u : SignedWord a, u.length ≤ k →
      ∃ v : SignedWord a, c (evalWord G S v) = c (evalWord G S u) ∧
        Simple (itinerary G S c v) v.length from by
    obtain ⟨v,hv,hs⟩ := h _ w (Nat.le_refl _)
    exact ⟨v,hv,hs,Nat.le_sub_of_add_le hs.length_lt⟩
  intro k
  induction k with
  | zero =>
    intro u hu
    exact ⟨u,rfl,fun i j hij hj =>
      (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hij (Nat.le_trans hj hu))).elim⟩
  | succ k ih =>
    intro u hu
    rcases detect_loop (itinerary G S c u) u.length with ⟨i,j,hij,hj,e⟩ | hs
    · obtain ⟨lt,hv⟩ := delete_loop G S hc u hij hj e
      obtain ⟨v,he,hs⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hu))
      exact ⟨v,he.trans hv,hs⟩
    · exact ⟨u,rfl,hs⟩

/-- Shorten each representative independently and put the empty path at H. -/
theorem short_transversal (G : FinGroup n) (S : Fin a → Fin n) {H : Fin n → Prop}
    {c : Fin n → Fin r} (hc : RightCosets G H c) {T : Fin r → SignedWord a}
    (ht : Transversal G S c T) :
    ∃ V : Fin r → SignedWord a, Transversal G S c V ∧
      ∀ j, (V j).length ≤ r-1 := by
  obtain ⟨U,hu⟩ := finite_selection (fun j v =>
      c (evalWord G S v) = c (evalWord G S (T j)) ∧
      Simple (itinerary G S c v) v.length ∧ v.length ≤ r-1)
    (fun j => simple_path G S hc (T j))
  let V := fun j => if j = c G.one then [] else U j
  refine ⟨V,⟨?_,?_⟩,?_⟩
  · unfold V; rw [ite_eq_left rfl]; rfl
  · intro x
    unfold V
    by_cases h : c x = c G.one
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]; exact (hu _).1.trans (ht.2 x)
  · intro j
    unfold V
    split
    · exact Nat.zero_le _
    · exact (hu j).2.2

end

section

open SWP.PositiveWalk
variable {n r a : Nat}

/-- For a left action, the vertex for Hg is g⁻¹x. The orbit can be
relabelled by its own points so that r is its exact size. -/
theorem stabilizer_cosets (G : FinGroup n) (act : Fin n → Fin r → Fin r)
    (one : ∀ x, act G.one x = x)
    (mul : ∀ g h x, act (G.mul g h) x = act g (act h x)) (x : Fin r) :
    RightCosets G (fun g => act g x = x) (fun g => act (G.inv g) x) := by
  intro g h
  change act (G.inv g) x = act (G.inv h) x ↔ act (G.mul g (G.inv h)) x = x
  rw [mul]
  constructor
  · intro he
    rw [← he, ← mul, G.mul_inv, one]
  · intro he
    have e := congrArg (act (G.inv g)) he
    rw [← mul, G.inv_mul, one] at e
    exact e.symm

end

end SWP.CosetWords
