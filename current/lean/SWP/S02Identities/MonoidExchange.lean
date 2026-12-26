import SWP.S02Identities.IdentityLengths

/-! # Ordered evaluation and block exchange in arbitrary monoids -/

namespace SWP.FiniteMonoids

section

set_option genInjectivity false in
structure MonoidData (X : Type) where
  one : X
  mul : X → X → X
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

variable {X : Type} {u v : Word} {m : Nat}

def letter (x y : X) : Letter → X
  | .x => x
  | .y => y

def eval (M : MonoidData X) (x y : X) : Word → X
  | [] => M.one
  | a :: w => M.mul (letter x y a) (eval M x y w)

def Identity (M : MonoidData X) (u v : Word) : Prop :=
  u ≠ v ∧ ∀ x y, eval M x y u = eval M x y v

def At (M : MonoidData X) (n : Nat) : Prop :=
  ∃ u v, Identity M u v ∧ u.length = n ∧ v.length = n

theorem eval_append (M : MonoidData X) (x y : X) (u v : Word) :
    eval M x y (u ++ v) = M.mul (eval M x y u) (eval M x y v) := by
  induction u with
  | nil => exact (M.one_mul _).symm
  | cons a u ih =>
    change M.mul _ (eval M x y (u ++ v)) = M.mul (M.mul _ (eval M x y u)) (eval M x y v)
    rw [ih,M.assoc]

theorem Identity.pad {M : MonoidData X} (h : Identity M u v) (z : Word) :
    Identity M (u ++ z) (v ++ z) := by
  constructor
  · intro e
    have he := congrArg List.length e
    rw [len_append,len_append] at he
    exact h.1 (prefix_eq (cancel_nat he) e)
  · intro x y
    rw [eval_append,eval_append,h.2 x y]

/-- Lemma 2.4 permits any suffix and uses no commutativity or finiteness. -/
theorem balance_code {M : MonoidData X} (h : Identity M u v) (hl : u.length = v.length)
    (z : Word) :
    Identity M (u ++ v ++ z) (v ++ u ++ z) ∧ Balanced (u ++ v ++ z) (v ++ u ++ z) ∧
    (u ++ v ++ z).length = 2*u.length + z.length ∧
    (v ++ u ++ z).length = 2*u.length + z.length := by
  refine ⟨Identity.pad ?_ z,?_,?_,?_⟩
  · refine ⟨fun e => h.1 (prefix_eq hl e),?_⟩
    intro x y
    rw [eval_append,eval_append,h.2 x y]
  · intro a
    rw [count_append,count_append,count_append,count_append,Nat.add_comm (occurrences a u)]
  · rw [len_append,len_append,← hl,Nat.two_mul]
  · rw [len_append,len_append,← hl,Nat.two_mul]

/-- The right regular action reads a letter by multiplication on the right. -/
def action (M : MonoidData X) (x y : X) : Table X :=
  fun q a => M.mul q (letter x y a)

theorem run_action (M : MonoidData X) (x y q : X) (w : Word) :
    run (action M x y) q w = M.mul q (eval M x y w) := by
  induction w generalizing q with
  | nil => exact (M.mul_one q).symm
  | cons a w ih =>
    change run (action M x y) (M.mul q (letter x y a)) w =
      M.mul q (M.mul (letter x y a) (eval M x y w))
    rw [ih,M.assoc]

theorem identity_of_table (M : MonoidData (Fin m)) (h : TIdentity m u v) :
    Identity M u v := by
  refine ⟨h.1,?_⟩
  intro x y
  have e := h.2 (action M x y) M.one
  rwa [run_action,run_action,M.one_mul,M.one_mul] at e

/-- The same two words work for all multiplication tables of order m. -/
theorem simultaneous (m : Nat) :
    ∃ u v : Word, u.length = hT m ∧ v.length = hT m ∧ u ≠ v ∧
      ∀ M : MonoidData (Fin m), Identity M u v := by
  obtain ⟨u,v,h,hu,hv⟩ := (hT_spec m).1
  exact ⟨u,v,hu,hv,h.1,fun M => identity_of_table M h⟩

theorem witness (M : MonoidData (Fin m)) : At M (baseline m) := by
  obtain ⟨u,v,h,hu,hv⟩ := SWP.witness m
  exact ⟨u,v,identity_of_table M h,hu,hv⟩

end

section
open SWP.Sampling
variable {X : Type} {m n : Nat}

/-! ## An executable identity-length test for each finite table -/

private def every (f : X → Bool) : List X → Bool
  | [] => true
  | x :: xs => if f x then every f xs else false

private def someIn (f : X → Bool) : List X → Bool
  | [] => false
  | x :: xs => if f x then true else someIn f xs

private theorem every_iff {f : X → Bool} {xs : List X} :
    every f xs = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [every]
    by_cases e : f x = true
    · rw [ite_eq_left e]
      constructor
      · intro h y hy
        cases hy with
        | head => exact e
        | tail _ ht => exact ih.mp h _ ht
      · intro h; exact ih.mpr (fun y hy => h y (List.Mem.tail _ hy))
    · rw [ite_eq_right e]
      exact ⟨(fun h => nomatch h),fun h => (e (h x (List.Mem.head _))).elim⟩

private theorem some_iff {f : X → Bool} {xs : List X} :
    someIn f xs = true ↔ ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨x,h,_⟩; cases h
  | cons x xs ih =>
    rw [someIn]
    by_cases e : f x = true
    · rw [ite_eq_left e]
      exact ⟨fun _ => ⟨x,List.Mem.head _,e⟩,fun _ => rfl⟩
    · rw [ite_eq_right e]
      constructor
      · intro h
        obtain ⟨y,hy,he⟩ := ih.mp h
        exact ⟨y,List.Mem.tail _ hy,he⟩
      · rintro ⟨y,hy,he⟩
        cases hy with
        | head => exact (e he).elim
        | tail _ ht => exact ih.mpr ⟨y,ht,he⟩

def binary (n : Nat) : List Word := seqs [Letter.x,Letter.y] n

theorem binary_mem (w : Word) : w ∈ binary w.length := by
  induction w with
  | nil => exact List.Mem.head _
  | cons a w ih =>
    have m : a ∈ [Letter.x,Letter.y] := by
      cases a with
      | x => exact List.Mem.head _
      | y => exact List.Mem.tail _ (List.Mem.head _)
    unfold binary
    rw [List.length_cons,seqs_succ]
    exact mem_expand_intro ih (mem_expand_intro m (List.Mem.head _))

variable (M : MonoidData (Fin m))

/-- Every ordered pair, including equal images, is tested. -/
def good (u v : Word) : Bool :=
  if u = v then false else every (fun x => every
    (fun y => decide (eval M x y u = eval M x y v)) (Catalog.points m)) (Catalog.points m)

theorem good_iff (u v : Word) : good M u v = true ↔ Identity M u v := by
  unfold good
  by_cases e : u = v
  · rw [ite_eq_left e]; exact ⟨(fun h => nomatch h),fun h => (h.1 e).elim⟩
  · rw [ite_eq_right e]
    constructor
    · intro h
      refine ⟨e,?_⟩
      intro x y
      exact of_decide_eq_true (every_iff.mp (every_iff.mp h x (Catalog.point x)) y (Catalog.point y))
    · intro h
      exact every_iff.mpr (fun x _ => every_iff.mpr (fun y _ => decide_eq_true (h.2 x y)))

def hasPair (n : Nat) :=
  someIn (fun u => someIn (good M u) (binary n)) (binary n)

theorem hasPair_iff (n : Nat) : hasPair M n = true ↔ At M n := by
  constructor
  · intro h
    obtain ⟨u,hu,k⟩ := some_iff.mp h
    obtain ⟨v,hv,ok⟩ := some_iff.mp k
    exact ⟨u,v,(good_iff M u v).mp ok,(seqs_mem_inv hu).1,(seqs_mem_inv hv).1⟩
  · rintro ⟨u,v,h,hu,hv⟩
    have mu := binary_mem u
    have mv := binary_mem v
    rw [hu] at mu
    rw [hv] at mv
    exact some_iff.mpr ⟨u,mu,some_iff.mpr ⟨v,mv,(good_iff M _ _).mpr h⟩⟩

/-- Scan upwards, stopping at the first success. The upper endpoint
can be returned without testing it, since the caller supplies a witness. -/
private def firstFrom (f : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => if f i then i else firstFrom f (i+1) k

private theorem firstFrom_spec (f : Nat → Bool) (i k : Nat) (ok : f (i+k) = true) :
    f (firstFrom f i k) = true ∧ ∀ j, i ≤ j → f j = true → firstFrom f i k ≤ j := by
  induction k generalizing i with
  | zero => exact ⟨ok,fun j h _ => h⟩
  | succ k ih =>
    rw [firstFrom]
    by_cases e : f i = true
    · rw [ite_eq_left e]
      exact ⟨e,fun j h _ => h⟩
    · rw [ite_eq_right e]
      have next := ih (i+1) (by rw [Nat.add_right_comm i 1]; exact ok)
      refine ⟨next.1,?_⟩
      intro j h hj
      rcases Nat.eq_or_lt_of_le h with eq | lt
      · subst j; exact (e hj).elim
      · exact next.2 j lt hj

def hM := firstFrom (hasPair M) 0 (baseline m)

theorem hM_spec :
    (∃ u v, Identity M u v ∧ u.length = hM M ∧ v.length = hM M) ∧
    ∀ u v, Identity M u v → u.length = v.length → hM M ≤ u.length := by
  have h := firstFrom_spec (hasPair M) 0 (baseline m)
    (by rw [Nat.zero_add]; exact (hasPair_iff M _).mpr (witness M))
  refine ⟨(hasPair_iff _ _).mp h.1,?_⟩
  intro u v he le
  exact h.2 _ (Nat.zero_le _) ((hasPair_iff M _).mpr ⟨u,v,he,rfl,le.symm⟩)

theorem identity_minima : At M (hM M) ∧ 0 < hM M ∧ hM M ≤ hT m ∧ hT m ≤ baseline m := by
  have spec := hM_spec M
  obtain ⟨u,v,h,hu,hv⟩ := spec.1
  refine ⟨spec.1,?_,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    intro e
    rw [e] at hu hv
    have empty : ∀ w : Word, w.length = 0 → w = [] := by
      intro w hw
      cases w with
      | nil => rfl
      | cons a w => cases hw
    exact h.1 ((empty u hu).trans (empty v hv).symm)
  · obtain ⟨x,y,hx,hy,_,ok⟩ := simultaneous m
    exact Nat.le_trans (spec.2 x y (ok M) (hx.trans hy.symm)) (Nat.le_of_eq hx)
  · obtain ⟨x,y,ht,hx,hy⟩ := SWP.witness m
    exact Nat.le_trans ((hT_spec m).2 x y ht (hx.trans hy.symm)) (Nat.le_of_eq hx)

end

section
variable {m : Nat} {X : Type}
variable (M : MonoidData X) (encode : X → Fin m) (decode : Fin m → X)
  (left : ∀ x, decode (encode x) = x) (right : ∀ i, encode (decode i) = i)

/-! ## Balancing and minima on any numbered finite monoid (Lemmas 2.4–2.5) -/

/-- Transport along an explicit numbering, without choosing a global
enumeration or assuming any decision procedure on X. -/
def numbered : MonoidData (Fin m) where
  one := encode M.one
  mul i j := encode (M.mul (decode i) (decode j))
  one_mul i := by rw [left,M.one_mul,right]
  mul_one i := by rw [left,M.mul_one,right]
  assoc i j k := by rw [left,left,M.assoc]

theorem numbered_eval (i j : Fin m) (w : Word) :
    eval (numbered M encode decode left right) i j w =
      encode (eval M (decode i) (decode j) w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [eval,ih]
    change encode (M.mul (decode (letter i j a)) (decode (encode _))) = _
    rw [left]
    cases a <;> rfl

theorem numbered_identity (u v : Word) :
    Identity (numbered M encode decode left right) u v ↔ Identity M u v := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro x y
    have e := congrArg decode (h.2 (encode x) (encode y))
    rwa [numbered_eval,numbered_eval,left,left,left,left] at e
  · intro h
    refine ⟨h.1,?_⟩
    intro x y
    rw [numbered_eval,numbered_eval,h.2]

theorem finite_minimum :
    let n := hM (numbered M encode decode left right)
    At M n ∧ (∀ j, At M j → n ≤ j) ∧ 0 < n ∧ n ≤ hT m := by
  let B := numbered M encode decode left right
  obtain ⟨⟨u,v,h,hu,hv⟩,least⟩ := hM_spec B
  have eq := numbered_identity M encode decode left right
  refine ⟨⟨u,v,(eq _ _).mp h,hu,hv⟩,?_,(identity_minima B).2.1,(identity_minima B).2.2.1⟩
  rintro j ⟨a,b,e,ha,hb⟩
  exact Nat.le_trans (least a b ((eq a b).mpr e) (ha.trans hb.symm)) (Nat.le_of_eq ha)

end

end SWP.FiniteMonoids
