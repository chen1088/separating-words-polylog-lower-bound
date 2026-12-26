import SWP.S06FactorActions.Dictionaries.TransportWords

/-! # Pigeonhole selection of the next block from the current position -/

namespace SWP.Transport
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Support (Action)
variable {m d r a k t b : Nat} {G : FinGroup m} {A : Action G d} {S : Fin a → Fin m}
  {u v y : Fin d}

section
variable {X Y : Type} {xs : List X} {ys : List Y}

def loss (hit : X → Y → Bool) (x : X) (y : Y) : Nat :=
  if hit x y = true then 0 else 1

theorem one (hit : X → Y → Bool) (y : Y) (ok : ∃ x ∈ xs, hit x y = true) :
    wsum (fun x => loss hit x y) xs ≤ xs.length-1 := by
  apply Nat.le_sub_of_add_le
  obtain ⟨z,mem,good⟩ := ok
  induction mem with
  | @head ys =>
    rw [wsum_cons,List.length_cons,loss,ite_eq_left good,Nat.zero_add]
    have le : wsum (fun x => loss hit x y) ys ≤ wsum (fun _ => 1) ys := by
      apply wsum_le
      intro x _
      unfold loss
      cases hit x y <;> decide
    rw [wsum_const,Nat.one_mul] at le
    exact Nat.succ_le_succ le
  | @tail x ys _ ih =>
    have le : loss hit x y ≤ 1 := by
      unfold loss
      cases hit x y <;> decide
    rw [wsum_cons,List.length_cons,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add le ih) (Nat.le_of_eq (Nat.add_comm _ _))

def rest (hit : X → Y → Bool) (x : X) : List Y → List Y
  | [] => []
  | y::ys => if hit x y = true then rest hit x ys else y::rest hit x ys

theorem split (hit : X → Y → Bool) (x : X) (y : Y) (h : y ∈ ys) :
    hit x y = true ∨ y ∈ rest hit x ys := by
  induction h with
  | head =>
    by_cases e : hit x y = true
    · exact Or.inl e
    rw [rest,ite_eq_right e]
    exact Or.inr (List.Mem.head _)
  | tail z _ ih =>
    apply ih.imp_right
    intro mem
    rw [rest]
    by_cases e : hit x z = true
    · rw [ite_eq_left e]
      exact mem
    rw [ite_eq_right e]
    exact List.Mem.tail _ mem

theorem row (hit : X → Y → Bool) (x : X) (y : Y) (ys : List Y) :
    (rest hit x (y::ys)).length = loss hit x y + (rest hit x ys).length := by
  rw [rest,loss]
  by_cases e : hit x y = true
  · rw [ite_eq_left e,ite_eq_left e,Nat.zero_add]
  rw [ite_eq_right e,ite_eq_right e,Nat.add_comm]
  rfl

theorem column (hit : X → Y → Bool) (ok : ∀ y ∈ ys, ∃ x ∈ xs, hit x y = true) :
    wsum (fun x => (rest hit x ys).length) xs ≤ (xs.length-1)*ys.length := by
  induction ys with
  | nil =>
    change wsum (fun _ => 0) xs ≤ _*0
    rw [wsum_const,Nat.zero_mul,Nat.mul_zero]
  | cons y ys ih =>
    have eq := wsum_congr (xs:=xs) (fun x _ => row hit x y ys)
    rw [eq,wsum_add,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun z h => ok z (List.Mem.tail _ h))) (one hit y (ok y (List.Mem.head _)))

theorem minimum (f : X → Nat) (pos : 0 < xs.length) : ∃ x ∈ xs, ∀ z ∈ xs, f x ≤ f z := by
  induction xs with
  | nil => exact (Nat.lt_irrefl 0 pos).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x,List.Mem.head _,?_⟩
      intro z h
      cases h with
      | head => exact Nat.le_refl _
      | tail _ mem => exact (List.not_mem_nil mem).elim
    | cons y ys =>
      obtain ⟨z,mem,low⟩ := ih (Nat.succ_pos _)
      rcases Nat.le_total (f x) (f z) with le|le
      · refine ⟨x,List.Mem.head _,?_⟩
        intro q h
        cases h with
        | head => exact Nat.le_refl _
        | tail _ h => exact Nat.le_trans le (low _ h)
      refine ⟨z,List.Mem.tail _ mem,?_⟩
      intro q h
      cases h with
      | head => exact le
      | tail _ h => exact low _ h

theorem pick (hit : X → Y → Bool) (pos : 0 < xs.length)
    (ok : ∀ y ∈ ys, ∃ x ∈ xs, hit x y = true) :
    ∃ x ∈ xs, xs.length*(rest hit x ys).length ≤ (xs.length-1)*ys.length := by
  obtain ⟨x,hx,low⟩ := minimum (fun z => (rest hit z ys).length) pos
  refine ⟨x,hx,?_⟩
  rw [Nat.mul_comm xs.length,← wsum_const]
  exact Nat.le_trans (wsum_le low) (column hit ok)

/-! ## Repeated choice with a history-dependent success predicate -/

theorem contract {s p q r : Nat} (h : s^t*p ≤ r*(s-1)^t) (le : s*q ≤ (s-1)*p) :
    s^(t+1)*q ≤ r*(s-1)^(t+1) := by
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc (s^t)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_comm (s-1) p,← Nat.mul_assoc,← Nat.mul_assoc r]
  exact Nat.mul_le_mul_right _ h

theorem adaptive (step : PositiveWord a → X → PositiveWord a)
    (hit : PositiveWord a → X → Y → Bool) (done : PositiveWord a → Y → Prop)
    (pos : 0 < xs.length)
    (ok : ∀ p y, ∃ x ∈ xs, hit p x y = true)
    (cost : ∀ p x, x ∈ xs → (step p x).length ≤ p.length+b)
    (keep : ∀ p x y, done p y ∨ hit p x y = true → done (step p x) y)
    (ys : List Y) (t : Nat) :
    ∃ p : PositiveWord a, p.length ≤ t*b ∧ ∃ missed : List Y,
      xs.length^t*missed.length ≤ ys.length*(xs.length-1)^t ∧
      ∀ y ∈ ys, done p y ∨ y ∈ missed := by
  induction t with
  | zero =>
    refine ⟨[],Nat.zero_le _,ys,?_,fun y h => Or.inr h⟩
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
  | succ t ih =>
    obtain ⟨p,len,un,le,old⟩ := ih
    obtain ⟨x,mem,narrow⟩ := pick (hit p) pos (ys:=un) (fun y _ => ok p y)
    refine ⟨step p x,?_,rest (hit p) x un,contract le narrow,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.le_trans (cost p x mem) (Nat.add_le_add_right len _)
    intro y hy
    rcases old y hy with h|h
    · exact Or.inl (keep p x y (Or.inl h))
    rcases split (hit p) x y h with hit|left
    · exact Or.inl (keep p x y (Or.inr hit))
    exact Or.inr left

theorem finish (step : PositiveWord a → X → PositiveWord a)
    (hit : PositiveWord a → X → Y → Bool) (done : PositiveWord a → Y → Prop)
    (big : 2 ≤ xs.length) (few : ys.length < 2^k)
    (ok : ∀ p y, ∃ x ∈ xs, hit p x y = true)
    (cost : ∀ p x, x ∈ xs → (step p x).length ≤ p.length+b)
    (keep : ∀ p x y, done p y ∨ hit p x y = true → done (step p x) y) :
    ∃ p : PositiveWord a, p.length ≤ xs.length*k*b ∧ ∀ y ∈ ys, done p y := by
  obtain ⟨p,len,un,le,all⟩ := adaptive step hit done (Nat.lt_of_lt_of_le (by decide) big)
    ok cost keep ys (xs.length*k)
  have small := Nat.lt_of_le_of_lt le (threshold_pow_lt _ _ _ big few)
  refine ⟨p,len,?_⟩
  intro y hy
  rcases all y hy with h|h
  · exact h
  cases un with
  | nil => exact (List.not_mem_nil h).elim
  | cons z zs => exact (Nat.not_le_of_lt small (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).elim

end

/-! ## Turning each transported point into a traversal of a specified labeled edge -/

abbrev Job (a m d : Nat) := Query a m d × Fin a
abbrev Block (a : Nat) := PositiveWord a × Fin a

def add (p : PositiveWord a) (x : Block a) := (x.2 :: x.1) ++ p

def stepOK (A : Action G d) (p : PositiveWord a) (x : Block a) (y : Job a m d) : Bool :=
  let S := y.1.1
  let u := y.1.2.1
  let v := y.1.2.2
  if Orbit A S u v then
    if x.2 = y.2 ∧ A.act (evalPositive G S (x.1++p)) u = v then true else false
  else true

def Crossed (A : Action G d) (p : PositiveWord a) (y : Job a m d) :=
  Orbit A y.1.1 y.1.2.1 y.1.2.2 → ∃ q z : PositiveWord a, p = q ++ (y.2::z) ∧
    A.act (evalPositive G y.1.1 z) y.1.2.1 = y.1.2.2

theorem product (G : FinGroup m) (S : Fin a → Fin m) (p q : PositiveWord a) :
    evalPositive G S (p++q) = G.mul (evalPositive G S p) (evalPositive G S q) := by
  induction p with
  | nil => exact (G.one_mul _).symm
  | cons i p ih => rw [List.cons_append,evalPositive,evalPositive,ih,G.mul_assoc]

theorem choose {L : List (PositiveWord a)} (supply : Supplies A L) (ne : 0 < L.length)
    (p : PositiveWord a) (y : Job a m d) :
    ∃ x ∈ cart L (Catalog.points a), stepOK A p x y = true := by
  obtain ⟨⟨S,u,v⟩,i⟩ := y
  by_cases h : Orbit A S u v
  · obtain ⟨q,mem,eq⟩ := supply S _ _ (h.next p)
    refine ⟨(q,i),pair mem (Catalog.point i),?_⟩
    have e : A.act (evalPositive G S (q++p)) u = v := by rw [product,A.mul,eq]
    unfold stepOK
    dsimp only
    rw [ite_eq_left h,ite_eq_left (And.intro rfl e : i = i ∧ _)]
  cases L with
  | nil => exact (Nat.lt_irrefl 0 ne).elim
  | cons q qs =>
    refine ⟨(q,i),pair (List.Mem.head _) (Catalog.point i),?_⟩
    unfold stepOK
    dsimp only
    rw [ite_eq_right h]

theorem keep (A : Action G d) (p : PositiveWord a) (x : Block a) (y : Job a m d)
    (h : Crossed A p y ∨ stepOK A p x y = true) : Crossed A (add p x) y := by
  intro reach
  rcases h with old|new
  · obtain ⟨q,z,rfl,e⟩ := old reach
    exact ⟨(x.2::x.1)++q,z,(assoc _ _ _).symm,e⟩
  unfold stepOK at new
  dsimp only at new
  rw [ite_eq_left reach] at new
  by_cases hit : x.2 = y.2 ∧ A.act (evalPositive G y.1.1 (x.1++p)) y.1.2.1 = y.1.2.2
  · exact ⟨[],x.1++p,by rw [add,hit.1]; rfl,hit.2⟩
  rw [ite_eq_right hit] at new
  cases new

theorem charge {L : List (PositiveWord a)} (short : ∀ p ∈ L, p.length < b)
    (p : PositiveWord a) (x : Block a) (mem : x ∈ cart L (Catalog.points a)) :
    (add p x).length ≤ p.length+b := by
  rw [add,List.length_append,List.length_cons,Nat.add_comm]
  exact Nat.add_le_add_left (short _ (parts mem).1) _

/-! ## Lemma 6.22, a polynomial-length universal tour in path order -/

def budget (a d : Nat) := trials a d*a*(bits a d+a+1)*horizon a d

theorem simultaneous (pd : 0 < d) (pa : 0 < a) (A : Action G d) (bound : m ≤ 2^(d^2)) :
    ∃ p : PositiveWord a, p.length ≤ budget a d ∧
      ∀ (S : Fin a → Fin m) (u v : Fin d) (i : Fin a), Crossed A p ((S,u,v),i) := by
  obtain ⟨L,len,short,supply⟩ := common a A pd bound
  let jobs := cart (tables a m d) (Catalog.points a)
  let choices := cart L (Catalog.points a)
  have sizeL : 2 ≤ L.length := by
    rw [len,trials]
    exact Nat.le_trans (Nat.le_mul_of_pos_right 2 pd) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have many : choices.length = L.length*a := by unfold choices; rw [size,catalog_points_length]
  have big : 2 ≤ choices.length :=
    Nat.le_trans sizeL (Nat.le_trans (Nat.le_mul_of_pos_right _ pa) (Nat.le_of_eq many.symm))
  have few : jobs.length < 2^(bits a d+a+1) := by
    apply extra
    unfold jobs
    rw [size,catalog_points_length,Nat.pow_add]
    exact Nat.mul_le_mul (count a d bound) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨p,cost,all⟩ := finish add (stepOK A) (Crossed A) big few
    (choose supply (Nat.lt_of_lt_of_le (by decide) sizeL)) (charge short) (keep A)
  rw [many,len] at cost
  refine ⟨p,cost,?_⟩
  intro S u v i reach
  obtain ⟨T,mem,e⟩ := enumerate S u v
  obtain ⟨q,z,eq,h⟩ := all _ (pair mem (Catalog.point i)) (Orbit.change reach e)
  change A.act (evalPositive G T z) u = v at h
  rw [value G e] at h
  exact ⟨q,z,eq,h⟩

def Traverses (T : Table a r) (p : PositiveWord a) (x y : Fin r) (i : Fin a) :=
  ∃ q z : PositiveWord a, p = q ++ (i::z) ∧ run T x q = y

def Universal (d : Nat) (p : PositiveWord a) :=
  ∀ (r : Nat) (T : Table a r), r ≤ d → Permutes T →
    ∀ x y, Reach T x y → ∀ i, Traverses T p x y i

/-- Each accessible source and label form a separate requirement.
The same word works simultaneously for every table and every start. -/
theorem tour (pd : 0 < d) (pa : 0 < a) :
    ∃ p : PositiveWord a, p.length ≤ budget a d ∧ Universal d p := by
  obtain ⟨m,G,A,full,bound⟩ := symmetric d
  obtain ⟨p,len,good⟩ := simultaneous pd pa A bound
  refine ⟨rev p,Nat.le_trans (Nat.le_of_eq (cost _)) len,?_⟩
  intro r T le ok x y reach i
  obtain ⟨S,act⟩ := full.realize le ok
  obtain ⟨q,z,eq,h⟩ := good S _ _ i (act.orbit reach)
  change A.act (evalPositive G S z) (Fin.castLE le x) = Fin.castLE le y at h
  rw [act.path] at h
  refine ⟨rev z,rev q,?_,reflect h⟩
  change p = q++(i::z) at eq
  rw [eq,flip,rev,assoc]
  rfl

end SWP.Transport
