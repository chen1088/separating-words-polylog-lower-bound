import SWP.S02Identities.Requirements
import SWP.S05SimpleGroups.SimpleQuotients

/-! # Error words, candidate reversal and loop algebra -/

namespace SWP.Loops
open SWP.PositiveWalk SWP.Sampling
open SWP.SimpleQuotients (Normal)
variable {n a b l t : Nat} {G : FinGroup n} {S : Fin a → Fin n} {N : Fin n → Prop}
  {J : Fin a → PositiveWord a} {w : PositiveWord a} {i : Fin a}

def star (J : Fin a → PositiveWord a) : PositiveWord a → PositiveWord a
  | [] => []
  | i::p => star J p ++ J i

def err (J : Fin a → PositiveWord a) (i : Fin a) := i :: J i
def base (J : Fin a → PositiveWord a) (w : PositiveWord a) := w ++ star J w
def extra (J : Fin a → PositiveWord a) (w : PositiveWord a) (i : Fin a) :=
  w ++ (err J i ++ star J w)

def Errors (G : FinGroup n) (S : Fin a → Fin n) (N : Fin n → Prop) (J : Fin a → PositiveWord a) :=
  ∀ i, N (G.mul (S i) (evalPositive G S (J i)))

theorem product (G : FinGroup n) (S : Fin a → Fin n) (u v : PositiveWord a) :
    evalPositive G S (u++v) = G.mul (evalPositive G S u) (evalPositive G S v) := by
  induction u with
  | nil => exact (G.one_mul _).symm
  | cons i u ih => rw [List.cons_append,evalPositive,evalPositive,ih,G.mul_assoc]

theorem cancel (G : FinGroup n) (x y z : Fin n) :
    G.mul (G.mul x (G.mul y z)) (G.inv (G.mul x z)) = conjugate G x y := by
  rw [inv_mul_rev,G.mul_assoc,G.mul_assoc,← G.mul_assoc z,G.mul_inv,G.one_mul,
    ← G.mul_assoc,conjugate]

theorem factor (G : FinGroup n) (x y z : Fin n) :
    G.mul (conjugate G x y) (G.mul x z) = G.mul x (G.mul y z) := by
  rw [conjugate,G.mul_assoc,← G.mul_assoc (G.inv x),G.inv_mul,G.one_mul,G.mul_assoc]

theorem plain (h : Normal G N) (e : Errors G S N J) (w : PositiveWord a) :
    N (evalPositive G S (base J w)) := by
  induction w with
  | nil => exact h.1.1
  | cons i w ih =>
    rw [base,product,evalPositive,star,product,G.mul_assoc,← G.mul_assoc (evalPositive G S w),← product,
      ← factor]
    exact h.1.2.1 _ _ ((h.2 _ _).mpr ih) (e i)

theorem loaded (h : Normal G N) (e : Errors G S N J) (w : PositiveWord a) (i : Fin a) :
    N (evalPositive G S (extra J w i)) := by
  rw [extra,product,product,← factor,← product]
  exact h.1.2.1 _ _ ((h.2 _ _).mpr (e i)) (plain h e w)

theorem quotient (G : FinGroup n) (S : Fin a → Fin n) (J : Fin a → PositiveWord a)
    (w : PositiveWord a) (i : Fin a) :
    G.mul (evalPositive G S (extra J w i)) (G.inv (evalPositive G S (base J w))) =
      conjugate G (evalPositive G S w) (evalPositive G S (err J i)) := by
  rw [extra,base,product,product,product,cancel]

/-! ## The empty conjugator, positive correction and undisturbed projections -/

theorem empty (J : Fin a → PositiveWord a) (i : Fin a) : extra J [] i = err J i := by
  have last (p : PositiveWord a) : p ++ [] = p := by
    induction p with
    | nil => rfl
    | cons j p ih => exact congrArg (List.cons j) ih
  exact last (err J i)

theorem correct (p : PositiveWord a)
    (good : G.mul (evalPositive G S (extra J [] i)) (evalPositive G S p) = G.one) :
    G.mul (S i) (evalPositive G S (J i ++ p)) = G.one := by
  rw [empty,err,evalPositive,G.mul_assoc] at good
  rw [product,good]

theorem unit (G : FinGroup n) : Normal G (fun x => x = G.one) := by
  apply SimpleQuotients.normal_of_closed
  · exact ⟨rfl,fun x y hx hy => by rw [hx,hy,G.mul_one],fun x hx => by rw [hx,inv_one]⟩
  intro g x hx
  rw [hx,conjugate_identity]

theorem star_length (small : ∀ i, (J i).length ≤ l) (w : PositiveWord a) :
    (star J w).length ≤ w.length*l := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    rw [star,List.length_append,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (small i)

theorem length (small : ∀ i, (J i).length ≤ l) (w : PositiveWord a) (i : Fin a) :
    (base J w).length ≤ w.length*(l+1) ∧ (extra J w i).length ≤ (w.length+1)*(l+1) := by
  have le := star_length small w
  constructor
  · rw [base,List.length_append,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add_right le _
  rw [extra,List.length_append,List.length_append,err,List.length_cons,
    Nat.succ_mul,Nat.mul_succ,Nat.add_comm (J i).length.succ,← Nat.add_assoc,
    Nat.add_comm w.length]
  exact Nat.add_le_add (Nat.add_le_add_right le _) (Nat.succ_le_succ (small _))

section

/-! ## The positive loop alphabet with empty entries omitted -/

def row (J : Fin a → PositiveWord a) (w : PositiveWord a) : List (PositiveWord a) :=
  match w with
  | [] => (Catalog.points a).map (extra J [])
  | i::p => base J (i::p) :: (Catalog.points a).map (extra J (i::p))

def alphabet (J : Fin a → PositiveWord a) : List (PositiveWord a) → List (PositiveWord a)
  | [] => []
  | w::ws => row J w ++ alphabet J ws

variable {ws : List (PositiveWord a)} {p : PositiveWord a}

theorem count (J : Fin a → PositiveWord a) (ws : List (PositiveWord a)) :
    (alphabet J ws).length ≤ ws.length*(a+1) := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    rw [alphabet,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add ih
    cases w with
    | nil =>
      rw [row,List.length_map,catalog_points_length]
      exact Nat.le_succ _
    | cons i p =>
      rw [row,List.length_cons,List.length_map,catalog_points_length]

theorem row_mem (hw : w ∈ ws) (h : p ∈ row J w) : p ∈ alphabet J ws := by
  induction hw with
  | head => exact Sampling.mem_append_left h _
  | tail _ _ ih => exact Sampling.mem_append_right _ ih

theorem contains (J : Fin a → PositiveWord a) (hw : w ∈ ws) :
    (w = [] ∨ base J w ∈ alphabet J ws) ∧ ∀ i, extra J w i ∈ alphabet J ws := by
  cases w with
  | nil =>
    exact ⟨Or.inl rfl,fun i => row_mem hw (Sweep.mem_map_of (Catalog.point i) (extra J []))⟩
  | cons j p =>
    exact ⟨Or.inr (row_mem hw (List.Mem.head _)),
      fun i => row_mem hw (List.Mem.tail _ (Sweep.mem_map_of (Catalog.point i) _))⟩

theorem lists (h : p ∈ alphabet J ws) :
    p ≠ [] ∧ ∃ w ∈ ws, p = base J w ∨ ∃ i, p = extra J w i := by
  induction ws with
  | nil => exact (List.not_mem_nil h).elim
  | cons w ws ih =>
    rcases List.mem_append.mp h with hx|hx
    · cases w with
      | nil =>
        obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases hx
        exact ⟨(by intro e; cases e),[],List.Mem.head _,Or.inr ⟨i,rfl⟩⟩
      | cons j w =>
        cases hx with
        | head => exact ⟨(by intro e; cases e),j::w,List.Mem.head _,Or.inl rfl⟩
        | tail _ hp =>
          obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases hp
          exact ⟨(by intro e; cases e),j::w,List.Mem.head _,Or.inr ⟨i,rfl⟩⟩
    obtain ⟨ne,y,hy,e⟩ := ih hx
    exact ⟨ne,y,List.Mem.tail _ hy,e⟩

theorem all (h : Normal G N) (e : Errors G S N J) (mem : p ∈ alphabet J ws) :
    N (evalPositive G S p) := by
  obtain ⟨_,w,_,hp⟩ := lists mem
  rcases hp with rfl|⟨i,rfl⟩
  · exact plain h e _
  exact loaded h e _ _

theorem bound (small : ∀ i, (J i).length ≤ l) (fit : ∀ w ∈ ws, w.length ≤ t)
    (mem : p ∈ alphabet J ws) : p.length ≤ (t+1)*(l+1) := by
  obtain ⟨_,w,hw,hp⟩ := lists mem
  rcases hp with rfl|⟨i,rfl⟩
  · rw [base,List.length_append,Nat.add_comm]
    have le := Nat.add_le_add_right (star_length small w) w.length
    rw [← Nat.mul_succ] at le
    exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (fit w hw)))
  exact Nat.le_trans (length small w i).2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ (fit _ hw)))

end

section
variable {ws : List (PositiveWord a)} {Y : Fin b → PositiveWord a}

/-! ## Lemma 6.26, recovery of conjugates by signed pairs of actual positive loops -/

theorem recover (h : Normal G N) (e : Errors G S N J) (w : PositiveWord a) (i : Fin a) :
    N (evalPositive G S (base J w)) ∧ N (evalPositive G S (extra J w i)) ∧
    G.mul (evalPositive G S (extra J w i)) (G.inv (evalPositive G S (base J w))) =
      conjugate G (evalPositive G S w) (evalPositive G S (err J i)) ∧
    N (conjugate G (evalPositive G S w) (evalPositive G S (err J i))) :=
  ⟨plain h e w,loaded h e w i,quotient G S J w i,(h.2 _ _).mpr (e i)⟩

def Indexes (L : List (PositiveWord a)) (Y : Fin b → PositiveWord a) :=
  ∀ w ∈ L, ∃ j, Y j = w

theorem signed (idx : Indexes (alphabet J ws) Y)
    (hw : w ∈ ws) (i : Fin a) :
    ∃ p : SignedWord b, p.length ≤ 2 ∧ ∀ n (G : FinGroup n) (S : Fin a → Fin n),
      evalWord G (fun j => evalPositive G S (Y j)) p =
        conjugate G (evalPositive G S w) (evalPositive G S (err J i)) := by
  obtain ⟨first,second⟩ := contains J hw
  obtain ⟨j,hj⟩ := idx _ (second i)
  rcases first with rfl|mem
  · refine ⟨[(j,true)],(by decide : 1 ≤ 2),?_⟩
    intro n G S
    change G.mul (evalPositive G S (Y j)) G.one = conjugate G G.one _
    rw [hj,empty,G.mul_one,conjugate_one]
  obtain ⟨k,hk⟩ := idx _ mem
  refine ⟨[(j,true),(k,false)],Nat.le_refl 2,?_⟩
  intro n G S
  change G.mul (evalPositive G S (Y j)) (G.mul (G.inv (evalPositive G S (Y k))) G.one) = _
  rw [hj,hk,G.mul_one,quotient]

theorem repair (idx : Indexes (alphabet J ws) Y) (nil : [] ∈ ws)
    (P : Fin b → PositiveWord a) (i : Fin a) :
    ∃ j, ∀ n (G : FinGroup n) (S : Fin a → Fin n),
      (∀ z, G.mul (evalPositive G S (Y z)) (evalPositive G S (P z)) = G.one) →
        G.mul (S i) (evalPositive G S (J i ++ P j)) = G.one := by
  obtain ⟨j,e⟩ := idx _ ((contains J nil).2 i)
  refine ⟨j,?_⟩
  intro n G S good
  have h := good j
  rw [e] at h
  exact correct _ h

end

end SWP.Loops
