import SWP.S02Identities.Diagonal
import SWP.S02Identities.FiniteTables

/-! Graph part of lem:width. A separated family uses arbitrary indices;
    the new index type I × Bool makes doubling exact and needs no choice. -/

namespace SWP.Width

section
variable {V I : Type} {E : V → V → Prop}

inductive Path (E : V → V → Prop) (s : V) : V → Prop where
  | here : Path E s s
  | step {u v} : Path E s u → E u v → Path E s v

theorem Path.trans {s t u : V} (h : Path E s t) (g : Path E t u) : Path E s u := by
  induction g with
  | here => exact h
  | step _ e ih => exact .step ih e

def Together (E : V → V → Prop) (s t : V) := Path E s t ∧ Path E t s

theorem Together.trans {s t u : V} (a : Together E s t) (b : Together E t u) :
    Together E s u := ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem Together.flip {s t : V} (a : Together E s t) : Together E t s := ⟨a.2,a.1⟩

def One (E : V → V → Prop) (s t : V) := s = t ∨ E s t
def Two (E : V → V → Prop) (s t : V) := ∃ u, One E s u ∧ One E u t
def Three (E : V → V → Prop) (s t : V) := ∃ u, Two E s u ∧ One E u t

def Apart (E : V → V → Prop) (s t : V) := ∀ z, Three E s z → Three E t z → False

theorem One.path {s t : V} (h : One E s t) : Path E s t := by
  rcases h with rfl | e
  · exact .here
  · exact .step .here e

theorem Two.path {s t : V} (h : Two E s t) : Path E s t := by
  obtain ⟨u,a,b⟩ := h
  exact a.path.trans b.path

theorem Two.three {s t : V} (h : Two E s t) : Three E s t := ⟨t,h,.inl rfl⟩

theorem hereTwo (s : V) : Two E s s := ⟨s,.inl rfl,.inl rfl⟩

/-- Follow a path until it first leaves the one-step ball. -/
theorem first_exit [DecidableRel E] [DecidableEq V] {s t : V} (h : Path E s t) :
    One E s t ∨ ∃ z, Two E s z ∧ ¬ One E s z ∧ Path E z t := by
  induction h with
  | here => exact .inl (.inl rfl)
  | @step u v _ e ih =>
    rcases ih with near | ⟨z,hz,out,rest⟩
    · by_cases hv : s = v ∨ E s v
      · exact .inl hv
      · exact .inr ⟨v,⟨u,near,.inr e⟩,hv,.here⟩
    · exact .inr ⟨z,hz,out,.step rest e⟩

theorem partner [DecidableRel E] [DecidableEq V] {s t : V} (c : Together E s t)
    (a : Apart E s t) : ∃ z, Two E s z ∧ ¬ One E s z ∧ Together E s z := by
  rcases first_exit c.1 with near | ⟨z,hz,out,rest⟩
  · exact (a t ⟨s,hereTwo s,near⟩ (hereTwo t).three).elim
  · exact ⟨z,hz,out,hz.path,rest.trans c.2⟩

/-- An indexed separated set in one strongly connected component. -/
def Separated (E : V → V → Prop) (f : I → V) : Prop :=
  (∀ i j, Together E (f i) (f j)) ∧
  ∀ i j, One E (f i) (f j) → One E (f j) (f i) → i = j

/-- The two vertices associated with an index both lie in its two-ball.
    Mutual one-step reachability therefore forces equality of indices. -/
theorem double (f z : I → V) (conn : ∀ i j, Together E (f i) (f j))
    (apart : ∀ i j, i ≠ j → Apart E (f i) (f j))
    (pairs : ∀ i, Two E (f i) (z i) ∧ ¬ One E (f i) (z i) ∧ Together E (f i) (z i))
    [DecidableEq I] : ∃ F : I × Bool → V, Separated E F := by
  let F : I × Bool → V := fun p => if p.2 then z p.1 else f p.1
  have localF (p : I × Bool) : Two E (f p.1) (F p) ∧ Together E (f p.1) (F p) := by
    rcases p with ⟨i,b⟩
    cases b with
    | false => exact ⟨hereTwo _,.here,.here⟩
    | true => exact ⟨(pairs i).1,(pairs i).2.2⟩
  refine ⟨F,?_,?_⟩
  · intro p q
    exact (localF p).2.flip.trans ((conn p.1 q.1).trans (localF q).2)
  · intro p q forward backward
    have same : p.1 = q.1 := by
      by_cases eq : p.1 = q.1
      · exact eq
      · exact (apart _ _ eq (F q) ⟨F p,(localF p).1,forward⟩ (localF q).1.three).elim
    rcases p with ⟨i,b⟩
    rcases q with ⟨j,c⟩
    change i = j at same
    cases same
    cases b <;> cases c
    · rfl
    · exact ((pairs i).2.1 forward).elim
    · exact ((pairs i).2.1 backward).elim
    · rfl

/-- Finite choice, with a concrete list of indices and no classical axioms. -/
theorem select [DecidableEq I] (xs : List I) (f : I → V) (P : I → V → Prop)
    (h : ∀ i, ∃ z, P i z) : ∃ g : I → V, ∀ i, i ∈ xs → P i (g i) := by
  induction xs with
  | nil =>
    refine ⟨f,?_⟩
    intro i hi
    cases hi
  | cons a xs ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨z,hz⟩ := h a
    refine ⟨fun i => if i = a then z else g i,?_⟩
    intro i hi
    change P i (if i = a then z else g i)
    by_cases e : i = a
    · rw [ite_eq_left e, e]
      exact hz
    · rw [ite_eq_right e]
      cases hi with
      | head => exact (e rfl).elim
      | tail _ ht => exact hg i ht

/-- Geometric doubling, with disjoint 3-balls as the interface to the sweep. -/
theorem doubling [DecidableRel E] [DecidableEq V] [DecidableEq I]
    (xs : List I) (all : ∀ i, i ∈ xs) (f : I → V)
    (other : ∀ i : I, ∃ j, i ≠ j)
    (conn : ∀ i j, Together E (f i) (f j))
    (apart : ∀ i j, i ≠ j → Apart E (f i) (f j)) :
    ∃ F : I × Bool → V, Separated E F := by
  have h (i : I) : ∃ z, Two E (f i) z ∧ ¬ One E (f i) z ∧ Together E (f i) z := by
    obtain ⟨j,ne⟩ := other i
    exact partner (conn i j) (apart i j ne)
  obtain ⟨z,hz⟩ := select xs f (fun i v => Two E (f i) v ∧ ¬ One E (f i) v ∧ Together E (f i) v) h
  exact double f z conn apart (fun i => hz i (all i))

end

section
variable {V I : Type} {E D : V → V → Prop}

/-! How a covering sweep transports a separated family into the old graph. -/

theorem Path.expand {s t : V} (h : Path D s t) (le : ∀ x y, D x y → Path E x y) :
    Path E s t := by
  induction h with
  | here => exact .here
  | step _ e ih => exact ih.trans (le _ _ e)

theorem Path.incoming {s t : V} (h : Path D s t) : s = t ∨ ∃ u, D u t := by
  cases h with
  | here => exact .inl rfl
  | step _ e => exact .inr ⟨_,e⟩

theorem Path.iterate (F : V → V) (hf : ∀ x, Path E x (F x)) (x : V) (n : Nat) :
    Path E x (walk F x n) := by
  induction n with
  | zero => exact .here
  | succ n ih => exact ih.trans (hf _)

/-- If two heavy prefix images share a 3-neighbour, the covering list
    gives an edge after the suffix and a suitable number of full sweeps. -/
theorem insert_edge (U R : V → V) (H : V → Prop) (L : (V → V) → Prop)
    (N : Nat) (heavy : ∀ s, H (U s))
    (cover : ∀ s t z, H s → H t → Three E s z → Three E t z → ∃ v, L v ∧ v s = t)
    (insert : ∀ s v b, L v → N ≤ b → b < N+N →
      D s (walk (fun p => R (U p)) (R (v (U s))) b))
    (s t z : V) (hs : Three E (U s) z) (ht : Three E (U t) z)
    (loop : ∃ b, N ≤ b ∧ b < N+N ∧ walk (fun p => R (U p)) (R (U t)) b = t) : D s t := by
  obtain ⟨v,hv,he⟩ := cover _ _ z (heavy s) (heavy t) hs ht
  obtain ⟨b,lo,hi,eq⟩ := loop
  have edge := insert s v b hv lo hi
  rw [he,eq] at edge
  exact edge

/-- `lem:width` at one split of the sweep. The window premise is supplied
    separately for points in the image of the Nth power. -/
theorem sweep_doubling [DecidableRel E] [DecidableEq V] [DecidableEq I]
    (xs : List I) (all : ∀ i, i ∈ xs) (other : ∀ i : I, ∃ j, i ≠ j)
    (f : I → V) (sep : Separated D f)
    (U R : V → V) (H : V → Prop) (L : (V → V) → Prop) (N : Nat)
    (old : ∀ s t, D s t → Path E s t)
    (prefixPath : ∀ s, Path E s (U s)) (suffixPath : ∀ s, Path E s (R s))
    (heavy : ∀ s, H (U s))
    (cover : ∀ s t z, H s → H t → Three E s z → Three E t z → ∃ v, L v ∧ v s = t)
    (insert : ∀ s v b, L v → N ≤ b → b < N+N →
      D s (walk (fun p => R (U p)) (R (v (U s))) b))
    (window : ∀ u t, D u t → ∃ b, N ≤ b ∧ b < N+N ∧
      walk (fun p => R (U p)) (R (U t)) b = t) : ∃ F : I × Bool → V, Separated E F := by
  have loop (i : I) : ∃ b, N ≤ b ∧ b < N+N ∧
      walk (fun p => R (U p)) (R (U (f i))) b = f i := by
    obtain ⟨j,ne⟩ := other i
    rcases (sep.1 j i).1.incoming with eq | ⟨u,e⟩
    · exact (ne (sep.2 i j (.inl eq.symm) (.inl eq))).elim
    · exact window u _ e
  have back (i : I) : Path E (U (f i)) (f i) := by
    obtain ⟨b,_,_,eq⟩ := loop i
    have p := Path.iterate (fun x => R (U x))
      (fun x => (prefixPath x).trans (suffixPath (U x))) (R (U (f i))) b
    rw [eq] at p
    exact (suffixPath _).trans p
  have conn (i j : I) : Path E (U (f i)) (U (f j)) :=
    (back i).trans (((sep.1 i j).1.expand old).trans (prefixPath _))
  refine doubling xs all (fun i => U (f i)) other (fun i j => ⟨conn i j,conn j i⟩) ?_
  intro i j ne z left right
  have forward := insert_edge U R H L N heavy cover insert _ _ z left right (loop j)
  have reverse := insert_edge U R H L N heavy cover insert _ _ z right left (loop i)
  exact ne (sep.2 i j (.inr forward) (.inr reverse))

end

section
variable {V : Type}

/-- Shifting a repeated pair of iterates by the same amount preserves equality. -/
theorem cycle_at_image {N : Nat} (label : V → Fin N)
    (faithful : ∀ x y, label x = label y → x = y) (F : V → V) (s : V) :
    ∃ d, 0 < d ∧ d ≤ N ∧ walk F (walk F s N) d = walk F s N := by
  obtain ⟨i,j,lt,hj,e⟩ := repetition N (fun i => (label (walk F s i)).val)
    (fun i _ => (label (walk F s i)).isLt)
  have eq : walk F s i = walk F s j := faithful _ _ (Fin.ext e)
  obtain ⟨d,hd⟩ := gap (Nat.le_of_lt lt)
  obtain ⟨r,hr⟩ := gap (Nat.le_trans (Nat.le_of_lt lt) hj)
  have pos : 0 < d := by
    cases d with
    | zero => rw [← hd] at lt; exact (Nat.lt_irrefl i lt).elim
    | succ d => exact Nat.zero_lt_succ d
  have small : d ≤ N := by
    have b := Nat.le_add_right d i
    rw [Nat.add_comm d,hd] at b
    exact Nat.le_trans b hj
  refine ⟨d,pos,small,?_⟩
  rw [← walk_add, ← hr, Nat.add_right_comm, hd, walk_add F s j r, ← eq, ← walk_add]

/-- Move a window forward one step. A witness on the departing left boundary
    can be advanced by one period. This avoids division and choice. -/
theorem slide (F : V → V) (t : V) (d : Nat) (pos : 0 < d) (cycle : walk F t d = t)
    (n : Nat) : ∃ b, n ≤ b ∧ b < n+d ∧ walk F (F t) b = t := by
  induction n with
  | zero =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ r =>
      refine ⟨r,Nat.zero_le _,?_,?_⟩
      · rw [Nat.zero_add]; exact Nat.lt_succ_self r
      · have e := walk_add F t 1 r
        rw [Nat.add_comm 1] at e
        exact e.symm.trans cycle
  | succ n ih =>
    obtain ⟨b,lo,hi,he⟩ := ih
    cases Nat.eq_or_lt_of_le lo with
    | inl eq =>
      subst b
      refine ⟨n+d,?_,Nat.add_lt_add_right (Nat.lt_succ_self n) d,?_⟩
      · exact Nat.add_le_add_left pos n
      · rw [walk_add,he,cycle]
    | inr lt =>
      exact ⟨b,lt,Nat.lt_of_lt_of_le hi (Nat.add_le_add_right (Nat.le_succ n) d),he⟩

theorem return_window {N : Nat} (label : V → Fin N)
    (faithful : ∀ x y, label x = label y → x = y) (F : V → V) (s : V) :
    ∃ b, N ≤ b ∧ b < N+N ∧ walk F (F (walk F s N)) b = walk F s N := by
  obtain ⟨d,hp,hd,hc⟩ := cycle_at_image label faithful F s
  obtain ⟨b,lo,hi,he⟩ := slide F _ d hp hc N
  exact ⟨b,lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hd N),he⟩

end

section
variable {V : Type} {E D : V → V → Prop} {m N : Nat}

/-! Iterating separated-family doubling to complete the components. -/

def Wide (E : V → V → Prop) (m : Nat) := ∃ f : Fin m → V, Separated E f

theorem no_excess (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    (big : N < m) (w : Wide E m) : False := by
  obtain ⟨f,h⟩ := w
  let g := fun i : Nat => if hi : i < m then (label (f ⟨i,hi⟩)).val else 0
  have small (i : Nat) (hi : i ≤ N) : g i < N := by
    unfold g
    rw [dite_eq_left (Nat.lt_of_le_of_lt hi big)]
    exact (label _).isLt
  obtain ⟨i,j,lt,hj,eq⟩ := repetition N g small
  have jlt := Nat.lt_of_le_of_lt hj big
  have ilt := Nat.lt_trans lt jlt
  unfold g at eq
  rw [dite_eq_left ilt,dite_eq_left jlt] at eq
  have e : f ⟨i,ilt⟩ = f ⟨j,jlt⟩ := faithful _ _ (Fin.ext eq)
  have he : i = j := congrArg (fun p : Fin m => p.val) (h.2 _ _ (.inl e) (.inl e.symm))
  rw [he] at lt
  exact Nat.lt_irrefl _ lt

private def offset : Nat → Nat → Nat
  | 0, b => b
  | a+1, b => offset a b.pred

def Doubles (E D : V → V → Prop) := ∀ m, 2 ≤ m → Wide D m → Wide E (m+m)

inductive Chain (E : V → V → Prop) : Nat → (V → V → Prop) → Prop where
  | start : Chain E 0 E
  | next {n : Nat} {A B : V → V → Prop} : Chain E n A → Doubles A B → Chain E (n+1) B

/-- twos n m = 2^n times m. -/
def twos : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => twos n (m+m)

theorem Chain.grow {r : Nat} (h : Chain E r D) (hm : 2 ≤ m) (w : Wide D m) :
    Wide E (twos r m) := by
  induction h generalizing m with
  | start => exact w
  | next _ step ih => exact ih (Nat.le_trans hm (Nat.le_add_right _ _)) (step _ hm w)

private theorem two (i : Fin 2) : i.val = 0 ∨ i.val = 1 := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with
  | inl e => exact .inr e
  | inr h => exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))

private theorem missing {s t : V} (conn : Together D s t) (ne : s ≠ t) (no : ¬ D s t) :
    Wide D 2 := by
  let f := fun i : Fin 2 => if i.val = 0 then s else t
  have localC (i : Fin 2) : Together D s (f i) := by
    unfold f
    by_cases e : i.val = 0
    · rw [ite_eq_left e]; exact ⟨.here,.here⟩
    · rw [ite_eq_right e]; exact conn
  have bad : ¬ One D s t := fun h => h.elim ne no
  refine ⟨f,fun i j => (localC i).flip.trans (localC j),?_⟩
  intro i j a b
  change One D (f i) (f j) at a
  change One D (f j) (f i) at b
  unfold f at a b
  rcases two i with hi | hi <;> rcases two j with hj | hj
  · exact Fin.ext (hi.trans hj.symm)
  · rw [hi,hj] at a; exact (bad a).elim
  · rw [hi,hj] at b; exact (bad b).elim
  · exact Fin.ext (hi.trans hj.symm)

/-- Once 2^(r+1) exceeds the number of vertices no missing internal edge
    can survive r width-halving transitions. -/
theorem complete_components [DecidableRel D] {r : Nat}
    (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    (h : Chain E r D) (enough : N < twos r 2) :
    ∀ s t, Together D s t → s ≠ t → D s t := by
  intro s t c ne
  by_cases edge : D s t
  · exact edge
  · exact (no_excess label faithful enough (h.grow (Nat.le_refl 2) (missing c ne edge))).elim

end

section
variable {V : Type} {D : V → V → Prop} {s t : V}

/-! Last graph step of lem:transfer: a local return condition at a heavy
vertex suffices after all internal edges between distinct vertices exist. -/

def Closed (D : V → V → Prop) (s : V) := ∀ t, Path D s t → Path D t s

theorem Closed.forward (h : Closed D s) (p : Path D s t) : Closed D t := by
  intro z q
  exact (h z (p.trans q)).trans p

theorem closed_of_two [DecidableEq V]
    (complete : ∀ x y, Together D x y → x ≠ y → D x y)
    (back : ∀ z, Two D s z → Path D z s) : Closed D s := by
  intro t path
  induction path with
  | here => exact .here
  | @step u v p e ih =>
    have near : One D s u := by
      by_cases eq : s = u
      · exact .inl eq
      · exact .inr (complete s u ⟨p,ih⟩ eq)
    exact back v ⟨u,near,.inr e⟩

/-- The covering factor sends every vertex to a heavy one. Any prefix and
    any suffix made of graph moves are allowed. -/
theorem final_sweep [DecidableEq V] [DecidableRel D] {N r : Nat} {E : V → V → Prop}
    (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    (chain : Chain E r D) (enough : N < twos r 2)
    (H : V → Prop) (back : ∀ x, H x → ∀ z, Two D x z → Path D z x)
    (pre entry post : V → V) (hits : ∀ x, H (entry x))
    (tailPath : ∀ x, Path D x (post x)) (p : V) :
    Closed D (post (entry (pre p))) := by
  have complete := complete_components label faithful chain enough
  exact (closed_of_two complete (back _ (hits (pre p)))).forward (tailPath _)

end

end SWP.Width
