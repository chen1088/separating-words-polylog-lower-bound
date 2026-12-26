import SWP.S03GroupWords.SimpleGroups.IntervalPositions

/-! # Generation on a logarithmic interval -/

namespace SWP.Interval
open SWP.PositiveWalk SWP.Sampling SWP.Counting
variable {n D l r a b t p q : Nat} {G : FinGroup n} {P Q : Fin n → Prop}

section
variable {H : Int → Fin n → Prop} [∀ i, DecidablePred (H i)] {s : FinBij n}

theorem progress (h : Shift G H s) (full : Full G H) (i : Int) (q : Nat) :
    (∀ x, Span G H i q x) ∨ 2^q ≤ coreCard (Span G H i q) := by
  induction q with
  | zero => exact Or.inr (card_pos (subgroup G H i 0).1)
  | succ q ih =>
    have sub := fun x => mono (H:=H) (i:=i) G (Nat.le_succ q) x
    rcases ih with complete|size
    · exact Or.inl fun x => sub x (complete x)
    rcases casesOf (fun x => Span G H i (q+1) x ∧ ¬Span G H i q x) with ⟨x,hx,no⟩|stop
    · rw [Nat.pow_succ, Nat.mul_comm (2^q)]
      exact Or.inr (Nat.le_trans (Nat.mul_le_mul_left 2 size)
        (strictSubgroup_half_card G _ _ (subgroup _ _ _ _) (subgroup _ _ _ _) sub x hx no))
    · have fixed := h.fixed full (i:=i) (q:=q) (fun x hx =>
        Decidable.byContradiction (fun e => stop x ⟨hx,e⟩))
      exact Or.inl fun x => sub x (fixed x)

/-- Strengthening of 3.10. With t satisfying |H| ≤ 2^t even t slots
suffice. In the extreme case the t strict doublings already exhaust H. -/
theorem generate (h : Shift G H s) (full : Full G H) (bound : n ≤ 2^t)
    (i : Int) : ∀ x, Span G H i t x := by
  rcases progress h full i t with all|size
  · exact all
  intro x
  by_cases e : Span G H i t x
  · exact e
  have lt := card_lt (Q := fun _ => True) (fun _ _ => True.intro) True.intro e
  rw [card_full (fun _ => True.intro)] at lt
  exact (Nat.not_lt_of_le (Nat.le_trans bound size) lt).elim

/-- Lemma 3.10 for exactly the interval length used by the reader. -/
theorem generation (h : Shift G H s) (full : Full G H) (bound : n ≤ 2^t)
    (i : Int) (x) : Span G H i (1+t) x :=
  mono G (Nat.le_add_left t 1) x (generate h full bound i x)

end

section
variable {s : FinBij n} {H : Int → Fin n → Prop} [∀ i, DecidablePred (H i)]

/-! ## Transporting signed diameter through the shift -/

def back (s : FinBij n) : FinBij n :=
  ⟨s.invFun,s.toFun,s.right_inv,s.left_inv⟩

theorem cancel (s : FinBij n) {x y} (e : s.toFun x = s.toFun y) : x = y := by
  have h := congrArg s.invFun e
  rwa [s.right_inv, s.right_inv] at h

theorem Auto.backwards (h : Auto G s) : Auto G (back s) := by
  unfold back
  refine ⟨?_,?_,?_⟩
  · apply cancel s
    dsimp only
    rw [s.left_inv,h.one]
  · intro x y
    apply cancel s
    dsimp only
    rw [s.left_inv,h.mul,s.left_inv,s.left_inv]
  · intro x
    apply cancel s
    dsimp only
    rw [s.left_inv,h.inv,s.left_inv]

def push (s : FinBij n) (w : SignedWord n) := w.map fun i => (s.toFun i.1,i.2)

theorem Auto.push_word (h : Auto G s) (w : SignedWord n) :
    evalWord G id (push s w) = s.toFun (evalWord G id w) := by
  induction w with
  | nil => exact h.one.symm
  | cons i w ih =>
    obtain ⟨x,b⟩ := i
    cases b with
    | true =>
      change G.mul (s.toFun x) (evalWord G id (push s w)) = s.toFun (G.mul x (evalWord G id w))
      rw [ih, h.mul]
    | false =>
      change G.mul (G.inv (s.toFun x)) (evalWord G id (push s w)) =
        s.toFun (G.mul (G.inv x) (evalWord G id w))
      rw [ih, h.mul, h.inv]

theorem Auto.transport (h : Auto G s) (send : ∀ x, P x → Q (s.toFun x)) (w : Width G P D) :
    Width G Q D := by
  intro y
  obtain ⟨u,len,ok,e⟩ := w (s.invFun y)
  refine ⟨push s u,?_,?_,?_⟩
  · rw [push, List.length_map]
    exact len
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Sweep.mem_map_cases hj
    exact send _ (ok i hi)
  · rw [h.push_word,e,s.left_inv]

theorem Shift.window (h : Shift G H s) (i : Int) (x) :
    Union (series H i) 0 l x ↔ Union (series H (i+1)) 0 l (s.toFun x) := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    change H (move (i+1) _) _
    rw [move_one]
    exact (h.next _ _).mp hj
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    change H (move (i+1) _) _ at hj
    rw [move_one] at hj
    exact (h.next _ _).mpr hj

theorem Shift.width (h : Shift G H s) (w : Width G (Union (series H 1) 0 l) D) (i : Int) :
    Windows G (series H i) l D := by
  let A := fun j => Width G (Union (series H j) 0 l) D
  have step (j) : A j ↔ A (j+1) := by
    refine ⟨h.auto.transport (fun x => (h.window j x).mp),h.auto.backwards.transport ?_⟩
    intro y hy
    apply (h.window _ _).mpr
    change Union _ _ _ (s.toFun (s.invFun y))
    rwa [s.left_inv]
  intro p
  have atp := (along A step 1 (move i p)).mp w
  have widen : ∀ x, Union (series H (move i p)) 0 l x → Union (series H i) p l x := by
    rintro x ⟨j,hj⟩
    refine ⟨j,?_⟩
    rw [Nat.zero_add] at hj
    change H (move i (p+j.val)) x
    rw [move_add]
    exact hj
  intro y
  obtain ⟨u,len,ok,e⟩ := atp y
  exact ⟨u,len,fun j hj => widen _ (ok _ hj),e⟩

end

section
variable {m : Nat}

/-! ## The concrete integer conjugation orbit -/

def prev : Int → Int
  | .ofNat 0 => .negSucc 0
  | .ofNat (k+1) => .ofNat k
  | .negSucc k => .negSucc (k+1)

theorem prev_add (i : Int) : prev i + 1 = i := by
  cases i with
  | ofNat k => cases k <;> rfl
  | negSucc k => rfl

def power (T : FinGroup m) (x : Fin m) : Int → Fin m
  | .ofNat k => Affine.gp T x k
  | .negSucc k => T.inv (Affine.gp T x (k+1))

theorem power_add (T : FinGroup m) (x : Fin m) (i : Int) :
    power T x (i+1) = T.mul x (power T x i) := by
  cases i with
  | ofNat k =>
    change Affine.gp T x (k+1) = T.mul x (Affine.gp T x k)
    rw [Nat.add_comm, Affine.gp_add, Affine.gp_one]
  | negSucc k =>
    have eq : power T x (Int.negSucc k + 1) = T.inv (Affine.gp T x k) := by
      cases k with
      | zero => exact (inv_one T).symm
      | succ k => rfl
    rw [eq,power,Affine.gp,inv_mul_rev,← T.mul_assoc,T.mul_inv,T.one_mul]

/-- The x-coordinate of B_i(z). -/
def B (T : FinGroup m) (i : Int) (z x : Fin m) :=
  conjugate T (power T x i) z

theorem B_next (T : FinGroup m) (i : Int) (z x : Fin m) :
    B T (i+1) z x = conjugate T x (B T i z x) := by
  unfold B
  rw [power_add,conjugate_mul]

/-- A faithful numbering of a subgroup of the direct power. -/
structure Tuple (G : FinGroup n) (T : FinGroup m) (E : Fin m → Fin n → Fin m) : Prop where
  one : ∀ t, E t G.one = T.one
  mul : ∀ t x y, E t (G.mul x y) = T.mul (E t x) (E t y)
  inv : ∀ t x, E t (G.inv x) = T.inv (E t x)
  inj : ∀ x y, (∀ t, E t x = E t y) → x = y

def Image (T : FinGroup m) (E : Fin m → Fin n → Fin m) (C : Fin m → Prop)
    (i : Int) (x : Fin n) := ∃ z, C z ∧ ∀ t, E t x = B T i z t

instance imageDec (T : FinGroup m) (E : Fin m → Fin n → Fin m)
    (C : Fin m → Prop) [DecidablePred C] (i : Int) : DecidablePred (Image T E C i) :=
  fun x => existsDec (fun z => C z ∧ ∀ t, E t x = B T i z t)

def Realizes (T : FinGroup m) (E : Fin m → Fin n → Fin m) (C : Fin m → Prop) :=
  ∀ i z, C z → ∃ x, ∀ t, E t x = B T i z t

def Rel (T : FinGroup m) (E : Fin m → Fin n → Fin m) (x y : Fin n) :=
  ∀ t, E t y = conjugate T t (E t x)

end

section
variable {m : Nat} {T : FinGroup m} {E : Fin m → Fin n → Fin m} {C : Fin m → Prop}
  {x y u v : Fin n}

/-! ## Conjugation restricts to an automorphism on the generated subgroup -/

theorem Tuple.unit (e : Tuple G T E) : Rel T E G.one G.one := by
  intro t
  rw [e.one, conjugate_identity]

theorem Tuple.times (e : Tuple G T E) (xy : Rel T E x y) (uv : Rel T E u v) :
    Rel T E (G.mul x u) (G.mul y v) := by
  intro t
  rw [e.mul,e.mul,xy t,uv t,conjugate_product]

theorem Tuple.invert (e : Tuple G T E) (xy : Rel T E x y) : Rel T E (G.inv x) (G.inv y) := by
  intro t
  rw [e.inv,e.inv,xy t,conjugate_inverse]

theorem Tuple.unique (e : Tuple G T E) (xy : Rel T E x y) (xv : Rel T E x v) : y = v :=
  e.inj y v fun t => (xy t).trans (xv t).symm

theorem Tuple.unique_left (e : Tuple G T E) (xy : Rel T E x y) (uy : Rel T E u y) : x = u := by
  apply e.inj
  intro t
  have h := congrArg (conjugate T (T.inv t)) ((xy t).symm.trans (uy t))
  rwa [← conjugate_mul, ← conjugate_mul, T.inv_mul, conjugate_one, conjugate_one] at h

theorem forward (real : Realizes T E C) (i : Int) (hx : Image T E C i x) :
    ∃ y, Image T E C (i+1) y ∧ Rel T E x y := by
  obtain ⟨z,hz,hx⟩ := hx
  obtain ⟨y,hy⟩ := real (i+1) z hz
  refine ⟨y,⟨z,hz,hy⟩,?_⟩
  intro t
  rw [hy,hx,B_next]

theorem reverse (real : Realizes T E C) (i : Int) (hy : Image T E C (i+1) y) :
    ∃ x, Image T E C i x ∧ Rel T E x y := by
  obtain ⟨z,hz,hy⟩ := hy
  obtain ⟨x,hx⟩ := real i z hz
  refine ⟨x,⟨z,hz,hx⟩,?_⟩
  intro t
  rw [hy,hx,B_next]

/-- Conjugation by the diagonal tuple preserves the generated group in
both directions, even if the diagonal tuple itself is outside the group. -/
theorem Tuple.restrict (e : Tuple G T E) (real : Realizes T E C)
    (full : Full G (Image T E C)) : ∃ s, Shift G (Image T E C) s := by
  have f : ∀ x, ∃ y, Rel T E x y := by
    apply full (fun x => ∃ y, Rel T E x y)
    · refine ⟨⟨G.one,e.unit⟩,?_,?_⟩
      · rintro _ _ ⟨_,k⟩ ⟨_,l⟩
        exact ⟨_,e.times k l⟩
      · rintro _ ⟨_,k⟩
        exact ⟨_,e.invert k⟩
    · intro i x hx
      obtain ⟨y,_,hy⟩ := forward real i hx
      exact ⟨y,hy⟩
  have b : ∀ y, ∃ x, Rel T E x y := by
    apply full (fun y => ∃ x, Rel T E x y)
    · refine ⟨⟨G.one,e.unit⟩,?_,?_⟩
      · rintro _ _ ⟨_,k⟩ ⟨_,l⟩
        exact ⟨_,e.times k l⟩
      · rintro _ ⟨_,k⟩
        exact ⟨_,e.invert k⟩
    · intro i y hy
      rw [← prev_add i] at hy
      obtain ⟨x,_,hx⟩ := reverse real (prev i) hy
      exact ⟨x,hx⟩
  obtain ⟨a,ha⟩ := CosetWords.finite_selection (Rel T E) f
  obtain ⟨c,hc⟩ := CosetWords.finite_selection (fun y x => Rel T E x y) b
  let s : FinBij n := ⟨a,c, fun y => e.unique (ha (c y)) (hc y),
    fun x => e.unique_left (hc (a x)) (ha x)⟩
  refine ⟨s,⟨e.unique (ha _) e.unit,fun x y => e.unique (ha _) (e.times (ha x) (ha y)),
    fun x => e.unique (ha _) (e.invert (ha x))⟩,?_⟩
  intro i x
  constructor
  · intro hx
    obtain ⟨y,hy,r⟩ := forward real i hx
    change Image T E C (i+1) (a x)
    exact (e.unique r (ha x)) ▸ hy
  · intro hy
    obtain ⟨u,hu,r⟩ := reverse real i hy
    exact (e.unique_left r (ha x)) ▸ hu

end

section
variable {m : Nat} {T : FinGroup m} {E : Fin m → Fin n → Fin m} {C : Fin m → Prop}

/-! ## Recovering the common ordered list of constants -/

/-- Multiply B_i(c_0) through B_{i+q-1}(c_{q-1}) in increasing order. -/
def ordered (T : FinGroup m) (i : Int) : (q : Nat) → (Fin q → Fin m) → Fin m → Fin m
  | 0, _, _ => T.one
  | q+1, c, t =>
    T.mul (ordered T i q (fun j => c j.castSucc) t) (B T (move i q) (c (Fin.last q)) t)

theorem ordered_congr (T : FinGroup m) (i : Int) {c d : Fin q → Fin m} (eq : ∀ j, c j = d j)
    (t : Fin m) : ordered T i q c t = ordered T i q d t := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [ordered,ordered,eq (Fin.last q),ih (fun j => eq j.castSucc)]

theorem last (c : Fin q → Fin m) (x : Fin m) :
    Catalog.snoc c x (Fin.last q) = x := by
  unfold Catalog.snoc
  rw [dite_eq_right (show ¬(Fin.last q).val < q from Nat.lt_irrefl q)]

theorem earlier (c : Fin q → Fin m) (x : Fin m) (j : Fin q) :
    Catalog.snoc c x j.castSucc = c j := by
  unfold Catalog.snoc
  rw [dite_eq_left (show j.castSucc.val < q from j.isLt)]
  rfl

theorem extend (c : Fin q → Fin m) (ok : ∀ j, C (c j)) (x : Fin m) (hx : C x) :
    ∀ j, C (Catalog.snoc c x j) := by
  intro j
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with e|lt
  · rw [show j = Fin.last q from Fin.ext e,last]
    exact hx
  · have eq := earlier c x ⟨j.val,lt⟩
    exact eq.symm ▸ ok ⟨j.val,lt⟩

theorem unpack [DecidablePred C] (e : Tuple G T E) (i : Int) (x)
    (hx : Product G (series (Image T E C) i) 0 q x) :
    ∃ c : Fin q → Fin m, (∀ j, C (c j)) ∧ ∀ t, ordered T i q c t = E t x := by
  induction q generalizing x with
  | zero =>
    change x = G.one at hx
    subst x
    exact ⟨fun _ => T.one,fun j => (Nat.not_lt_zero _ j.isLt).elim,fun t => (e.one t).symm⟩
  | succ q ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rw [Nat.zero_add] at hz
    obtain ⟨u,hu,eq⟩ := hz
    obtain ⟨c,ok,val⟩ := ih y hy
    refine ⟨Catalog.snoc c u,extend c ok u hu,?_⟩
    intro t
    rw [ordered, ordered_congr T i (earlier c u), last, val, e.mul, eq]

end

/-! ## Prescribing simultaneous conjugates in any integer interval -/

/-- The abstract automorphism form also works for products with a shift
permuting the factors. Only the diameter at the reference interval is used. -/
theorem consecutive {H : Int → Fin n → Prop} [∀ i, DecidablePred (H i)] {s : FinBij n}
    (h : Shift G H s) (one : ∀ j, H j G.one) (pos : 0 < D) (bound : n ≤ 2^t)
    (w : Width G (Union (series H 1) 0 (1+t)) D) (i : Int) (g : Fin n) :
    Product G (series H i) 0 (4*D*(1+t)^2) g := by
  rw [Nat.pow_succ, Nat.pow_one, ← Nat.mul_assoc]
  exact slots (fun _ => one _) pos (h.width w i) bound 0 g

/-- Lemma 3.11 on the numbered group generated by the simultaneous
conjugates. The constants work together for every element of T. -/
theorem orbit {m : Nat} {T : FinGroup m} {E : Fin m → Fin n → Fin m}
    {C : Fin m → Prop} [DecidablePred C]
    (e : Tuple G T E) (sub : FiniteSubgroup T C) (real : Realizes T E C)
    (full : Full G (Image T E C)) (pos : 0 < D) (bound : n ≤ 2^t)
    (w : Width G (Union (series (Image T E C) 1) 0 (1+t)) D)
    (i j : Int) (z : Fin m) (hz : C z) :
    ∃ c : Fin (4*D*(1+t)^2) → Fin m, (∀ r, C (c r)) ∧
      ∀ x, ordered T i _ c x = B T j z x := by
  obtain ⟨s,h⟩ := e.restrict real full
  obtain ⟨g,hg⟩ := real j z hz
  have one (k : Int) : Image T E C k G.one :=
    ⟨T.one,sub.1,fun x => (e.one x).trans (conjugate_identity T _).symm⟩
  obtain ⟨c,ok,val⟩ := unpack e i g (consecutive h one pos bound w i g)
  exact ⟨c,ok,fun x => (val x).trans (hg x)⟩

end SWP.Interval
