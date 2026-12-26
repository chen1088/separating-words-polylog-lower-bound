import SWP.S03GroupWords.Classical.Minimal

/-! # Translation boundary and the triangle inequality for Lemma 3.9 -/

namespace SWP.Interval
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Probability (sumFin sumFin_congr sumFin_add sumFin_const sumFin_mono)
variable {n D l r b t p q : Nat} {G : FinGroup n} {P Q : Fin n → Prop}

section

def right (G : FinGroup n) (u : Fin n) : FinBij n where
  toFun x := G.mul x u
  invFun x := G.mul x (G.inv u)
  left_inv x := by rw [G.mul_assoc, G.inv_mul, G.mul_one]
  right_inv x := by rw [G.mul_assoc, G.mul_inv, G.mul_one]

def left (G : FinGroup n) (u : Fin n) : FinBij n where
  toFun x := G.mul u x
  invFun x := G.mul (G.inv u) x
  left_inv x := by rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  right_inv x := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]

def loss (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] (u : Fin n) :=
  coreCard (fun x => P x ∧ ¬P (G.mul x u))

variable [DecidablePred P] [DecidablePred Q]

theorem gains (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] (u : Fin n) :
    loss G P u = coreCard (fun x => P (G.mul x u) ∧ ¬P x) := by
  let I := fun x => P x ∧ P (G.mul x u)
  have before : coreCard I + loss G P u = coreCard P := by
    rw [← card_split (Q := I) (P := P) (fun _ h => h.1)]
    apply congrArg (fun c => coreCard I + c)
    exact card_congr (fun x => ⟨fun h => ⟨h.1, fun e => h.2 e.2⟩,
      fun h => ⟨h.1, fun e => h.2 ⟨h.1,e⟩⟩⟩)
  apply Nat.add_left_cancel (n := coreCard I)
  rw [before]
  have eq : coreCard P = coreCard (fun x => P (G.mul x u)) :=
    card_reindex (right G u) (fun _ => Iff.rfl)
  rw [eq, ← card_split (Q := I) (P := fun x => P (G.mul x u)) (fun _ h => h.2)]
  apply congrArg (fun c => coreCard I + c)
  exact card_congr (fun x => ⟨fun h => ⟨h.1, fun e => h.2 ⟨e,h.1⟩⟩,
    fun h => ⟨h.1, fun e => h.2 e.1⟩⟩)

theorem inverse (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] (u : Fin n) :
    loss G P (G.inv u) = loss G P u := by
  rw [gains G P u]
  apply card_reindex (right G u)
  intro x
  change P (G.mul x u) ∧ ¬P (G.mul (G.mul x u) (G.inv u)) ↔ _
  rw [G.mul_assoc, G.mul_inv, G.mul_one]

theorem triangle (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] (u v : Fin n) :
    loss G P (G.mul u v) ≤ loss G P u + loss G P v := by
  have eq : loss G P v = coreCard (fun x => P (G.mul x u) ∧ ¬P (G.mul (G.mul x u) v)) :=
    card_reindex (right G u) (fun _ => Iff.rfl)
  rw [eq]
  unfold loss coreCard
  rw [← sumFin_add]
  apply sumFin_mono
  intro x
  by_cases h : P x ∧ ¬P (G.mul x (G.mul u v))
  · rw [ite_eq_left h]
    rw [← G.mul_assoc] at h
    by_cases e : P (G.mul x u)
    · rw [ite_eq_left (And.intro e h.2)]
      exact Nat.le_add_left _ _
    · rw [ite_eq_left (And.intro h.1 e)]
      exact Nat.le_add_right _ _
  · rw [ite_eq_right h]
    exact Nat.zero_le _

end

section
variable [DecidablePred P] [DecidablePred Q]

/-! ## The exact translation average and the word bound -/

theorem complement (P : Fin n → Prop) [DecidablePred P] :
    coreCard P + coreCard (fun x => ¬P x) = n := by
  have eq := card_split (P := fun _ => True) (Q := P) (fun _ _ => True.intro)
  rw [card_full (fun _ => True.intro)] at eq
  refine Eq.trans (congrArg (fun c => coreCard P + c) ?_) eq
  exact card_congr (fun _ => ⟨fun h => ⟨True.intro,h⟩, fun h => h.2⟩)

/-- Count (x,y) with x in P and xy outside, first by x and then by y. -/
theorem average (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] :
    sumFin n (loss G P) = coreCard P * coreCard (fun x => ¬P x) := by
  unfold loss coreCard
  rw [Probability.sumFin_swap, ← Probability.sumFin_mul_right_const]
  apply sumFin_congr
  intro x
  by_cases h : P x
  · rw [ite_eq_left h, Nat.one_mul]
    symm
    exact card_reindex (P := fun z => ¬P z) (Q := fun y => P x ∧ ¬P (G.mul x y))
      (left G x) (fun _ => ⟨fun e => ⟨h,e⟩, fun e => e.2⟩)
  · rw [ite_eq_right h, Nat.zero_mul]
    exact card_zero (P := fun y => P x ∧ ¬P (G.mul x y)) (fun _ e => h e.1)

theorem gain (u : Fin n) (step : ∀ x, P x → Q (G.mul x u)) :
    loss G P u ≤ coreCard (fun x => Q x ∧ ¬P x) := by
  have eq : coreCard (fun x => Q x ∧ ¬P x) =
      coreCard (fun x => Q (G.mul x u) ∧ ¬P (G.mul x u)) :=
    card_reindex (right G u) (fun _ => Iff.rfl)
  rw [eq]
  exact card_mono fun x h => ⟨step x h.1,h.2⟩

/-- A signed word in the union is measured by the number of letters. -/
def Width (G : FinGroup n) (U : Fin n → Prop) (D : Nat) :=
  ∀ y, ∃ w : SignedWord n, w.length ≤ D ∧ (∀ i ∈ w, U i.1) ∧ evalWord G id w = y

theorem walk_bound {U : Fin n → Prop} (one : ∀ u, U u → loss G P u ≤ b)
    (w : SignedWord n) (ok : ∀ i ∈ w, U i.1) :
    loss G P (evalWord G id w) ≤ w.length*b := by
  induction w with
  | nil =>
    have zero : loss G P G.one = 0 := by
      apply card_zero
      intro x h
      exact h.2 (by rw [G.mul_one]; exact h.1)
    exact Nat.le_of_eq (zero.trans (Nat.zero_mul b).symm)
  | cons i w ih =>
    have first := one i.1 (ok i (List.Mem.head _))
    have rest := ih (fun j hj => ok j (List.Mem.tail _ hj))
    rw [List.length_cons, Nat.succ_mul w.length, Nat.add_comm]
    obtain ⟨u,e⟩ := i
    cases e with
    | true => exact Nat.le_trans (triangle _ _ u _) (Nat.add_le_add first rest)
    | false =>
      rw [← inverse G P u] at first
      exact Nat.le_trans (triangle _ _ (G.inv u) _) (Nat.add_le_add first rest)

/-! ## One-block growth and doubling by summation -/

theorem half_left (small : 2*coreCard P ≤ n) :
    n ≤ 2*coreCard (fun x => ¬P x) := by
  have le : coreCard P ≤ coreCard (fun x => ¬P x) := by
    have h := Nat.le_trans small (Nat.le_of_eq (complement P).symm)
    rw [Nat.two_mul, Nat.add_comm (coreCard P) (coreCard (fun x => ¬P x))] at h
    exact Nat.le_of_add_le_add_right h
  rw [Nat.two_mul]
  exact Nat.le_trans (Nat.le_of_eq (complement P).symm) (Nat.add_le_add_right le _)

/-- The growth inequality in one block, without division. -/
theorem grow {U : Fin n → Prop} (width : Width G U D) (sub : ∀ x, P x → Q x)
    (step : ∀ u, U u → ∀ x, P x → Q (G.mul x u)) (small : 2*coreCard P ≤ n) :
    coreCard P + 2*D*coreCard P ≤ 2*D*coreCard Q := by
  let b := coreCard (fun x => Q x ∧ ¬P x)
  have all (y : Fin n) : loss G P y ≤ D*b := by
    obtain ⟨w,len,ok,rfl⟩ := width y
    exact Nat.le_trans (walk_bound (fun u hu => gain u (step u hu)) w ok)
      (Nat.mul_le_mul_right _ len)
  have av := sumFin_mono (f := loss G P) (g := fun _ => D*b) all
  rw [average, sumFin_const] at av
  have large : coreCard P ≤ 2*D*b := by
    have h := Nat.mul_le_mul_left 2 av
    rw [Nat.mul_left_comm 2 (coreCard P), Nat.mul_left_comm 2 n,
      ← Nat.mul_assoc 2 D] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt)
    rw [Nat.mul_comm n (coreCard P)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (half_left small)) h
  rw [← card_split sub, Nat.mul_add, Nat.add_comm (coreCard P)]
  exact Nat.add_le_add_left large _

/-- A sequence satisfying the one-block estimate doubles in 2D blocks,
unless it already occupies strictly more than half of the ambient group. -/
theorem doubling (s : Nat → Nat) (pos : 0 < D) (mono : ∀ i, s i ≤ s (i+1))
    (up : ∀ i, 2*s i ≤ n → s i + 2*D*s i ≤ 2*D*s (i+1))
    (start : Nat) (small : 2*s (start+2*D) ≤ n) :
    2*s start ≤ s (start+2*D) := by
  have inc (x y : Nat) (le : x ≤ y) : s x ≤ s y := by
    induction le with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans ih (mono _)
  have line (j : Nat) (le : j ≤ 2*D) :
      j*s start + 2*D*s start ≤ 2*D*s (start+j) := by
    induction j with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.le_refl _
    | succ j ih =>
      have lt := Nat.le_of_succ_le le
      have h := inc (start+j) (start+2*D) (Nat.add_le_add_left lt _)
      have localStep := up (start+j) (Nat.le_trans (Nat.mul_le_mul_left _ h) small)
      rw [Nat.succ_mul j, Nat.add_comm (j * _), Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add (inc start _ (Nat.le_add_right _ _)) (ih lt)) localStep
  have twice := line (2*D) (Nat.le_refl _)
  rw [← Nat.mul_add, ← Nat.two_mul] at twice
  exact Nat.le_of_mul_le_mul_left twice (Nat.mul_pos (by decide) pos)

end

section

/-! ## Decidable products in a sequence of positions -/

set_option genInjectivity false in
/-- A sequence of decidable sets of group elements. -/
structure Slots (n : Nat) where
  get : Nat → Fin n → Prop
  test : ∀ i, DecidablePred (get i)

attribute [instance] Slots.test

def ContainsOne (G : FinGroup n) (S : Slots n) := ∀ i, S.get i G.one

def Union (S : Slots n) (p l : Nat) (u : Fin n) := ∃ i : Fin l, S.get (p+i.val) u

instance unionDec (S : Slots n) (p l : Nat) : DecidablePred (Union S p l) :=
  fun u => existsDec (fun i : Fin l => S.get (p+i.val) u)

def Windows (G : FinGroup n) (S : Slots n) (l D : Nat) :=
  ∀ p, Width G (Union S p l) D

/-- Elements of the ordered product over [p,p+q). -/
def Product (G : FinGroup n) (S : Slots n) (p : Nat) : Nat → Fin n → Prop
  | 0, x => x = G.one
  | q+1, x => ∃ y, Product G S p q y ∧ ∃ z, S.get (p+q) z ∧ G.mul y z = x

instance productDec (G : FinGroup n) (S : Slots n) (p : Nat) :
    (q : Nat) → DecidablePred (Product G S p q)
  | 0 => fun x => inferInstanceAs (Decidable (x = G.one))
  | q+1 => fun x =>
    let _ := productDec G S p q
    let _ : ∀ y, Decidable (∃ z, S.get (p+q) z ∧ G.mul y z = x) :=
      fun y => existsDec (fun z => S.get (p+q) z ∧ G.mul y z = x)
    existsDec (fun y => Product G S p q y ∧ ∃ z, S.get (p+q) z ∧ G.mul y z = x)

variable {S : Slots n}

theorem join {x y : Fin n} (hx : Product G S p q x) (hy : Product G S (p+q) r y) :
    Product G S p (q+r) (G.mul x y) := by
  induction r generalizing y with
  | zero =>
    change y = G.one at hy
    rw [hy, G.mul_one]
    exact hx
  | succ r ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hy
    rw [← G.mul_assoc]
    rw [Nat.add_assoc] at hv
    exact ⟨_,ih hu,v,hv,rfl⟩

theorem pad (one : ContainsOne G S) {x : Fin n} (hx : Product G S p q x) (r : Nat) :
    Product G S p (q+r) x := by
  induction r with
  | zero => exact hx
  | succ r ih => exact ⟨x,ih,G.one,one _,G.mul_one x⟩

theorem single (one : ContainsOne G S) {x : Fin n} (hx : Union S p l x) :
    Product G S p l x := by
  obtain ⟨i,hi⟩ := hx
  have earlier : Product G S p i.val G.one := by
    have e := pad (p:=p) (q:=0) (x:=G.one) one rfl i.val
    rwa [Nat.zero_add] at e
  have step : Product G S p (i.val+1) x := ⟨G.one,earlier,x,hi,G.one_mul x⟩
  obtain ⟨r,er⟩ := SWP.gap i.isLt
  rw [← er]
  exact pad one step r

end

/-! ## A dense half interval and a product of two dense sets -/

theorem many (s : Nat → Nat) (pos : 0 < D) (first : 0 < s 0) (bound : n ≤ 2^t)
    (mono : ∀ i, s i ≤ s (i+1))
    (up : ∀ i, 2*s i ≤ n → s i + 2*D*s i ≤ 2*D*s (i+1)) :
    n < 2*s (2*D*(1+t)) := by
  have reach (j : Nat) : n < 2*s (2*D*j) ∨ 2^j ≤ s (2*D*j) := by
    induction j with
    | zero => rw [Nat.mul_zero]; exact Or.inr first
    | succ j ih =>
      rw [Nat.mul_succ]
      rcases Nat.lt_or_ge n (2*s (2*D*j + 2*D)) with large|small
      · exact Or.inl large
      right
      have h := doubling s pos mono up (2*D*j) small
      have lo : 2^j ≤ s (2*D*j) := by
        rcases ih with big|ok
        · have m := Nat.le_trans h (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
          exact (Nat.not_lt_of_le (Nat.le_trans m small) big).elim
        · exact ok
      rw [Nat.pow_succ, Nat.mul_comm (2^j)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ lo) h
  rcases reach (1+t) with g|h
  · exact g
  have gt : 2^t < 2^(1+t) := by
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  exact Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le gt (Nat.le_trans h
    (Nat.le_mul_of_pos_left _ (by decide))))

theorem dense {S : Slots n} (one : ContainsOne G S) (pos : 0 < D)
    (width : Windows G S l D) (bound : n ≤ 2^t) (p : Nat) :
    n < 2*coreCard (Product G S p (l*(2*D*(1+t)))) := by
  let s := fun i => coreCard (Product G S p (l*i))
  have sub (i : Nat) (x) (hx : Product G S p (l*i) x) : Product G S p (l*(i+1)) x := by
    rw [Nat.mul_succ]
    exact pad one hx l
  apply many s pos _ bound (fun i => card_mono (sub i))
  · intro i small
    apply grow (width (p+l*i)) (sub i) _ small
    intro u hu x hx
    rw [Nat.mul_succ]
    exact join hx (single one hu)
  · apply card_pos (i:=G.one)
    rw [Nat.mul_zero]
    rfl

def mirror (G : FinGroup n) (g : Fin n) : FinBij n where
  toFun x := G.mul (G.inv x) g
  invFun y := G.inv (G.mul y (G.inv g))
  left_inv y := by rw [inv_inv, G.mul_assoc, G.inv_mul, G.mul_one]
  right_inv x := by rw [G.mul_assoc, G.mul_inv, G.mul_one, inv_inv]

theorem intersection [DecidablePred P] [DecidablePred Q] (big : n < 2*coreCard P)
    (large : n < 2*coreCard Q) (G : FinGroup n) (g : Fin n) :
    ∃ x, P x ∧ ∃ y, Q y ∧ G.mul x y = g := by
  rcases casesOf (fun x => P x ∧ Q (G.mul (G.inv x) g)) with ⟨x,hx,hy⟩|none
  · refine ⟨x,hx,_,hy,?_⟩
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  · have eq : coreCard Q = coreCard (fun x => Q (G.mul (G.inv x) g)) :=
      card_reindex (mirror G g) (fun _ => Iff.rfl)
    have le : coreCard Q ≤ coreCard (fun x => ¬P x) := by
      rw [eq]
      exact card_mono (fun x h hp => none x ⟨hp,h⟩)
    have h := Nat.le_trans (Nat.add_le_add_left le (coreCard P)) (Nat.le_of_eq (complement P))
    have strict := Nat.add_lt_add big large
    rw [← Nat.mul_add, ← Nat.two_mul] at strict
    exact (Nat.not_lt_of_le (Nat.mul_le_mul_left 2 h) strict).elim

/-! ## All consecutive positions of the prescribed length -/

theorem count (D l t : Nat) :
    4*D*l*(1+t) = l*(2*D*(1+t)) + l*(2*D*(1+t)) := by
  rw [← Nat.two_mul, Nat.mul_left_comm 2 l, ← Nat.mul_assoc 2 (2*D),
    ← Nat.mul_assoc 2 2, ← Nat.mul_assoc l, Nat.mul_comm l]

/-- Lemma 3.9. Any integer bound t with |H| ≤ 2^t is allowed. -/
theorem slots {S : Slots n} (one : ContainsOne G S) (pos : 0 < D)
    (width : Windows G S l D) (bound : n ≤ 2^t) (p : Nat) (g : Fin n) :
    Product G S p (4*D*l*(1+t)) g := by
  let m := l*(2*D*(1+t))
  obtain ⟨x,hx,y,hy,rfl⟩ := intersection (dense one pos width bound p)
    (dense one pos width bound (p+m)) G g
  rw [count]
  exact join hx hy

section

/-! ## Integer positions and the shift automorphism -/

/-- Moving any finite number of positions, from any signed origin. -/
def move (i : Int) : Nat → Int
  | 0 => i
  | p+1 => move i p + 1

theorem move_one (i : Int) (p : Nat) : move (i+1) p = move i p + 1 := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (fun j : Int => j+1) ih

theorem move_add (i : Int) (p q : Nat) : move i (p+q) = move (move i p) q := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (fun j : Int => j+1) ih

theorem along (A : Int → Prop) (step : ∀ i, A i ↔ A (i+1)) (i j : Int) : A i ↔ A j := by
  have base (z : Int) : A 0 ↔ A z := by
    cases z with
    | ofNat m =>
      induction m with
      | zero => exact Iff.rfl
      | succ m ih => exact Iff.trans ih (step (Int.ofNat m))
    | negSucc m =>
      induction m with
      | zero => exact (step (Int.negSucc 0)).symm
      | succ m ih => exact Iff.trans ih (step (Int.negSucc (m+1))).symm
  exact Iff.trans (base i).symm (base j)

def series (H : Int → Fin n → Prop) [dec : ∀ i, DecidablePred (H i)] (i : Int) : Slots n :=
  ⟨fun p => H (move i p), fun _ => dec _⟩

def Full (G : FinGroup n) (H : Int → Fin n → Prop) :=
  ∀ V : Fin n → Prop, FiniteSubgroup G V → (∀ i x, H i x → V x) → ∀ x, V x

structure Auto (G : FinGroup n) (s : FinBij n) : Prop where
  one : s.toFun G.one = G.one
  mul : ∀ x y, s.toFun (G.mul x y) = G.mul (s.toFun x) (s.toFun y)
  inv : ∀ x, s.toFun (G.inv x) = G.inv (s.toFun x)

structure Shift (G : FinGroup n) (H : Int → Fin n → Prop) (s : FinBij n) : Prop where
  auto : Auto G s
  next : ∀ i x, H i x ↔ H (i+1) (s.toFun x)

variable {s : FinBij n} {H : Int → Fin n → Prop}

theorem Auto.preimage (h : Auto G s) (hp : FiniteSubgroup G P) :
    FiniteSubgroup G (fun x => P (s.toFun x)) := by
  refine ⟨?_,?_,?_⟩
  · change P (s.toFun G.one)
    rw [h.one]
    exact hp.1
  · intro x y hx hy
    rw [h.mul]
    exact hp.2.1 _ _ hx hy
  · intro x hx
    rw [h.inv]
    exact hp.2.2 _ hx

theorem Shift.all (h : Shift G H s) {V : Fin n → Prop} (invariant : ∀ x, V x ↔ V (s.toFun x))
    (i : Int) (start : ∀ x, H i x → V x) : ∀ j x, H j x → V x := by
  let A := fun j => ∀ x, H j x → V x
  have eq (j) : A j ↔ A (j+1) := by
    constructor
    · intro hj y hy
      have e := s.left_inv y
      rw [← e] at hy ⊢
      exact (invariant _).mp (hj _ ((h.next _ _).mpr hy))
    · exact fun hj x hx => (invariant x).mpr (hj _ ((h.next _ _).mp hx))
  exact fun j => (along A eq i j).mp start

end

section
variable {H : Int → Fin n → Prop} [∀ i, DecidablePred (H i)] {s : FinBij n} {i : Int}

/-! ## Stability of the span at the first unchanged step -/

def generators (G : FinGroup n) (H : Int → Fin n → Prop) [∀ i, DecidablePred (H i)]
    (i : Int) (q : Nat) (x : Fin n) : Fin n :=
  if Union (series H i) 0 q x then x else G.one

def Span (G : FinGroup n) (H : Int → Fin n → Prop) [∀ i, DecidablePred (H i)]
    (i : Int) (q : Nat) := Powers.Span G (generators G H i q)

instance spanDec (G : FinGroup n) (H : Int → Fin n → Prop) [∀ i, DecidablePred (H i)]
    (i : Int) (q : Nat) : DecidablePred (Span G H i q) := Minimal.spanDec _ _

theorem subgroup (G : FinGroup n) (H : Int → Fin n → Prop) [∀ i, DecidablePred (H i)]
    (i : Int) (q : Nat) : FiniteSubgroup G (Span G H i q) := Powers.span_subgroup _ _

theorem adjoin (G : FinGroup n) (lt : p < q) (x : Fin n) (hx : H (move i p) x) :
    Span G H i q x := by
  have u : Union (series H i) 0 q x := by
    refine ⟨⟨p,lt⟩,?_⟩
    rw [Nat.zero_add]
    exact hx
  have eq : generators G H i q x = x := ite_eq_left u
  exact eq ▸ (show Span G H i q (generators G H i q x) from Powers.in_span G _ x)

theorem least (hp : FiniteSubgroup G P) (ok : ∀ j, j < q → ∀ x, H (move i j) x → P x)
    (x) (hx : Span G H i q x) : P x := by
  obtain ⟨w,rfl⟩ := hx
  apply Powers.word_in hp _ w
  intro y
  by_cases e : Union (series H i) 0 q y
  · rw [generators,ite_eq_left e]
    obtain ⟨j,hj⟩ := e
    rw [Nat.zero_add] at hj
    exact ok _ j.isLt y hj
  · rw [generators,ite_eq_right e]
    exact hp.1

theorem mono (G : FinGroup n) (le : p ≤ q) (x) (hx : Span G H i p x) :
    Span G H i q x :=
  least (subgroup _ _ _ _) (fun _ lt => adjoin _ (Nat.lt_of_lt_of_le lt le)) x hx

theorem Shift.fixed (h : Shift G H s) (full : Full G H)
    (stop : ∀ x, Span G H i (q+1) x → Span G H i q x) : ∀ x, Span G H i q x := by
  let P := Span G H i q
  have sub (x : Fin n) (hx : P x) : P (s.toFun x) := by
    apply stop
    apply least (h.auto.preimage (subgroup G H i (q+1))) _ x hx
    intro j lt y hy
    exact adjoin G (Nat.succ_lt_succ lt) _ ((h.next _ _).mp hy)
  have eq : coreCard P = coreCard (fun x => P (s.toFun x)) :=
    card_reindex s (fun _ => Iff.rfl)
  have invariant (x) : P x ↔ P (s.toFun x) :=
    ⟨sub x, card_of_equal sub eq x⟩
  exact full P (subgroup _ _ _ _) (h.all invariant i
    (fun x hx => stop _ (adjoin G (Nat.succ_pos q) x hx)))

end

end SWP.Interval
