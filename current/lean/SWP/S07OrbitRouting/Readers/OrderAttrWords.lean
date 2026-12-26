import SWP.S07OrbitRouting.Tags.OrderAttrOdd

/-! # Closure of signed level tests under Boolean operations -/

namespace SWP.OrderAttr
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.OrbitTests (Radical)
open SWP.Support (Action)
variable {a b c d e f h i j k l m n q r s t u v w B C L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {A : Action G d} {H D F : Fin n → Prop} {x y z : Fin n}

section
open Gate (Test Bounded)
open LevelNames (inputs Holds Inside)
variable {Ω : Type}

set_option genInjectivity false in
structure Observation (Ω : Type) (b : Nat) where
  n : Nat
  G : FinGroup n
  S : Fin b → Fin n
  H : Fin n → Prop
  sub : FiniteSubgroup G H
  size : Ω → Nat
  label : ∀ x, Fin n → Fin (size x)

def Observation.valid (E : Observation Ω b) (B : Test b) :=
  ∀ z ∈ inputs B, Inside E.G E.S E.H z

def Observation.sees (E : Observation Ω b) (x : Ω) (B : Test b) :=
  Holds E.G E.S (E.label x) B

def Signal (E : Observation Ω b) (t h : Nat) (P : Ω → Prop) :=
  ∃ B : Test b, Bounded t h B ∧ E.valid B ∧ ∀ x, E.sees x B ↔ P x

variable {E : Observation Ω b} {P Q R : Ω → Prop}

theorem Observation.cases (E : Observation Ω b) (x : Ω) (B : Test b) :
    E.sees x B ∨ ¬E.sees x B := by
  unfold Observation.sees
  induction B with
  | eq u v =>
    rw [Holds]
    exact Decidable.em _
  | neg _ ih => exact ih.elim (fun h => .inr (fun f => f h)) Or.inl
  | both _ _ p q =>
    exact p.elim (fun h => q.elim (fun t => .inl ⟨h,t⟩) (fun t => .inr (fun a => t a.2)))
      (fun t => .inr (fun a => t a.1))

theorem Signal.cases (p : Signal E t h P) (x) : P x ∨ ¬P x := by
  obtain ⟨B,_,_,a⟩ := p
  exact (E.cases x B).elim (fun h => .inl ((a x).mp h))
    (fun h => .inr (fun m => h ((a x).mpr m)))

theorem Signal.congr (p : Signal E t h P) (e : ∀ x, P x ↔ Q x) : Signal E t h Q := by
  obtain ⟨B,a,b,c⟩ := p
  exact ⟨B,a,b,fun x => (c x).trans (e x)⟩

theorem Signal.mono (p : Signal E t h P) (le : h ≤ k) : Signal E t k P := by
  obtain ⟨B,a,b,c⟩ := p
  exact ⟨B,Wires.raise_depth a le,b,c⟩

theorem Signal.cost (p : Signal E t h P) (le : t ≤ u) : Signal E u h P := by
  obtain ⟨B,a,b,c⟩ := p
  exact ⟨B,Wires.raise_cost a le,b,c⟩

theorem Signal.bump (p : Signal E t h P) (j) : Signal E t (h+j) P :=
  p.mono (Nat.le_add_right _ _)

theorem Signal.neg (p : Signal E t h P) : Signal E t (h+1) (fun x => ¬P x) := by
  obtain ⟨B,a,b,c⟩ := p
  exact ⟨.neg B,.neg a,b,fun x => not_congr (c x)⟩

theorem Signal.both (p : Signal E t h P) (q : Signal E t h Q) :
    Signal E t (h+1) (fun x => P x ∧ Q x) := by
  obtain ⟨B,a,b,c⟩ := p
  obtain ⟨C,d,e,f⟩ := q
  exact ⟨.both B C,.both a d,fun z hz => (List.mem_append.mp hz).elim (b z) (e z),
    fun x => and_congr (c x) (f x)⟩

theorem Signal.imp (p : Signal E t h P) (q : Signal E t h Q) :
    Signal E t (h+3) (fun x => P x → Q x) := by
  apply ((p.bump 1).both q.neg).neg.congr
  intro x
  exact ⟨fun f a => (q.cases x).elim id (fun n => (f ⟨a,n⟩).elim),
    fun f pair => pair.2 (f pair.1)⟩

theorem yes (E : Observation Ω b) (t h) : Signal E t h (fun _ => True) := by
  refine ⟨.eq [] [],.eq (Nat.zero_le _) (Nat.zero_le _),?_,fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩
  intro z m
  cases m with
  | head => exact E.sub.1
  | tail _ n =>
    cases n with
    | head => exact E.sub.1
    | tail _ u => nomatch u

theorem fixed (E : Observation Ω b) (t h) (D : Prop) [Decidable D] :
    Signal E t (h+1) (fun _ => D) := by
  by_cases p : D
  · exact (yes E t _).congr (fun _ => ⟨fun _ => p,fun _ => trivial⟩)
  exact (yes E t h).neg.congr (fun _ => ⟨fun n => (n trivial).elim,
    fun q => (p q).elim⟩)

end

section
open Gate (Test Bounded)
open LevelNames (inputs Holds Inside)
variable {Ω : Type}
variable {E : Observation Ω b} {P Q R : Ω → Prop}

/-! ## Balanced tests over lists, fixed ordinals and first successful indices -/

theorem all_list {α : Type} {F : α → Ω → Prop} (p : ∀ i, Signal E t h (F i))
    (xs : List α) (fit : xs.length ≤ 2^k) : Signal E t (h+k) (fun x => ∀ i ∈ xs, F i x) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      exact (yes E t _).congr (fun _ => ⟨fun _ _ a => (nomatch a),fun _ => trivial⟩)
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        apply (p i).congr
        intro x
        constructor
        · intro e j hj
          cases hj with
          | head => exact e
          | tail _ a => cases a
        · exact fun f => f i (.head _)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    apply ((ih ys le).both (ih zs ri)).congr
    intro x
    constructor
    · intro both i hi
      exact (List.mem_append.mp hi).elim (both.1 i) (both.2 i)
    · exact fun f => ⟨fun i a => f i (Sampling.mem_append_left a _),
        fun i a => f i (Sampling.mem_append_right _ a)⟩

theorem all {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Signal E t h (F i)) :
    Signal E t (h+k) (fun x => ∀ i, F i x) := by
  have le : (Catalog.points a).length ≤ 2^k := by rw [catalog_points_length]; exact fit
  exact (all_list p _ le).congr (fun _ => ⟨fun f i => f i (Catalog.point i),fun f i _ => f i⟩)

theorem any {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Signal E t h (F i)) :
    Signal E t (h+k+2) (fun x => ∃ i, F i x) := by
  have s := all (F:=fun i x => ¬F i x) fit (fun i => (p i).neg)
  rw [Nat.add_right_comm h 1 k] at s
  apply s.neg.congr
  intro x
  constructor
  · intro e
    rcases Coord.finite_cases (fun i => F i x) (fun i => (p i).cases x) with ex|no
    · exact ex
    · exact (e no).elim
  · rintro ⟨i,hi⟩ no
    exact no i hi

theorem first {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Signal E t h (F i)) (j : Fin a) :
    Signal E t (h+4+k+1) (fun x => F j x ∧ ∀ i, i.val < j.val → ¬F i x) := by
  have before (i : Fin a) := (fixed E t h (i.val < j.val)).imp (p i).neg
  exact (((p j).bump 4).bump k).both (all fit before)

theorem test_list {α : Type} {F : α → Ω → Prop} (xs : List α) (fit : xs.length ≤ 2^k)
    (p : ∀ i ∈ xs, Signal E t h (F i)) :
    Signal E t (h+k) (fun x => ∀ i ∈ xs, F i x) := by
  obtain ⟨f,mem,hit⟩ := AltInvert.index xs rfl
  apply (all fit (F:=fun i => F (f i)) (fun i => p _ (mem i))).congr
  intro x
  constructor
  · intro a i hi
    obtain ⟨j,rfl⟩ := hit i hi
    exact a j
  exact fun a i => a _ (mem i)

end

section
open Affine (gp)
open Earlier (Attribute)
variable {X : Model b k} {xs : List (PositiveWord b)}

/-! ## Selecting the exact order attribute without factoring candidates -/

def Model.word (X : Model b k) (w) := evalPositive X.G X.S w
def Model.keep (X : Model b k) (w) := Radical X.G (X.word w)
def Model.attr (X : Model b k) (xs) := Attribute X.G X.word xs

def Model.passes (X : Model b k) (xs : List (PositiveWord b)) (M : Nat) :=
  ∀ w ∈ xs, X.keep w → gp X.G (X.word w) (reset k M) = X.G.one

theorem divides (p : X.attr xs u) (M) : X.passes xs M ↔ u ∣ M := by
  constructor
  · intro ok
    apply p.least
    rintro v ⟨w,m,r,ord⟩
    exact (odd_iff X.point ord).mp (ok w m r)
  intro dv w m r
  obtain ⟨v,ord⟩ := Earlier.order X.G (X.word w)
  exact (odd_iff X.point ord).mpr (Nat.dvd_trans (p.multiple _ ⟨w,m,r,ord⟩) dv)

def Chosen (X : Model b k) (xs : List (PositiveWord b)) (i : Fin M) :=
  X.passes xs (i.val+1) ∧ ∀ j : Fin M, j.val < i.val → ¬X.passes xs (j.val+1)

theorem chosen (p : X.attr xs u) (i : Fin M) : Chosen X xs i ↔ u = i.val+1 := by
  constructor
  · rintro ⟨ok,least⟩
    have le := Nat.le_of_dvd (Nat.succ_pos _) ((divides p _).mp ok)
    obtain ⟨j,e⟩ := SWP.gap p.pos
    rw [Nat.add_comm] at e
    rcases Nat.eq_or_lt_of_le le with h | lt
    · exact h
    rw [← e] at lt
    have h := Nat.lt_of_succ_lt_succ lt
    exact (least ⟨j,Nat.lt_trans h i.isLt⟩ h ((divides p _).mpr
      (by rw [e]))).elim
  intro eq
  subst u
  exact ⟨(divides p _).mpr (Nat.dvd_refl _),fun j lt q =>
    Nat.not_le_of_lt (Nat.succ_lt_succ lt) (Nat.le_of_dvd (Nat.succ_pos _) ((divides p _).mp q))⟩

end

section
open Gate (Test Bounded)
open LevelNames (inputs Holds Inside)
variable {Ω : Type}
variable {E : Observation Ω b} {P Q R : Ω → Prop}
open Affine (gp)
open Earlier (Attribute)
variable {F₀ : Fin N → Model b k} {δ : Ω → Fin N} {X : Ω → Model b k} {xs : List (PositiveWord b)}
  {g : PositiveWord b}

/-! ## Reading solubility and odd divisibility from tests for identity in the point action -/

def Tests (E : Observation Ω b) (s h L : Nat) (X : Ω → Model b k) :=
  ∀ w : SignedWord b, w.length ≤ L → Signal E s h (fun x => (X x).val w = (X x).G.one)

def chooseModel (F₀ : Fin N → Model b k) (δ : Ω → Fin N) (x) := F₀ (δ x)

theorem zero_iff {R : Fin f → Fin n} (gen : Generates G D R) :
    Trivial G D ↔ ∀ j, R j = G.one :=
  ⟨fun a i => a _ (gen.mem i),fun a => gen.sub (unit G) a⟩

def cost (k c B t M : Nat) := limit k c B (rounds k) t + reset k M*t

theorem test_radical (input : Series.ProductInput) (p : Bounds b k c N B)
    (few : width k B ≤ 2^j) (tests : Tests E s h (cost k c B t M) (chooseModel F₀ δ))
    (len : g.length ≤ t) :
    Signal E s (h+j) (fun x => (F₀ (δ x)).keep g) := by
  have le := Nat.le_trans (Nat.le_of_eq (positiveToSigned_length g)) len
  obtain ⟨f,fit,R,bound,gen⟩ := schedule p F₀ le (rounds k)
  have ok (i) := tests (R i) (Nat.le_trans (bound i) (Nat.le_add_right _ _))
  apply (all (Nat.le_trans fit few) ok).congr
  intro x
  let A := F₀ (δ x)
  refine (zero_iff (gen (δ x))).symm.trans ?_
  have eq : A.val (positiveToSigned g) = A.word g := evalPositive_asSigned _ _ _
  change Trivial A.G (series A.G (hull A.G (A.val (positiveToSigned g))) _) ↔ _
  rw [eq]
  exact (radical_test input A.point _).symm

theorem test_power (tests : Tests E s h (cost k c B t M) X) (len : g.length ≤ t) (le : u ≤ M) :
    Signal E s h (fun x => gp (X x).G ((X x).word g) (reset k u) = (X x).G.one) := by
  have size : (Gate.times (positiveToSigned g) (reset k u)).length ≤ cost k c B t M := by
    rw [Gate.times_length,positiveToSigned_length]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) len) (Nat.le_add_left _ _)
  apply (tests _ size).congr
  intro x
  change evalWord _ _ (Gate.times _ _) = _ ↔ _
  rw [Gate.times_eval,evalPositive_asSigned]
  exact Iff.rfl

theorem pass (input : Series.ProductInput) (p : Bounds b k c N B)
    (few : width k B ≤ 2^j) (tests : Tests E s h (cost k c B t M) (chooseModel F₀ δ))
    (size : xs.length ≤ 2^l) (len : ∀ g ∈ xs, g.length ≤ t) (le : u ≤ M) :
    Signal E s (h+j+3+l) (fun x => (F₀ (δ x)).passes xs u) := by
  apply test_list (F:=fun g x => (F₀ (δ x)).keep g →
    gp (F₀ (δ x)).G ((F₀ (δ x)).word g) (reset k u) = (F₀ (δ x)).G.one) xs size
  intro g mem
  exact (test_radical input p few tests (len g mem)).imp ((test_power tests (len g mem) le).bump j)

/-! ## Existence, uniqueness and bounded selection of the attribute used in earlier runs -/

theorem cases (input : Series.ProductInput) (p : Bounds b k c N B)
    (F₀ : Fin N → Model b k) (i) (z : Fin (F₀ i).n) :
    Radical (F₀ i).G z ∨ ¬Radical (F₀ i).G z := by
  obtain ⟨w,rfl⟩ := (F₀ i).gen z
  obtain ⟨f,_,R,_,gen⟩ := schedule p F₀ (Nat.le_refl w.length) (rounds k)
  have e := (radical_test input (F₀ i).point ((F₀ i).val w)).trans (zero_iff (gen i))
  by_cases h : ∀ j, (F₀ i).val (R j) = (F₀ i).G.one
  · exact .inl (e.mpr h)
  exact .inr (fun r => h (e.mp r))

theorem exists_attr (input : Series.ProductInput) (p : Bounds b k c N B)
    (F₀ : Fin N → Model b k) (i xs) : ∃ u, (F₀ i).attr xs u :=
  Earlier.attribute_exists _ _ _ (cases input p F₀ i)

theorem identifies (input : Series.ProductInput) (p : Bounds b k c N B)
    (F₀ : Fin N → Model b k) (i xs) (j : Fin M) :
    Chosen (F₀ i) xs j ↔ (F₀ i).attr xs (j.val+1) := by
  obtain ⟨u,h⟩ := exists_attr input p F₀ i xs
  refine (chosen h j).trans ⟨?_,fun r => h.unique r⟩
  rintro rfl
  exact h

def depth (h j l r : Nat) := h+j+3+l+4+r+1

def Reader (E : Observation Ω b) (s h : Nat) (X : Ω → Model b k)
    (xs : List (PositiveWord b)) (M : Nat) :=
  ∀ i : Fin M, Signal E s h (fun x => (X x).attr xs (i.val+1))

theorem reader (input : Series.ProductInput) (p : Bounds b k c N B)
    (few : width k B ≤ 2^j) (tests : Tests E s h (cost k c B t M) (chooseModel F₀ δ))
    (size : xs.length ≤ 2^l) (len : ∀ g ∈ xs, g.length ≤ t) (fit : M ≤ 2^r) :
    Reader E s (depth h j l r) (chooseModel F₀ δ) xs M := by
  have ok (i : Fin M) := pass input p few tests size len (Nat.succ_le_of_lt i.isLt)
  intro i
  exact (first fit ok i).congr (fun x => identifies input p F₀ (δ x) xs i)

theorem vacuous (E : Observation Ω b) (X : Ω → Model b k) (none : ∀ _ : Ω, False)
    (s h xs M) : Reader E s h X xs M :=
  fun _ => (yes E s h).congr (fun x => (none x).elim)

end

section
open Gate (Test Bounded)
open LevelNames (inputs Holds Inside)
variable {Ω : Type}
open EdgeRead (Scene View target)

/-! ## Recognizing identity from off-diagonal entries of the canonical edge table -/

def Diagonal (R : Scene q u a) (Q : Nat) :=
  ∀ i j : Fin Q, R.edge i.val j.val → i.val = j.val

theorem diagonal (R : Scene q u a) (fit : R.d ≤ Q) :
    Diagonal R Q ↔ ∀ i, R.target i = i := by
  constructor
  · intro p i
    have lt (z) := Nat.lt_of_lt_of_le (EdgeRead.rank_lt R.key z) fit
    exact R.exact.inj _ _ (p ⟨_,lt i⟩ ⟨_,lt (R.target i)⟩ ⟨i,rfl,rfl⟩).symm
  rintro eq i j ⟨z,h,e⟩
  rw [eq] at e
  exact h.symm.trans e

theorem target_fixed (A : Action G d) (x i) : target A x i = i ↔ A.act x i = i := by
  constructor
  · intro e
    exact (congrArg (A.act x) e).symm.trans (EdgeRead.target_cancel A _ _)
  intro e
  exact A.inj x _ _ ((EdgeRead.target_cancel A _ _).trans e.symm)

def ImageOf (X : Model b k) (S : Fin b → Fin n) (A : Action G d) :=
  ∃ θ : Fin n → Fin X.n, KernelTests.Hom G X.G θ ∧ (∀ i, θ (S i) = X.S i) ∧
    ∀ z, θ z = X.G.one ↔ ∀ i, A.act z i = i

theorem image_iff {X : Model b k} (p : ImageOf X S A) (w) :
    X.val w = X.G.one ↔ ∀ i, target A (evalWord G S w) i = i := by
  obtain ⟨θ,h,e,fix⟩ := p
  rw [Model.val,← CosetWords.map_eval _ _ θ h _ _ e]
  refine (fix _).trans ?_
  exact ⟨fun p i => (target_fixed _ _ _).mpr (p i),fun p i => (target_fixed _ _ _).mp (p i)⟩

def observe (S : Fin b → Fin n) (sub : FiniteSubgroup G H)
    (ρ : Ω → Fin n → Fin m) : Observation Ω b :=
  ⟨n,G,S,H,sub,fun _ => m,ρ⟩

variable {E : Observation Ω b} {R : Ω → Scene q u a}

theorem scan (fit : Q ≤ 2^j)
    (edges : ∀ i j, Signal E t h (fun x => (R x).edge i j)) :
    Signal E t (h+1+3+j+j) (fun x => Diagonal (R x) Q) := by
  have col (i y : Fin Q) :=
    ((edges i.val y.val).bump 1).imp (fixed E t h (i.val = y.val))
  exact all fit (fun i => all fit (col i))

variable {W : Fin q → SignedWord b} {V : SignedWord b} {D₀ : Fin a → SignedWord b}
  {P₀ : Fin a → Fin m} {Y : Fin c → SignedWord b} {code : Fin m → Signature.Vec w}
  {X : Ω → Model b k} {ρ : Ω → Fin n → Fin m} {Z : Ω → View G S H T W V D₀ P₀}

theorem from_edges (sub : FiniteSubgroup G H) (fit : Q ≤ 2^j)
    (few : ∀ x, (Z x).d ≤ Q)
    (same : ∀ x, (Z x).label (Z x).origin = ρ x)
    (proj : ∀ x, ImageOf (X x) S (Z x).A) {sep : CosetReader.Separates code}
    {ys : ∀ x, (Z x).distinguishes Y}
    (read : EdgeRead.Readable Z t h (EdgeRead.tables Z sep ys)) :
    Signal (observe S sub ρ) t (h+1+3+j+j) (fun x => (X x).val V = (X x).G.one) := by
  have edges (i j) : Signal (observe S sub ρ) t h
      (fun x => (EdgeRead.tables Z sep ys x).edge i j) := by
    obtain ⟨B,a,b,e⟩ := read.edge i j
    refine ⟨B,a,b,?_⟩
    intro x
    change Holds G S (ρ x) B ↔ _
    rw [← same]
    exact e x
  apply (scan fit edges).congr
  intro x
  exact (diagonal _ (few x)).trans (image_iff (proj x) V).symm

end

end SWP.OrderAttr
