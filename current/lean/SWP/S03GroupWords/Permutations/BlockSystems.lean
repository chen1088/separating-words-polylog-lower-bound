import SWP.Foundations.FactorialBounds
import SWP.S03GroupWords.Permutations.Actions
import SWP.S03GroupWords.SimpleGroups.Coordinates

/-! # Transitive actions and chains of block systems -/

namespace SWP.Blocks

section

open SWP.PositiveWalk
open SWP.Support (Action)
variable {m r a b : Nat} {G : FinGroup m} {U : Action G r} {A : Action G a} {B : Action G b}

def Transitive (A : Action G a) : Prop :=
  ∀ x y, ∃ g, A.act g x = y

set_option genInjectivity false in
structure Map (A : Action G a) (B : Action G b) where
  atBlock : Fin a → Fin b
  onto : ∀ z, ∃ i, atBlock i = z
  equiv : ∀ g i, atBlock (A.act g i) = B.act g (atBlock i)

namespace Map

def identity (A : Action G a) : Map A A where
  atBlock x := x
  onto x := ⟨x,rfl⟩
  equiv _ _ := rfl

def thenMap (f : Map U A) (p : Map A B) : Map U B where
  atBlock i := p.atBlock (f.atBlock i)
  onto z := by
    obtain ⟨i,e⟩ := p.onto z
    obtain ⟨x,h⟩ := f.onto i
    exact ⟨x,by rw [h,e]⟩
  equiv g i := by rw [f.equiv,p.equiv]

theorem transitive (p : Map A B) (h : Transitive A) : Transitive B := by
  intro z w
  obtain ⟨x,hx⟩ := p.onto z
  obtain ⟨y,hy⟩ := p.onto w
  obtain ⟨g,e⟩ := h x y
  exact ⟨g,by rw [← hx,← p.equiv,e,hy]⟩

theorem acts (p : Map A B) {g : Fin m} {x : Fin a} {z w : Fin b}
    (hx : p.atBlock x = z) (hg : B.act g z = w) : p.atBlock (A.act g x) = w := by
  rw [p.equiv,hx,hg]

theorem stabilizer_transitive (p : Map A B) (tr : Transitive A) (z : Fin b)
    (x y : Fin a) (hx : p.atBlock x = z) (hy : p.atBlock y = z) :
    ∃ g, B.act g z = z ∧ A.act g x = y := by
  obtain ⟨g,e⟩ := tr x y
  exact ⟨g,by rw [← hx,← p.equiv,e,hy,hx],e⟩

end Map

structure Invariant (A : Action G a) (R : Fin a → Fin a → Prop) : Prop where
  test : ∀ x y, R x y ∨ ¬R x y
  refl : ∀ x, R x x
  symm : ∀ x y, R x y → R y x
  trans : ∀ x y z, R x y → R y z → R x z
  stable : ∀ g x y, R x y → R (A.act g x) (A.act g y)

/-- No invariant partition strictly between the two displayed ones. -/
def Adjacent (f : Map U A) (p : Map A B) : Prop :=
  ∀ R, Invariant U R → (∀ x y, f.atBlock x = f.atBlock y → R x y) →
    (∀ x y, R x y → p.atBlock (f.atBlock x) = p.atBlock (f.atBlock y)) →
    (∀ x y, R x y → f.atBlock x = f.atBlock y) ∨
    (∀ x y, p.atBlock (f.atBlock x) = p.atBlock (f.atBlock y) → R x y)

theorem pull (f : Map U A) {R : Fin a → Fin a → Prop} (h : Invariant A R) :
    Invariant U (fun x y => R (f.atBlock x) (f.atBlock y)) := by
  refine ⟨fun _ _ => h.test _ _,fun _ => h.refl _,fun _ _ => h.symm _ _,fun _ _ _ => h.trans _ _ _,?_⟩
  intro g x y hxy
  rw [f.equiv,f.equiv]
  exact h.stable _ _ _ hxy

theorem adjacent_fine {f : Map U A} {p : Map A B} (h : Adjacent f p)
    (R : Fin a → Fin a → Prop) (inv : Invariant A R)
    (sub : ∀ x y, R x y → p.atBlock x = p.atBlock y) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, p.atBlock x = p.atBlock y → R x y) := by
  have base (x y) (e : f.atBlock x = f.atBlock y) : R (f.atBlock x) (f.atBlock y) := by
    rw [e]; exact inv.refl _
  rcases h _ (pull f inv) base (fun _ _ => sub _ _) with low | high
  · left
    intro i j
    obtain ⟨x,rfl⟩ := f.onto i
    obtain ⟨y,rfl⟩ := f.onto j
    exact low x y
  · right
    intro i j
    obtain ⟨x,rfl⟩ := f.onto i
    obtain ⟨y,rfl⟩ := f.onto j
    exact high x y

end

section

open SWP.PositiveWalk SWP.Probability
open SWP.Support (Action)
variable {m a b : Nat} {G : FinGroup m} {A : Action G a} {B : Action G b}

def permutation (A : Action G a) (g : Fin m) : FinBij a :=
  ⟨A.act g,A.act (G.inv g),A.redo g,A.undo g⟩

namespace Map

variable (p : Map A B)

def size (z : Fin b) : Nat := sumFin a (fun i => if p.atBlock i = z then 1 else 0)

theorem total : sumFin b p.size = a := by
  unfold size
  rw [Probability.sumFin_swap]
  have h := sumFin_congr (K:=a) (g:=fun _ => 1) (fun i => sumFin_delta (p.atBlock i) 1)
  rw [h,sumFin_const,Nat.mul_one]

theorem same (g : Fin m) (z : Fin b) : p.size (B.act g z) = p.size z := by
  unfold size
  rw [← sumFin_bijection (permutation A g)]
  apply sumFin_congr
  intro i
  change (if p.atBlock (A.act g i) = B.act g z then 1 else 0) = _
  rw [p.equiv]
  by_cases h : p.atBlock i = z
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (fun e => h (B.inj g _ _ e)),ite_eq_right h]

theorem uniform (tr : Transitive A) (z w : Fin b) : p.size z = p.size w := by
  obtain ⟨g,rfl⟩ := p.transitive tr w z
  exact p.same g w

theorem count (tr : Transitive A) (z : Fin b) : b * p.size z = a := by
  have h := sumFin_congr (g:=fun _ => p.size z) (fun w => p.uniform tr w z)
  rw [p.total,sumFin_const] at h
  exact h.symm

theorem at_least_two {z : Fin b} {i j : Fin a} (ne : i ≠ j)
    (hi : p.atBlock i = z) (hj : p.atBlock j = z) : 2 ≤ p.size z := by
  have e := sumFin_add (K:=a) (fun k => if i = k then 1 else 0)
      (fun k => if j = k then 1 else 0)
  rw [sumFin_delta,sumFin_delta] at e
  apply Nat.le_trans (Nat.le_of_eq e.symm)
  apply sumFin_mono
  intro k
  by_cases ik : i = k
  · rw [← ik,ite_eq_left rfl,ite_eq_right (Ne.symm ne),ite_eq_left hi]
  · rw [ite_eq_right ik,Nat.zero_add]
    by_cases jk : j = k
    · rw [← jk,ite_eq_left rfl,ite_eq_left hj]
    · rw [ite_eq_right jk]; exact Nat.zero_le _

end Map

end

section

open SWP.PositiveWalk
open SWP.Support (Action)
variable {m r a b : Nat} {G : FinGroup m} {U : Action G r} {A : Action G a} {B : Action G b}
  {f : Map U A} {p : Map A B} {z : Fin b} {R : Fin a → Fin a → Prop}

structure LocalPartition (p : Map A B) (z : Fin b) (R : Fin a → Fin a → Prop) : Prop where
  test : ∀ x y, R x y ∨ ¬R x y
  refl : ∀ x, p.atBlock x = z → R x x
  symm : ∀ x y, p.atBlock x = z → p.atBlock y = z → R x y → R y x
  trans : ∀ x y w, p.atBlock x = z → p.atBlock y = z → p.atBlock w = z →
    R x y → R y w → R x w
  stable : ∀ g, B.act g z = z → ∀ x y, p.atBlock x = z → p.atBlock y = z →
    R x y → R (A.act g x) (A.act g y)

def Across (p : Map A B) (z : Fin b) (R : Fin a → Fin a → Prop) (x y : Fin a) :=
  p.atBlock x = p.atBlock y ∧
    ∀ g, B.act g (p.atBlock x) = z → R (A.act g x) (A.act g y)

theorem across_test (h : LocalPartition p z R) (x y : Fin a) :
    Across p z R x y ∨ ¬Across p z R x y := by
  by_cases e : p.atBlock x = p.atBlock y
  · let Bad := fun g => B.act g (p.atBlock x) = z ∧ ¬R (A.act g x) (A.act g y)
    have dec (g) : Bad g ∨ ¬Bad g := by
      by_cases q : B.act g (p.atBlock x) = z
      · rcases h.test (A.act g x) (A.act g y) with rel | ne
        · exact .inr (fun b => b.2 rel)
        · exact .inl ⟨q,ne⟩
      · exact .inr (fun b => q b.1)
    rcases Coord.finite_cases Bad dec with ⟨g,eq,ng⟩ | all
    · exact .inr (fun t => ng (t.2 g eq))
    · refine .inl ⟨e,?_⟩
      intro g eq
      exact (h.test _ _).elim id (fun ng => (all g ⟨eq,ng⟩).elim)
  · exact .inr (fun t => e t.1)

theorem across_invariant (h : LocalPartition p z R) : Invariant A (Across p z R) := by
  constructor
  · exact across_test h
  · intro x
    exact ⟨rfl,fun g hg => h.refl _ ((p.equiv g x).trans hg)⟩
  · rintro x y ⟨e,l⟩
    refine ⟨e.symm,?_⟩
    intro g hg
    have k : B.act g (p.atBlock x) = z := by rw [e,hg]
    exact h.symm _ _ ((p.equiv _ _).trans k) ((p.equiv _ _).trans hg) (l g k)
  · rintro x y w ⟨e,l⟩ ⟨u,v⟩
    refine ⟨e.trans u,?_⟩
    intro g hg
    have hy : B.act g (p.atBlock y) = z := by rw [← e,hg]
    have hw : B.act g (p.atBlock w) = z := by rw [← u,hy]
    exact h.trans _ _ _ ((p.equiv _ _).trans hg) ((p.equiv _ _).trans hy)
      ((p.equiv _ _).trans hw) (l g hg) (v g hy)
  · rintro g x y ⟨e,l⟩
    refine ⟨by rw [p.equiv,p.equiv,e],?_⟩
    intro k hk
    rw [p.equiv,← B.mul] at hk
    rw [← A.mul,← A.mul]
    exact l _ hk

theorem local_iff (h : LocalPartition p z R) {x y : Fin a}
    (hx : p.atBlock x = z) (hy : p.atBlock y = z) : Across p z R x y ↔ R x y := by
  constructor
  · intro l
    have t := l.2 G.one ((B.one _).trans hx)
    rwa [A.one,A.one] at t
  · intro l
    refine ⟨hx.trans hy.symm,?_⟩
    intro g hg
    rw [hx] at hg
    exact h.stable g hg _ _ hx hy l

def PrimitiveAt (p : Map A B) (z : Fin b) : Prop :=
  (∀ x y, p.atBlock x = z → p.atBlock y = z →
    ∃ g, B.act g z = z ∧ A.act g x = y) ∧
  (∀ R, LocalPartition p z R →
    (∀ x y, p.atBlock x = z → p.atBlock y = z → R x y → x = y) ∨
    (∀ x y, p.atBlock x = z → p.atBlock y = z → R x y))

theorem primitive_step (tr : Transitive U) (adj : Adjacent f p) (z : Fin b) :
    PrimitiveAt p z := by
  refine ⟨p.stabilizer_transitive (f.transitive tr) z,?_⟩
  intro R h
  rcases adjacent_fine adj _ (across_invariant h) (fun _ _ t => t.1) with low | high
  · exact .inl (fun x y hx hy q => low x y ((local_iff h hx hy).mpr q))
  · exact .inr (fun x y hx hy => (local_iff h hx hy).mp (high x y (hx.trans hy.symm)))

end

section

open SWP.PositiveWalk
open SWP.Support (Action)
open SWP.Label (product)
variable {m r a b : Nat} {G : FinGroup m} {U : Action G r} {A : Action G a} {B : Action G b}
  {f : Map U A} {p : Map A B} {vs ds : List Nat} {v : Nat}

abbrev prod := product id

inductive Record : Nat → List Nat → Prop
  | direct (v : Nat) : 5 ≤ v → Record v [v]
  | skip (v : Nat) : Record v []
  | power (a j t : Nat) : 5 ≤ a → 0 < j → j+j ≤ a → 0 < t →
      Record (Nat.choose a j ^ t) [a]

inductive Chain (U : Action G r) :
    {b : Nat} → {B : Action G b} → Map U B → List Nat → List Nat → Prop
  | discrete : Chain U (Map.identity U) [] []
  | step {a b : Nat} {A : Action G a} {B : Action G b}
      {f : Map U A} {vs ds labels : List Nat}
      (prev : Chain U f vs ds) (p : Map A B) (z : Fin b)
      (proper : ∃ i j, i ≠ j ∧ p.atBlock i = p.atBlock j)
      (adj : Adjacent f p) (record : Record (p.size z) labels) :
      Chain U (f.thenMap p) (p.size z :: vs) (labels ++ ds)

theorem strict_step (tr : Transitive A) (p : Map A B) (z : Fin b)
    (proper : ∃ i j, i ≠ j ∧ p.atBlock i = p.atBlock j) : 2 ≤ p.size z := by
  obtain ⟨i,j,ne,h⟩ := proper
  rw [p.uniform tr z (p.atBlock j)]
  exact p.at_least_two ne h rfl

theorem Chain.count (tr : Transitive U) (h : Chain U f vs ds) : a * prod vs = r := by
  induction h with
  | discrete => exact Nat.mul_one r
  | @step a b A B f vs ds labels prev q z _ _ _ ih =>
    change b * (q.size z * prod vs) = r
    rw [← Nat.mul_assoc,q.count (f.transitive tr),ih]

theorem block_product {C : Action G 1} {c : Map U C}
    (tr : Transitive U) (h : Chain U c vs ds) : prod vs = r := by
  have e := h.count tr
  rwa [Nat.one_mul] at e

end

end SWP.Blocks
