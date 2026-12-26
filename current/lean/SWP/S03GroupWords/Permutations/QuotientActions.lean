import SWP.S03GroupWords.Permutations.ActionKernels
import SWP.S04Periods.PowerOrders

/-! # Faithful quotient actions and the outer automorphism bound (A.10) -/

namespace SWP.Split

open SWP.PositiveWalk SWP.Section SWP.Counting
open SWP.SimpleQuotients (Image)
variable {n r b : Nat} {R : Fin r → Fin r → Prop}

structure Relation (R : Fin r → Fin r → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ x y, R x y → R y x
  trans : ∀ x y z, R x y → R y z → R x z

structure Classes (R : Fin r → Fin r → Prop) (c : Fin r → Fin b) (d : Fin b → Fin r) : Prop where
  hit : ∀ i, c (d i) = i
  same : ∀ x y, c x = c y ↔ R x y

theorem earliest [DecidableRel R] (h : Relation R) (x : Fin r) :
    ∃ y, R x y ∧ ∀ z, R x z → y.val ≤ z.val := by
  let P := fun i => if l : i < r then R x ⟨i,l⟩ else False
  have mem : P x.val := by unfold P; rw [dite_eq_left x.isLt]; exact h.refl x
  obtain ⟨k,hk,best⟩ := Affine.least P mem
  unfold P at hk
  by_cases l : k < r
  · rw [dite_eq_left l] at hk
    refine ⟨⟨k,l⟩,hk,?_⟩
    intro z hz
    apply best
    unfold P
    rw [dite_eq_left z.isLt]; exact hz
  · rw [dite_eq_right l] at hk; exact hk.elim

theorem classes [DecidableRel R] (h : Relation R) (pos : 0 < r) :
    ∃ b, ∃ (c : Fin r → Fin b) (d : Fin b → Fin r), Classes R c d := by
  obtain ⟨f,s⟩ := CosetWords.finite_selection _ (earliest h)
  let U := fun _ : Fin r => True
  have mem (x) : Image f U (f x) := ⟨x,trivial,rfl⟩
  obtain ⟨d,e,num⟩ := number (Image f U) (mem ⟨0,pos⟩)
  have test (x y) : f x = f y ↔ R x y := by
    constructor
    · intro eq
      exact h.trans _ _ _ (eq ▸ (s x).1 : R x (f y)) (h.symm _ _ (s y).1)
    · intro rel
      exact Fin.ext (Nat.le_antisymm ((s x).2 _ (h.trans _ _ _ rel (s y).1))
        ((s y).2 _ (h.trans _ _ _ (h.symm _ _ rel) (s x).1)))
  refine ⟨_,fun x => e (f x),d,?_,?_⟩
  · intro i
    obtain ⟨x,_,eq⟩ := num.valid i
    have rel := h.symm x _ (s x).1
    rw [eq] at rel
    exact (congrArg e (((test _ _).mpr rel).trans eq)).trans (num.encode i)
  · intro x y
    constructor
    · intro eq
      have e' := congrArg d eq
      change d (e (f x)) = d (e (f y)) at e'
      rw [num.decode _ (mem x),num.decode _ (mem y)] at e'
      exact (test x y).mp e'
    · exact fun rel => congrArg e ((test x y).mpr rel)

end SWP.Split

namespace SWP.Split

open SWP.PositiveWalk SWP.Counting SWP.Support
open SWP.CosetWords (Whole)
variable {n r b : Nat} {G : FinGroup n} {A : Action G r}

def Agree (A : Action G r) (x y : Fin n) := ∀ i, A.act x i = A.act y i

instance agreeDec (A : Action G r) : DecidableRel (Agree A) :=
  fun x y => inferInstanceAs (Decidable (∀ i, A.act x i = A.act y i))

theorem agreement (A : Action G r) : Relation (Agree A) :=
  ⟨fun _ _ => rfl,fun _ _ h i => (h i).symm,fun _ _ _ h t i => (h i).trans (t i)⟩

variable {c : Fin n → Fin b} {d : Fin b → Fin n}

theorem reduce (h : Classes (Agree A) c d) (x) : Agree A (d (c x)) x :=
  (h.same _ _).mp (h.hit _)

theorem mul_eq (h : Classes (Agree A) c d) (x y : Fin n) :
    c (G.mul (d (c x)) (d (c y))) = c (G.mul x y) := by
  apply (h.same _ _).mpr
  intro i
  rw [A.mul,A.mul,reduce h x,reduce h y]

def table (h : Classes (Agree A) c d) : FinGroup b where
  one := c G.one
  mul a b := c (G.mul (d a) (d b))
  inv a := c (G.inv (d a))
  one_mul a := by
    apply Eq.trans _ (h.hit a)
    apply (h.same _ _).mpr
    intro i
    rw [A.mul,reduce h G.one,A.one]
  mul_one a := by
    apply Eq.trans _ (h.hit a)
    apply (h.same _ _).mpr
    intro i
    rw [A.mul,reduce h G.one,A.one]
  inv_mul a := by
    apply (h.same _ _).mpr
    intro i
    rw [A.mul,reduce h,A.undo,A.one]
  mul_inv a := by
    apply (h.same _ _).mpr
    intro i
    rw [A.mul,reduce h,A.redo,A.one]
  mul_assoc a b u := by
    apply (h.same _ _).mpr
    intro i
    rw [A.mul,A.mul,reduce h,reduce h,A.mul,A.mul]

def induced (h : Classes (Agree A) c d) : Action (table h) r where
  act g := A.act (d g)
  one i := (reduce h G.one i).trans (A.one i)
  mul x y i := (reduce h (G.mul (d x) (d y)) i).trans (A.mul _ _ _)

theorem induced_faithful (h : Classes (Agree A) c d) : Faithful (induced h) Whole := by
  intro x _ fix
  have e := (h.same (d x) G.one).mpr (fun i => (fix i).trans (A.one i).symm)
  exact (h.hit x).symm.trans e

theorem induced_onto (h : Classes (Agree A) c d) : SimpleQuotients.Epi G (table h) c :=
  ⟨fun x y => (mul_eq h x y).symm,fun t => ⟨_,h.hit t⟩⟩

end SWP.Split

namespace SWP.Split

open SWP.PositiveWalk SWP.Counting SWP.Support
open SWP.CosetWords (Whole)
variable {n r b : Nat} {G : FinGroup n} {A : Action G r} {R : Fin r → Fin r → Prop}

theorem quotient_action (inv : Blocks.Invariant A R)
    {c : Fin r → Fin b} {d : Fin b → Fin r} (h : Classes R c d) :
    ∃ B : Action G b, ∃ p : Blocks.Map A B, ∀ x y, p.atBlock x = p.atBlock y ↔ R x y := by
  let act := fun g j => c (A.act g (d j))
  have law (g x) : act g (c x) = c (A.act g x) :=
    (h.same _ _).mpr (inv.stable _ _ _ ((h.same _ _).mp (h.hit (c x))))
  have one (i) : act G.one i = i := by unfold act; rw [A.one,h.hit]
  have mul (g u i) : act (G.mul g u) i = act g (act u i) := by
    change c (A.act (G.mul g u) (d i)) = act g (c (A.act u (d i)))
    rw [law,A.mul]
  exact ⟨⟨act,one,mul⟩,⟨c,fun i => ⟨_,h.hit i⟩,fun g x => (law g x).symm⟩,h.same⟩

def Primitive (A : Action G r) :=
  ∀ {b : Nat} (B : Action G b), Blocks.Map A B → 1 < b → b < r → False

end SWP.Split

namespace SWP.Split

open SWP.PositiveWalk SWP.Counting SWP.Support
open SWP.CosetWords (Whole)
variable {n r b s : Nat} {G : FinGroup n} {A : Action G r} {B : Action G b}

def OuterInput := ∀ {h : Nat} (F : FinGroup h), Outer.OuterDegreeInput F

end SWP.Split

namespace SWP.External

/-- **A.10, ext:outer-degree.** A nonabelian finite simple group with a
nontrivial permutation action of degree `m` has at most `3 log₂ m` outer
automorphisms. `OuterInput` packages this as covering representatives with
the bound used in the factor comparisons.

Cited external: Robert M. Guralnick, Attila Maróti and László Pyber,
*Normalizers of primitive permutation groups*, Advances in Mathematics
310 (2017), 1017--1063, Lemma 7.7, arXiv:1603.00187,
https://arxiv.org/abs/1603.00187 . -/
axiom outer_automorphisms_by_degree : SWP.Split.OuterInput

end SWP.External

namespace SWP.Split

open SWP.PositiveWalk SWP.Counting SWP.Support
open SWP.CosetWords (Whole)
variable {n r b s : Nat} {G : FinGroup n} {A : Action G r} {B : Action G b}

open SWP.Outer (Kernel kernel_group)

theorem kernel_normal (B : Action G b) : SimpleQuotients.Normal G (Kernel B) := by
  apply SimpleQuotients.normal_of_closed _ _ (kernel_group B)
  intro g x hx z
  unfold conjugate
  rw [B.mul,B.mul,hx,B.redo]

end SWP.Split
