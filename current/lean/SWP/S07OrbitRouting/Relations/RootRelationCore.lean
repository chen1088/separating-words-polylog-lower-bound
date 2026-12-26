import SWP.S07OrbitRouting.Relations.RootSchreier
import SWP.S07OrbitRouting.Relations.RootListReadings

/-! # Bounded families of relations over a subgroup

One finite set of original words is fixed before the quotient is chosen.
Each word vanishes in every eligible simple projection. A consequence of
the relations holds for every homomorphism killing that set.
-/
namespace SWP.RootRelations
open SWP.PositiveWalk
open SWP.Section (Hom)
open SWP.Counting (Onto)
open SWP.LevelNames (Short Inside)
open SWP.Schedule (Model Simple)
open SWP.CosetWords (eval_append eval_inverse inverse inverse_length)

set_option genInjectivity false in
structure Context where
  n : Nat
  G : FinGroup n
  H : Fin n → Prop
  sub : FiniteSubgroup G H
  b : Nat
  S : Fin b → Fin n
  mods : List Model
  s : Nat
  D : Fin s → Model
  allowed : ∀ i, D i ∈ mods
  valid : ∀ i, (Fin n → Fin (D i).size) → Prop
  onto : ∀ i π, valid i π → Onto G H (D i).group π
  covers : ∀ E ∈ mods, ∀ π, Onto G H E.group π → ∃ i ρ, valid i ρ ∧
    ∀ z, H z → (ρ z = (D i).group.one ↔ π z = E.group.one)

namespace Context
variable {X : Context} {L M c d l r : Nat}

set_option genInjectivity false in
structure View (X : Context) where
  m : Nat
  T : FinGroup m
  π : Fin X.n → Fin m
  hom : Hom X.G X.H T π

def probe (X : Context) (i) (π) (h : X.valid i π) : X.View :=
  ⟨_,(X.D i).group,π,(X.onto i π h).mul⟩

def View.val (x : X.View) (w : SignedWord X.b) := x.π (evalWord X.G X.S w)
def View.Kills (x : X.View) (s : Finset (SignedWord X.b)) := ∀ w ∈ s, x.val w = x.T.one
def Valid (X : Context) (P : X.View → Prop) := ∀ i π h, P (X.probe i π h)
def Rel (X : Context) (w : SignedWord X.b) := Inside X.G X.S (Simple X.G X.H X.mods) w

theorem rel {w : SignedWord X.b} (mem : Inside X.G X.S X.H w)
    (valid : X.Valid (fun x => x.val w = x.T.one)) : X.Rel w := by
  refine ⟨mem,?_⟩
  intro E h π ep
  obtain ⟨i,ρ,a,e⟩ := X.covers E h π ep
  exact (e _ mem).mp (valid i ρ a)

def Force (X : Context) (M c : Nat) (P : X.View → Prop) :=
  ∃ s : Finset (SignedWord X.b), s.card ≤ c ∧
    (∀ w ∈ s, X.Rel w ∧ w.length ≤ M) ∧ ∀ x : X.View, x.Kills s → P x

namespace Force
variable {P Q : X.View → Prop}

theorem map (p : X.Force M c P) (f : ∀ x, P x → Q x) : X.Force M c Q := by
  obtain ⟨s,b,w,a⟩ := p
  exact ⟨s,b,w,fun x e => f x (a x e)⟩

theorem weaken (p : X.Force M c P) (le : c ≤ d) : X.Force M d P := by
  obtain ⟨s,b,w,a⟩ := p
  exact ⟨s,Nat.le_trans b le,w,a⟩

theorem plain (p : ∀ x, P x) : X.Force M c P := by
  exact ⟨∅,by simp,by simp,fun x _ => p x⟩

theorem pair (p : X.Force M c P) (q : X.Force M d Q) :
    X.Force M (c+d) (fun x => P x ∧ Q x) := by
  obtain ⟨s,a,ws,ps⟩ := p
  obtain ⟨t,b,wt,qt⟩ := q
  refine ⟨s ∪ t,Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add a b),?_,?_⟩
  · intro w h
    exact (Finset.mem_union.mp h).elim (ws w) (wt w)
  intro x e
  exact ⟨ps x (fun _ hw => e _ (Finset.mem_union_left _ hw)),
    qt x (fun _ hw => e _ (Finset.mem_union_right _ hw))⟩

theorem many {α : Type} {s : Finset α} {R : α → X.View → Prop}
    (p : ∀ i ∈ s, X.Force M c (R i)) :
    X.Force M (s.card*c) (fun x => ∀ i ∈ s, R i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact plain (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    have a := ih (fun j h => p j (Finset.mem_insert_of_mem h))
    apply (a.pair (p i (Finset.mem_insert_self _ _))).map
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact hx.2
    exact hx.1 _ old

theorem all {α : Type} [Fintype α] {R : α → X.View → Prop}
    (p : ∀ i, X.Force M c (R i)) :
    X.Force M (Fintype.card α*c) (fun x => ∀ i, R i x) := by
  rw [← Finset.card_univ]
  exact (many (R:=R) (fun i _ => p i)).map fun _ e i => e i (Finset.mem_univ _)

theorem fin {R : Fin r → X.View → Prop} (p : ∀ i, X.Force M c (R i)) :
    X.Force M (r*c) (fun x => ∀ i, R i x) := by
  simpa only [Fintype.card_fin] using all p

theorem over {α : Type} {s : Finset α} {R : α → X.View → Prop}
    (size : s.card ≤ d) (p : ∀ i ∈ s, X.Force M c (R i)) :
    X.Force M (d*c) (fun x => ∀ i ∈ s, R i x) :=
  (many p).weaken (Nat.mul_le_mul_right _ size)

end Force

abbrev Function (X : Context) := ∀ x : X.View, Fin x.m
def Real (X : Context) (L : Nat) (f : X.Function) :=
  ∃ w, Short X.G X.S X.H L w ∧ ∀ x : X.View, x.val w = f x

namespace Real
variable {f g : X.Function}

theorem atom {w : SignedWord X.b} (h : Short X.G X.S X.H L w) :
    X.Real L (fun x => x.val w) := ⟨w,h,fun _ => rfl⟩

theorem one (X : Context) : X.Real 0 (fun x => x.T.one) :=
  ⟨[],⟨X.sub.1,Nat.le_refl _⟩,fun x => x.hom.one X.sub⟩

theorem mul (a : X.Real L f) (b : X.Real l g) :
    X.Real (L+l) (fun x => x.T.mul (f x) (g x)) := by
  obtain ⟨v,hv,e⟩ := a
  obtain ⟨w,hw,t⟩ := b
  refine ⟨v++w,⟨?_,by rw [List.length_append]; exact Nat.add_le_add hv.2 hw.2⟩,?_⟩
  · unfold Inside
    rw [eval_append]
    exact X.sub.2.1 _ _ hv.1 hw.1
  intro x
  dsimp only
  rw [← e,← t,View.val,eval_append,x.hom _ _ hv.1 hw.1]
  rfl

theorem inv (a : X.Real L f) : X.Real L (fun x => x.T.inv (f x)) := by
  obtain ⟨v,hv,e⟩ := a
  refine ⟨inverse v,⟨?_,by rw [inverse_length]; exact hv.2⟩,?_⟩
  · unfold Inside
    rw [eval_inverse]
    exact X.sub.2.2 _ hv.1
  intro x
  dsimp only
  rw [← e,View.val,eval_inverse,x.hom.inv X.sub hv.1]
  rfl

theorem prod {f : Fin r → X.Function} (p : ∀ i, X.Real L (f i)) :
    X.Real (r*L) (fun x => CellProof.prod x.T r (fun i => f i x)) := by
  induction r with
  | zero => rw [Nat.zero_mul]; exact one X
  | succ r ih =>
    rw [Nat.succ_mul]
    exact (ih (f:=fun i => f i.castSucc) (fun i => p _)).mul (p (Fin.last r))

theorem equation (a : X.Real L f) (b : X.Real l g) (size : L+l ≤ M)
    (valid : X.Valid (fun x => f x = g x)) :
    X.Force M 1 (fun x => f x = g x) := by
  obtain ⟨w,hw,e⟩ := a.mul b.inv
  have exactEq (x : X.View) : x.val w = x.T.one ↔ f x = g x := by
    rw [e,SimpleQuotients.ratio_one]
  have mem : X.Rel w := rel hw.1 (fun i π h => (exactEq _).mpr (valid i π h))
  refine ⟨{w},by simp,?_,fun x h => (exactEq x).mp (h w (Finset.mem_singleton_self _))⟩
  intro v hv
  rw [Finset.mem_singleton.mp hv]
  exact ⟨mem,Nat.le_trans hw.2 size⟩

end Real
end Context
end SWP.RootRelations
