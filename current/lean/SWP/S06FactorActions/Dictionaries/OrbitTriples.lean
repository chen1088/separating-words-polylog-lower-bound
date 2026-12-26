import SWP.S05SimpleGroups.ErrorBounds
import SWP.S06FactorActions.Orbits.OrbitAction

/-! # One finite enlargement on raw letters and input entries -/

namespace SWP.Triples

section
open SWP.PositiveWalk SWP.Section SWP.Pure
open SWP.Support (Action)
open SWP.Error (Catalogue count stride)
open SWP.SimpleQuotients (Normal)
variable {n m a f d b l r : Nat} {G : FinGroup n} {T : FinGroup m} {H : Fin n → Prop}
  {π : Fin n → Fin m} {A : Action T d} {W : Fin a → Fin n} {E : Fin f → Fin n} {Y : Fin l → Fin m}

def size (a f : Nat) := (stride (count a f))^4

set_option genInjectivity false in
structure Plan (a f : Nat) where
  dir : Catalogue a f
  spell : Fin (size a f) → SignedWord (count a f)
  short : ∀ i, (spell i).length ≤ 4
  lists : ∀ w : SignedWord (count a f), w.length ≤ 4 → ∃ i, spell i = w

theorem plan (a f) : Nonempty (Plan a f) := by
  obtain ⟨cat⟩ := Error.catalogue a f
  obtain ⟨B,h,e⟩ := Error.words (count a f) 4
  exact ⟨⟨cat,B,h,e⟩⟩

namespace Plan
variable (p : Plan a f)

def word (i : Fin (count a f)) : PositiveWord a := (p.dir.word i).map Prod.fst

theorem length (i) : (p.word i).length ≤ 5 := by
  rw [word,List.length_map]
  exact p.dir.short i

theorem covers (i : Fin f) (w : PositiveWord a) (le : w.length ≤ 5) :
    ∃ j, p.dir.source j = i ∧ p.word j = w := by
  obtain ⟨j,e,h⟩ := p.dir.all i (positiveToSigned w)
    (Nat.le_trans (Nat.le_of_eq (positiveToSigned_length _)) le)
  refine ⟨j,e,?_⟩
  rw [word,h]
  suffices back : ∀ w : PositiveWord a, (positiveToSigned w).map Prod.fst = w from back w
  intro v
  induction v with
  | nil => rfl
  | cons z v ih => exact congrArg (List.cons z) ih

def letters (G : FinGroup n) (W : Fin a → Fin n) (E : Fin f → Fin n) (i : Fin (count a f)) :=
  conjugate G (evalPositive G W (p.word i)) (E (p.dir.source i))

def enlarge (G : FinGroup n) (W : Fin a → Fin n) (E : Fin f → Fin n) (i : Fin (size a f)) :=
  evalWord G (p.letters G W E) (p.spell i)

theorem inside (h : Normal G H) (mem : ∀ i, H (E i)) (W : Fin a → Fin n) (i) :
    H (p.letters G W E i) :=
  (h.2 _ _).mpr (mem _)

theorem stays (h : Normal G H) (mem : ∀ i, H (E i)) (W : Fin a → Fin n) (i) :
    H (p.enlarge G W E i) :=
  Powers.word_in h.1 (p.inside h mem W) _

end Plan

theorem project {L : Fin b → Fin n} (h : FiniteSubgroup G H) (hom : Hom G H T π)
    (mem : ∀ i, H (L i)) (w : SignedWord b) :
    π (evalWord G L w) = evalWord T (fun i => π (L i)) w := by
  induction w with
  | nil => exact hom.one h
  | cons l w ih =>
    have ok : H (evalLetter G L l) := by
      have he := Powers.word_in h mem [l]
      rw [CosetWords.eval_single] at he
      exact he
    have e : π (evalLetter G L l) = evalLetter T (fun i => π (L i)) l := by
      obtain ⟨i,s⟩ := l
      cases s with
      | false => exact hom.inv h (mem i)
      | true => rfl
    rw [evalWord,evalWord,hom _ _ ok (Powers.word_in h mem w),e,ih]

end

section
open SWP.PositiveWalk SWP.Section SWP.Pure
open SWP.Support (Action)
open SWP.Error (Catalogue count stride)
open SWP.SimpleQuotients (Normal)
variable {n m a f d b l r : Nat} {G : FinGroup n} {T : FinGroup m} {H : Fin n → Prop}
  {π : Fin n → Fin m} {A : Action T d} {W : Fin a → Fin n} {E : Fin f → Fin n} {Y : Fin l → Fin m}

/-! ## Turning signed three-cycle conjugators into positive raw words -/

def Prescribes (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin n → Fin m) (W : Fin a → Fin n) (Y : Fin l → Fin m) :=
  ∀ j, ∃ i, ∀ x, H x → π (conjugate G (W i) x) = conjugate T (Y j) (π x)

theorem Prescribes.letter (p : Prescribes G H T π W Y) (list : Cycles.Listing A Y)
    (alt : Alternating A) (z : SignedLetter l) :
    ∃ i, ∀ x, H x → π (conjugate G (W i) x) = conjugate T (evalLetter T Y z) (π x) := by
  obtain ⟨j,s⟩ := z
  cases s with
  | true => exact p j
  | false =>
    obtain ⟨k,eq⟩ := list.inv alt j
    have h := p k
    rw [eq] at h
    exact h

theorem Prescribes.lift (p : Prescribes G H T π W Y) (h : Normal G H)
    (list : Cycles.Listing A Y) (alt : Alternating A) (w : SignedWord l) :
    ∃ q : PositiveWord a, q.length = w.length ∧
      ∀ x, H x → π (conjugate G (evalPositive G W q) x) =
        conjugate T (evalWord T Y w) (π x) := by
  induction w with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro x _
    rw [evalPositive,evalWord,conjugate_one,conjugate_one]
  | cons z w ih =>
    obtain ⟨q,len,eq⟩ := ih
    obtain ⟨i,step⟩ := p.letter list alt z
    refine ⟨i::q,congrArg Nat.succ len,?_⟩
    intro x hx
    rw [evalPositive,evalWord,conjugate_mul,conjugate_mul,
      step _ ((h.2 _ _).mpr hx),eq x hx]

theorem Plan.contains (p : Plan a f) (act : Prescribes G H T π W Y) (h : Normal G H)
    (list : Cycles.Listing A Y) (alt : Alternating A) (mem : ∀ i, H (E i)) :
    Error.Contains T Y (fun i => π (E i)) (fun j => π (p.letters G W E j)) := by
  intro i w len
  obtain ⟨q,e,eq⟩ := act.lift h list alt w
  obtain ⟨j,src,word⟩ := p.covers i q (Nat.le_trans (Nat.le_of_eq e) len)
  refine ⟨j,?_⟩
  change π (p.letters G W E j) = conjugate T (evalWord T Y w) (π (E i))
  rw [Plan.letters,word,src,eq _ (mem i)]

theorem Plan.three (p : Plan a f) (act : Prescribes G H T π W Y) (h : Normal G H)
    (hom : Hom G H T π) (list : Cycles.Listing A Y) (alt : Alternating A)
    (big : 5 ≤ d) (mem : ∀ i, H (E i)) (live : ∃ i, π (E i) ≠ T.one)
    (c : Cycles.Three d) : ∃ j, ∀ x, A.act (π (p.enlarge G W E j)) x = c.act x := by
  obtain ⟨i,ne⟩ := live
  have cover := p.contains act h list alt mem
  have first := Error.first big alt list.includeThree (cover.full i) ne
  obtain ⟨g,⟨w,len,rfl⟩,eq⟩ := first.any big list.includeThree c
  obtain ⟨j,hj⟩ := p.lists w len
  refine ⟨j,?_⟩
  rw [enlarge,hj,project h.1 hom (p.inside h mem W)]
  exact eq

end

section
open SWP.PositiveWalk SWP.Section SWP.Pure
open SWP.Support (Action)
open SWP.Error (Catalogue count stride)
open SWP.SimpleQuotients (Normal)
variable {n m a f d b l r : Nat} {G : FinGroup n} {T : FinGroup m} {H : Fin n → Prop}
  {π : Fin n → Fin m} {A : Action T d} {W : Fin a → Fin n} {E : Fin f → Fin n} {Y : Fin l → Fin m}
variable {ρ : Fin b → Fin n → Fin m} {F : Action G b} {σ : Fin n → Fin b → Fin m → Fin m}

/-! ## Lemma 6.24, three-cycles at every nontrivial coordinate -/

/-- The local action list from 6.23. Taking j = i requires no second point. -/
def Raw (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m)
    (W : Fin a → Fin n) (T : FinGroup m) (Y : Fin l → Fin m) :=
  ∀ (i j : Fin b) (y : Fin l), ∃ z, F.act (W z) i = i ∧
    (∀ t, σ (W z) i t = conjugate T (Y y) t) ∧
      (i ≠ j → F.act (W z) j = j ∧ ∀ t, σ (W z) j t = t)

theorem Raw.projects (act : OrbitAction.Realizes G H T ρ F σ)
    (raw : Raw F σ W T Y) (i) : Prescribes G H T (ρ i) W Y := by
  intro y
  obtain ⟨j,e,z,_⟩ := raw i i y
  refine ⟨j,?_⟩
  intro x hx
  have eq := act (W j) i x hx
  rw [e,z] at eq
  exact eq.symm

theorem normal (coord : OrbitAction.Coordinates G H T ρ) : Normal G H :=
  SimpleQuotients.normal_of_closed _ _ coord.normal.group (fun g => coord.normal.stable g trivial)

theorem Plan.every (p : Plan a f) (coord : OrbitAction.Coordinates G H T ρ)
    (act : OrbitAction.Realizes G H T ρ F σ) (raw : Raw F σ W T Y)
    (list : Cycles.Listing A Y) (alt : Alternating A) (big : 5 ≤ d) (mem : ∀ i, H (E i)) :
    (∀ j, H (p.enlarge G W E j)) ∧
    ∀ i, (∃ z, ρ i (E z) ≠ T.one) → Error.Covers A (fun j => ρ i (p.enlarge G W E j)) :=
  ⟨p.stays (normal coord) mem W,fun i live => p.three (raw.projects act i) (normal coord)
    (coord.onto i).mul list alt big mem live⟩

/-- The alphabet and the plan are fixed before the ambient group, its
coordinate action, the raw values, and the live coordinates are specified. -/
theorem enlargement (a f) :
    ∃ p : Plan a f, ∀ n m b l d (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
      (ρ : Fin b → Fin n → Fin m) (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m)
      (A : Action T d) (W : Fin a → Fin n) (Y : Fin l → Fin m) (E : Fin f → Fin n),
      OrbitAction.Coordinates G H T ρ → OrbitAction.Realizes G H T ρ F σ →
      Raw F σ W T Y → Cycles.Listing A Y → Alternating A → 5 ≤ d → (∀ i, H (E i)) →
      (∀ j, H (p.enlarge G W E j)) ∧
      ∀ i, (∃ z, ρ i (E z) ≠ T.one) → Error.Covers A (fun j => ρ i (p.enlarge G W E j)) := by
  obtain ⟨p⟩ := plan a f
  exact ⟨p,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => p.every⟩
namespace Plan
variable (p : Plan a f) {u v : Nat}

def factor (U : Fin a → SignedWord r) (V : Fin f → SignedWord r) (j : Fin (count a f)) :=
  KernelTests.conjugateWord (CosetWords.lift U (positiveToSigned (p.word j))) (V (p.dir.source j))

def substitute (U : Fin a → SignedWord r) (V : Fin f → SignedWord r) (i : Fin (size a f)) :=
  CosetWords.lift (p.factor U V) (p.spell i)

theorem evaluate (G : FinGroup n) (S : Fin r → Fin n)
    (U : Fin a → SignedWord r) (V : Fin f → SignedWord r) (i) :
    evalWord G S (p.substitute U V i) =
      p.enlarge G (fun j => evalWord G S (U j)) (fun j => evalWord G S (V j)) i := by
  rw [substitute,CosetWords.lift_eval,enlarge]
  apply CosetWords.map_eval G G id (fun _ _ => rfl)
  intro j
  dsimp only [id,factor]
  rw [KernelTests.eval_conjugate,CosetWords.lift_eval,evalPositive_asSigned]
  rfl

theorem charge {U : Fin a → SignedWord r} {V : Fin f → SignedWord r}
    (small : ∀ i, (U i).length ≤ u) (len : ∀ i, (V i).length ≤ v) (i) :
    (p.substitute U V i).length ≤ 4*(5*u+v+5*u) := by
  have step (j) : (p.factor U V j).length ≤ 5*u+v+5*u := by
    have h := CosetWords.lift_length U small (positiveToSigned (p.word j))
    rw [positiveToSigned_length] at h
    have le := Nat.le_trans h (Nat.mul_le_mul_right _ (p.length j))
    rw [factor,← Coord.unit_cost,KernelTests.cost_conjugate KernelTests.nat_cost_laws,
      Coord.unit_cost,Coord.unit_cost]
    exact Nat.add_le_add (Nat.add_le_add le (len _)) le
  exact Nat.le_trans (CosetWords.lift_length _ step _) (Nat.mul_le_mul_right _ (p.short i))
end Plan

end

section
open SWP.PositiveWalk SWP.Pure SWP.Support
open SWP.SimpleQuotients

/-- A concrete signed enlargement, in the literal positions of the given
raw conjugators and original errors. -/
def letterList (p : Plan a f) (U : Fin a → SignedWord r) (V : Fin f → SignedWord r) :
    List (SignedWord r) :=
  (Catalog.points (size a f)).map (fun j => p.substitute U V j)

/-- Every original position supplies the corresponding literal directly. -/
theorem Plan.has_old_substitute (p : Plan a f)
    (U : Fin a → SignedWord r) (V : Fin f → SignedWord r)
    {u v : Nat} (raw : ∀ i, (U i).length ≤ u) (old : ∀ i, (V i).length ≤ v)
    (i : Fin f) :
    ∃ w ∈ letterList p U V, w = V i ∧ w.length ≤ 4*(5*u+v+5*u) := by
  obtain ⟨j,src,word⟩ := p.dir.all i [] (Nat.zero_le 5)
  obtain ⟨z,spell⟩ := p.lists [(j,true)] (by decide : 1 ≤ 4)
  refine ⟨p.substitute U V z,Sweep.mem_map_of (Catalog.point z) (p.substitute U V),?_,p.charge raw old z⟩
  unfold Plan.substitute Plan.factor
  rw [spell]
  unfold CosetWords.lift
  rw [src]
  change KernelTests.conjugateWord (CosetWords.lift U (positiveToSigned (p.word j))) (V i) ++ [] = V i
  have raw_nil : p.word j = ([] : PositiveWord a) := by
    change (p.dir.word j).map Prod.fst = []
    rw [word]
    rfl
  rw [raw_nil]
  change KernelTests.conjugateWord (CosetWords.lift U []) (V i) ++ [] = V i
  have hnil : KernelTests.inverse ([] : SignedWord r) = [] := rfl
  unfold KernelTests.conjugateWord CosetWords.lift
  rw [List.nil_append,hnil,List.append_nil,List.append_nil]

end

end SWP.Triples
