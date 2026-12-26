import SWP.S08OrbitComparisons.Root.WordsTree
import SWP.S07OrbitRouting.Relations.RootPairImages

/-! # Calendar for lists of generators of joint images -/

namespace SWP.RootPairs

section
open SWP.PositiveWalk
open SWP.DyadicCalendar (rounds)
open SWP.Gate (Bound)
open SWP.LeafWords (charge index rate)
open SWP.LevelNames (Short Inside)
open SWP.Schedule (term term_normal Step Model Simple)
open SWP.OrbitBudget (entry)
open SWP.RecordRead (spent allowance)
open SWP.Readout (letter letter_eval)
open SWP.Probability (sumFin)
variable {n b a K h u i j L : Nat} {G : FinGroup n} {H : Fin n → Prop} {S : Fin b → Fin n}
  {Y : Fin a → SignedWord b} {A : Family G K} {steps : List Step} {mods : List Model}

theorem trials (big : 2 ≤ K) : CellProof.trials K ≤ K^14 := by
  have two : Bound K 1 2 := ⟨by simpa using big⟩
  have four : Bound K 2 4 := Bound.num big (by decide)
  have eight : Bound K 3 8 := Bound.num big (by decide)
  have one : Bound K 0 1 := ⟨Nat.le_refl _⟩
  have sq : Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  exact (((eight.prod sq).prod ((two.prod sq).plus one big)).prod
    ((four.prod sq).plus one big)).le

def base (K i) := 2^(charge K (index i))
def fee (K h u i) := rate K (h+27+2*h+3) u i
def cap (h u) := 3*(h+27+2*h+3+u+3)*50

theorem base_ge (K i) : K ≤ base K i :=
  Nat.le_trans (DyadicCalendar.ceilLog_spec K).1
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem step_cost (big : 2 ≤ K) (letters : a ≤ K^h) (i u L) {x}
    (le : x ≤ a*a*(4*L) ∨ x ≤ base K i ^ u * L) :
    2*(K^(h+26)*L) + x ≤ 2^(fee K h u i)*L := by
  have room := base_ge K i
  have two := Nat.le_trans big room
  have fixed : Bound (base K i) (h+27) (2*K^(h+26)) := by
    constructor
    rw [Nat.pow_succ (base K i) (h+26),Nat.mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left room _) two
  have scale : Bound (base K i) (2*h+3+u) (a*a*4) := by
    have size : Bound (base K i) h a := ⟨Nat.le_trans letters (Nat.pow_le_pow_left room _)⟩
    have four : Bound (base K i) 2 4 := Bound.num two (by decide)
    exact ⟨Nat.le_trans ((size.prod size).prod four).le
      (Nat.pow_le_pow_right (by omega) (by omega))⟩
  have rest : x ≤ base K i^(2*h+3+u)*L := by
    rcases le with small | rel
    · rw [← Nat.mul_assoc] at small
      exact Nat.le_trans small (Nat.mul_le_mul_right _ scale.le)
    exact Nat.le_trans rel (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.add_le_add_left rest _) ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have high : Bound (base K i) (2*h+3+u) (base K i^(2*h+3+u)) := ⟨Nat.le_refl _⟩
  apply Nat.le_trans (fixed.plus high two).le
  unfold base fee rate
  rw [← Nat.pow_mul,Nat.mul_comm (charge _ _)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem cost (big : 2 ≤ K) (fit : i ≤ 3*rounds K) (h u) :
    allowance (fee K h u) i 1 ≤ RootWords.limit K (cap h u) := by
  have mono : spent (fee K h u) i ≤ spent (fee K h u) (3*rounds K) := by
    generalize 3*rounds K = n' at fit ⊢
    induction fit with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  rw [allowance,Nat.mul_one]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans mono
    ((LeafWords.rate_costs K (h+27+2*h+3) u).total big))

structure ListAt (A : Family G K) (S : Fin b → Fin n) (H : Fin n → Prop) (h L : Nat) where
  a : Nat
  Y : Fin a → SignedWord b
  size : a ≤ K^h
  words : ∀ i, Short G S H L (Y i)
  joint : A.Joint S H Y

theorem initial (A : Family G K) (gen : CosetWords.SignedGenerates G S) (size : b ≤ K^h)
    (steps : List Step) : Nonempty (ListAt A S (term G steps 0) h 1) := by
  refine ⟨⟨b,letter,size,fun _ => ⟨trivial,Nat.le_refl _⟩,?_⟩⟩
  intro i x _
  obtain ⟨w,rfl⟩ := gen x
  refine ⟨w,?_⟩
  rw [CosetWords.lift_eval, show (fun i => evalWord G S (letter i)) = S from funext (letter_eval G S)]

/-- Total relator length and completeness are required only for a
simple step, on the specific list in use at that step. -/
def Relations (_p : ListAt A S H h L) [DecidablePred H] (sub : FiniteSubgroup G H)
    (mods : List Model) (B : Nat) :=
  ∃ f, ∃ W : Fin f → SignedWord b, (∀ j, Inside G S (Simple G H mods) (W j)) ∧
    sumFin f (fun j => (W j).length) ≤ B*L ∧
    ∀ i x, Compression.Closure (A.images sub i).T
      (LevelNames.reading G S (A.images sub i).π W) x ↔
        Simple (A.images sub i).T CosetWords.Whole mods x

def Supply (A : Family G K) (S : Fin b → Fin n) (steps : List Step) (h u : Nat) :=
  ∀ i, i < steps.length → ∀ mods, entry steps i = some (.simple mods) →
    ∀ L, 1 ≤ L → ∀ p : ListAt A S (term G steps i) h L,
      Relations p (term_normal G steps i).group mods (base K i ^ u)

theorem throughout (gen : CosetWords.SignedGenerates G S) (big : 2 ≤ K)
    (size : b ≤ K^h) (wide : 14 ≤ h) (rels : Supply A S steps h u) (le : i ≤ steps.length) :
    Nonempty (ListAt A S (term G steps i) h (allowance (fee K h u) i 1)) := by
  have small := Nat.le_trans (trials big) (Nat.pow_le_pow_right (by omega : 0 < K) wide)
  induction i with
  | zero => exact initial A gen size steps
  | succ i ih =>
    obtain ⟨p⟩ := ih (Nat.le_of_succ_le le)
    have sub := (term_normal G steps i).group
    obtain ⟨t,stage⟩ := OrbitTests.exists_entry le
    rw [OrbitTests.step_eq G stage, RecordRead.recur]
    cases t with
    | derived =>
      obtain ⟨l,s,Z,w,j⟩ := p.joint.derived big p.size sub p.words
      exact ⟨⟨l,Z,Nat.le_trans s small,fun k => ⟨(w k).1,Nat.le_trans (w k).2
        (step_cost big p.size i u _ (.inl (Nat.le_refl _)))⟩,j⟩⟩
    | simple mods =>
      obtain ⟨f,W,mem,bound,done⟩ := rels i le mods stage _ (RecordRead.initial _ _ _) p
      obtain ⟨l,s,Z,w,j⟩ := p.joint.simple big p.size sub p.words mem done
      exact ⟨⟨l,Z,Nat.le_trans s small,fun k => ⟨(w k).1,Nat.le_trans (w k).2
        (step_cost big p.size i u _ (.inr bound))⟩,j⟩⟩

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step term)
open SWP.LevelNames (Short Inside reading)
variable {n b a m K h u i r q L : Nat} {G : FinGroup n} {H : Fin n → Prop} {S : Fin b → Fin n}
  {A : Family G K} {steps : List Step} {T : FinGroup m} {π ρ : Fin n → Fin m} {V : SignedWord b}
  {W : Fin q → SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m}

/-! ## The same short list serves all simple probes at a level -/

theorem lists (gen : CosetWords.SignedGenerates G S) (big : 2 ≤ K)
    (size : b ≤ K^h) (wide : 14 ≤ h) (rels : Supply A S steps h u)
    (length : steps.length = 3*DyadicCalendar.rounds K) (le : i ≤ steps.length) :
    Nonempty (ListAt A S (term G steps i) h (RootWords.limit K (cap h u))) := by
  obtain ⟨p⟩ := throughout gen big size wide rels le
  have bound := cost big (Nat.le_trans le (Nat.le_of_eq length)) h u
  exact ⟨⟨p.a,p.Y,p.size,fun j => ⟨(p.words j).1,Nat.le_trans (p.words j).2 bound⟩,p.joint⟩⟩

namespace ListAt
variable [DecidablePred H] (p : ListAt A S H h L)

theorem generates (sub : FiniteSubgroup G H) (hs : SimpleQuotients.NonabelianSimple T)
    (ep : Onto G H T π) : CosetWords.SignedGenerates T (reading G S π p.Y) :=
  p.joint.generates sub (fun j => (p.words j).1) hs ep

/-- Equality on the short list gives equality on the subgroup in fixed
coordinates. In particular the kernels coincide. -/
theorem agrees (sub : FiniteSubgroup G H) (hs : SimpleQuotients.NonabelianSimple T)
    (left : Onto G H T π) (right : Onto G H T ρ)
    (eq : ∀ j, reading G S π p.Y j = reading G S ρ p.Y j) (x) (hx : H x) :
    π x = ρ x := by
  have inside := fun j => (p.words j).1
  obtain ⟨w,l,r⟩ := p.joint.lift sub inside hs left hs right x hx
  rw [← l, ← r, (LevelNames.project sub left.mul inside w).2,
    (LevelNames.project sub right.mul inside w).2,funext eq]

theorem edges (x : EdgeRead.View G S H T W V D P) : EdgeRead.Joint x p.Y :=
  fun i j => p.joint.lift x.coords.normal.group (fun j => (p.words j).1)
    x.coords.simple (x.coords.onto i) x.coords.simple (x.coords.onto j)

theorem distinct (x : EdgeRead.View G S H T W V D P) : x.distinguishes p.Y :=
  x.from_pair (fun j => (p.words j).1) (p.edges x)

end ListAt

end

end SWP.RootPairs
