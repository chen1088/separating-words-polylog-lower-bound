import SWP.S04Periods.PeriodTrees
import SWP.S07OrbitRouting.Routing.ExtraCallsPartition

/-! # One pair per used level, with a common reference power for all constituents -/

namespace SWP.ExtraCalls
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step)
open SWP.Earlier (Orbit Prior Catalogue)
variable {a b d e h i j m n q r s v w K L : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {F D : Fin r → Nat} {x y : Fin r} {p : Nat}
variable {Z : Keys O q} {T : Fin s → Nat} {B₀ : Split O q s}
open AltInvert (Dictionary)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {P : PositiveWord b}
variable {pins : ∀ x, Pin (O x)}
variable {refs : Fin steps.length → PositiveWord b}
  {family : Fin steps.length → PositiveWord b × PositiveWord b}

def Ready (S : Fin b → Fin n) (U : Dictionary 2 b) (B₀ : Split O q s)
    (pins : ∀ x, Pin (O x)) (refs : Fin steps.length → PositiveWord b) (K : Nat) :=
  ∀ j : Fin steps.length, Needed B₀ j.val →
    Prepared S U B₀.Z (Call B₀ j.val) pins (refs j) K

def PairAt (S : Fin b → Fin n) (U : Dictionary 2 b) (B₀ : Split O q s)
    (pins : ∀ x, Pin (O x)) (refs : Fin steps.length → PositiveWord b) (K : Nat)
    (j : Fin steps.length) (pair : PositiveWord b × PositiveWord b) :=
  (Needed B₀ j.val → ∃ m, m ≤ K ∧ pair.2 = copies (refs j) m ∧ Variant U pair.1 pair.2 ∧
    Prescribed B₀.Z (Call B₀ j.val) (Mark B₀ j.val) pins (diff G S pair.1 pair.2)) ∧
  (¬Needed B₀ j.val → pair = ([],[]))

def Family (S : Fin b → Fin n) (U : Dictionary 2 b) (B₀ : Split O q s)
    (pins : ∀ x, Pin (O x)) (refs : Fin steps.length → PositiveWord b) (K : Nat)
    (family : Fin steps.length → PositiveWord b × PositiveWord b) :=
  ∀ j, PairAt S U B₀ pins refs K j (family j)

theorem choose (ready : Ready S U B₀ pins refs K) :
    ∃ pairs, Family S U B₀ pins refs K pairs := by
  apply CosetWords.finite_selection
  intro j
  rcases needed B₀ j.val with yes | no
  · obtain ⟨m,le,get⟩ := ready j yes
    obtain ⟨P,v,p⟩ := get _ (selection B₀ _)
    exact ⟨(P,copies (refs j) m),fun _ => ⟨m,le,rfl,v,p⟩,fun e => (e yes).elim⟩
  exact ⟨([],[]),fun e => (no e).elim,fun _ => rfl⟩

def Seen (S : Fin b → Fin n) (B₀ : Split O q s)
    (family : Fin steps.length → PositiveWord b × PositiveWord b) (x : Fin r) :=
  ∃ j : Fin steps.length, Needed B₀ j.val ∧
    (O x).θ (diff G S (family j).1 (family j).2) ≠ (O x).P.one

theorem Family.yes (sch : Projective.Schreier) (p : Family S U B₀ pins refs K family)
    (h : B₀.R x) : Seen S B₀ family x := by
  obtain ⟨y,w⟩ := locate h
  have mark : Mark B₀ (O y).level (B₀.Z.key y) := ⟨y,x,w,rfl,rfl⟩
  let j : Fin steps.length := ⟨_,mark.bound⟩
  have ne : Needed B₀ j.val := ⟨_,mark⟩
  obtain ⟨_,_,_,_,a⟩ := (p j).1 ne
  exact ⟨j,ne,a.separates sch w rfl⟩

theorem Family.no (cat : Catalogue O) (p : Family S U B₀ pins refs K family)
    (h : B₀.Sside x) : ¬Seen S B₀ family x := by
  rintro ⟨j,need,hit⟩
  obtain ⟨_,_,_,_,a⟩ := (p j).1 need
  exact hit ((a.quiet h).fixed cat)

section
open Periods (Test threshold prime_mem)
variable {active : Fin r → Prop} {attr tag : Fin q → Nat} {test : Test}

/-! ## Realizing the split by a legal test from the period tree -/

def limits (test : Test) (i : Fin test.selected.length) :=
  threshold test.exp (test.selected.get i)

theorem powers (ok : test.Legal L) (i) :
    ∃ p a, Periods.Prime p ∧ limits test i = p^(a+1) :=
  ⟨_,_,(prime_mem.mp (ok.2 _ (List.get_mem test.selected i)).1).1,rfl⟩

theorem period (test : Test) (d) :
    test.answer d = true ↔ Hits (limits test) d := by
  constructor
  · intro e
    obtain ⟨p,pm,dv⟩ := (test.hit d).mp e
    obtain ⟨i,rfl⟩ := List.get_of_mem pm
    exact ⟨i,dv⟩
  rintro ⟨i,dv⟩
  exact (test.hit _).mpr ⟨_,List.get_mem _ i,dv⟩

def splitAt (weights : Weights Z F D attr tag) (ok : test.Legal L)
    (ac : ∀ x, active x ∨ ¬active x) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Split O q test.selected.length :=
  ⟨Z,active,F,D,attr,tag,weights,limits test,powers ok,ac,pr⟩

theorem answer (weights : Weights Z F D attr tag) (ok : test.Legal L)
    (ac : ∀ x, active x ∨ ¬active x) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) (h : active x) :
    (splitAt weights ok ac pr).R x ↔ test.answer (tag (Z.key x)) = true := by
  rw [weights.given]
  exact ⟨fun a => (period test _).mpr a.2,fun e => ⟨h,(period test _).mp e⟩⟩

end

section
open Periods (Test)
variable {active : Fin r → Prop} {attr tag : Fin q → Nat} {test : Test}

/-! ## Separation by the extra calls in the first and second period trees -/

theorem Family.separation (sch : Projective.Schreier) (cat : Catalogue O)
    (p : Family S U B₀ pins refs K family) (h : B₀.active x) :
    B₀.R x ↔ Seen S B₀ family x := by
  refine ⟨p.yes sch,?_⟩
  intro seen
  rcases hits_cases B₀.T (B₀.D x) with yes | no
  · exact ⟨h,yes⟩
  exact (p.no cat ⟨h,no⟩ seen).elim

theorem witness_pairs (sch : Projective.Schreier) (cat : Catalogue O)
    (p : Ready S U B₀ pins refs K) :
    ∃ family, Family S U B₀ pins refs K family ∧
      ∀ x, B₀.active x → (B₀.R x ↔ Seen S B₀ family x) := by
  obtain ⟨pairs,w⟩ := choose p
  exact ⟨pairs,w,fun _ h => w.separation sch cat h⟩

theorem route (sch : Projective.Schreier) (cat : Catalogue O)
    (weights : Weights Z F D attr tag) (ok : test.Legal L)
    (ac : ∀ x, active x ∨ ¬active x) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (p : Ready S U (splitAt weights ok ac pr) pins refs K) :
    ∃ family, Family S U (splitAt weights ok ac pr) pins refs K family ∧
      ∀ x, active x → (test.answer (D x) = true ↔
        ∃ j : Fin steps.length, Needed (splitAt weights ok ac pr) j.val ∧
          (O x).image S (family j).1 ≠ (O x).image S (family j).2) := by
  obtain ⟨pairs,w,iff⟩ := witness_pairs sch cat p
  refine ⟨pairs,w,?_⟩
  intro x h
  have e := answer weights ok ac pr h
  rw [weights.given] at e
  refine e.symm.trans ((iff x h).trans ?_)
  constructor
  · rintro ⟨j,need,ne⟩
    exact ⟨j,need,fun eq => ne ((passed (O x).node.point).mpr eq)⟩
  rintro ⟨j,need,ne⟩
  exact ⟨j,need,fun eq => ne ((passed (O x).node.point).mp eq)⟩

end

end SWP.ExtraCalls
