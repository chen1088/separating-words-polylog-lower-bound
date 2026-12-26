import SWP.S08OrbitComparisons.Root.EarlyRun
import SWP.S08OrbitComparisons.Root.StoredDirectory

/-! # The last tree runs over the paired alphabet -/
namespace SWP.RootSearch.Data

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.RootRequests (Labels Book)
open SWP.RootCompact (firstPower)
open SWP.RootWords
open SWP.OneSplit (Both)
open SWP.LastTree (Family)

variable {n K C h w p Δ e c s v u t d R : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {steps : List Step}

structure StoredMixed (a : Data K C h w p Δ G gen steps) {l : Labels a.models}
    (b : Book l e t) (c s u : Nat) : Prop where
  firstRows : ∀ A cut, Family a.J A → cut.Legal (K^firstPower C) →
      Both a.J A a.firstTag cut →
      Controls.Calls a b c s (limit K (initial h w u)) A a.firstTag cut
  secondRows : ∀ A cut, Family a.J A → cut.Legal (K^10) →
      Both a.J A a.secondTag cut →
      Controls.Calls a b c s (limit K (initial h w u)) A a.secondTag cut
  lastRows : ∀ z base, Family a.J base →
      Entry K h w a.lettersAt a.J base a.V (a.bank z).I (a.bank z).F (a.bank z).Z (a.bank z).X →
      ∀ code : Gain.Pair a.b 2, ∀ A cut, Family (a.bank z).Z A → (∀ j, A j → (a.bank z).X.Back base j) →
        cut.Legal (K^10) → Both (a.bank z).Z A (a.bank z).X.color cut →
        ∀ L, limit K (plainPower h w u+1) ≤ L →
          Column K c s (Stored.letters G a.lettersAt code (a.bank z).I)
            (Stored.binary a.R (Stored.read code (a.bank z).I)) (Stored.partner code)
            (a.bank z).Z A (a.bank z).X.color cut b.req L

namespace Controls
open SWP.LastTree (Reach)
open SWP.Periods (Tree)
open SWP.AltInvert (Dictionary)

variable {a : Data K C h w p Δ G gen steps} {l : Labels a.models} {b : Book l e t}
  (g : a.Controls l b s v)
include g

theorem pairedWork {m B} {S : Fin m → Fin n} {E : Dictionary 2 m} {I : Dictionary m m} (cost : s ≤ c) (z) {tr : Tree} (formed : tr.WellFormed (K^10))
    (base : Fin (a.q * K^10) → Prop)
    (rows : ∀ A cut, Family (a.bank z).Z A → (∀ j, A j → base j) → cut.Legal (K^10) →
      Both (a.bank z).Z A (a.bank z).X.color cut → ∀ L, B ≤ L →
        Column K c s S E I (a.bank z).Z A (a.bank z).X.color cut b.req L)
    (A) (fam : Family (a.bank z).Z A) (inside : ∀ j, A j → base j) :
    OrdinaryWork K c s S E I (a.bank z).Z (a.bank z).X.color
      b.req B tr A := by
  induction tr generalizing A with
  | leaf => exact .leaf
  | fork cut T U left right =>
    obtain ⟨ok, leftOk, rightOk⟩ := formed
    have room := Nat.le_trans g.room cost
    refine .fork ⟨b.reinstall g.frame.pos room g.refined (g.reads z),
      fun _ => b.shapes g.frame.pos room g.refined (g.reads z),
      rows A cut fam inside ok⟩ ?_ ?_
    · exact left leftOk _ (fam.child g.frame.prior) (fun j h => inside j h.1.1)
    exact right rightOk _ (fam.child g.frame.prior) (fun j h => inside j h.1.1)

theorem solution (cost : s ≤ c) (len : steps.length = 3*DyadicCalendar.rounds K)
    (rows : a.StoredMixed b c s u)
    (levels : ∀ z base, Family a.J base →
      Entry K h w a.lettersAt a.J base a.V (a.bank z).I (a.bank z).F (a.bank z).Z (a.bank z).X →
      ∀ d A, Family (a.bank z).Z A →
        Reach (a.bank z).Z (a.bank z).X.color a.V ((a.bank z).X.Back base) A d →
        (∃ j, A j) → Levels K u a.lettersAt (a.bank z).Z A b.req) :
    Done a.lettersAt a.R (forgetful a.b) a.J (Catalogue.root a.J) b.req
      (limit K (exponent c s v h w u 30 (firstPower C))) := by
  obtain ⟨α,β,apart⟩ := a.apart
  have result : Done a.lettersAt a.R (forgetful a.b) a.J (Catalogue.root a.J) b.req
      (budget K (limit K (initial h w u)) (factor c s v) (depth a.T a.U a.V)) := by
    have e : depth a.T a.U a.V = (a.V.depth+1+a.U.depth)+a.T.depth := by
      unfold depth
      omega
    rw [e,← budget_add,← budget_add]
    apply g.earlyRun cost a.trees.first.1 rows.firstRows _ (Catalogue.family a.J)
      (Nat.le_trans (budget_base g.frame.pos _ _ _) (budget_base g.frame.pos _ _ _))
    intro d A _ v₁
    apply g.earlyRun cost a.trees.second.1 rows.secondRows A ‹Family a.J A›
      (budget_base g.frame.pos _ _ _)
    intro e B fam v₂
    obtain ⟨z,entry⟩ := a.entry d A e B v₁ fam v₂
    obtain ⟨_,_,_,_,_,program⟩ := Stored.last entry g.refined (levels z B fam entry)
      (fun code => g.pairedWork cost z a.trees.third.1 _ (rows.lastRows z B fam entry code) _
        (fam.back (a.bank z).X) (fun _ y => y)) (g.late cost z _).2
    exact program.forget g.frame fam len a.letters apart
  exact result.mono (price K _ _ (depth_le g.frame.big a.trees))

end Controls
end SWP.RootSearch.Data
