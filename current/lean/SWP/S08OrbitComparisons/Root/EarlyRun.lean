import SWP.S08OrbitComparisons.Root.Prepared

/-! # Passing the extra-call solutions to the two parity searches

The parity test uses the action of a particular singleton involution
in a quotient. Retain the calls themselves until the column is built. -/
namespace SWP.RootSearch.Data.Controls

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.RootRequests (Labels Book)
open SWP.RootWords
open SWP.OneSplit (Both)
open SWP.LastTree (Family)
open SWP.Periods (Tree Test)

variable {n K C h w p Δ e c s v t B H : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {steps : List Step} {a : Data K C h w p Δ G gen steps} {l : Labels a.models} {b : Book l e t}
  (g : a.Controls l b s v)

open SWP.TwoLeaves (Visit)

def Calls (a : Data K C h w p Δ G gen steps) {l : Labels a.models}
    (b : Book l e t) (c s B : Nat) (A : Fin a.q → Prop) (tag : Fin a.q → Nat) (cut : Test) :=
  ∀ L, B ≤ L → Below a.lettersAt a.R (forgetful a.b) a.J A tag cut b.req L →
    Column K c s a.lettersAt a.R (forgetful a.b) a.J A tag cut b.req L

include g in
theorem earlyRun {tag : Fin a.q → Nat} {tr : Tree} {L} (cost : s ≤ c)
    (formed : tr.WellFormed H)
    (rows : ∀ A cut, Family a.J A → cut.Legal H → Both a.J A tag cut →
      Calls a b c s B A tag cut)
    (A) (fam : Family a.J A) (start : B ≤ L)
    (leaves : ∀ d D, Family a.J D → Visit a.J tag tr A D d →
      Done a.lettersAt a.R (forgetful a.b) a.J D b.req L) :
    Done a.lettersAt a.R (forgetful a.b) a.J A b.req (budget K L (factor c s v) tr.depth) := by
  induction tr generalizing A with
  | leaf =>
    rw [Tree.depth,budget_zero]
    exact leaves _ _ fam .leaf
  | fork cut T U left right =>
    obtain ⟨ok,leftOk,rightOk⟩ := formed
    rw [Tree.depth,budget_step]
    let m := max T.depth U.depth
    have below : Below a.lettersAt a.R (forgetful a.b) a.J A tag cut b.req
        (budget K L (factor c s v) m) := by
      intro dir D f move
      have br := ControlGate.branches T.depth U.depth
      cases dir with
      | false =>
        exact (left leftOk D f (fun d E h e => leaves d E h (.left move e))).mono
          (budget_mono g.frame.pos br.1 _ _)
      | true =>
        exact (right rightOk D f (fun d E h e => leaves d E h (.right move e))).mono
          (budget_mono g.frame.pos br.2 _ _)
    rw [factor,Nat.pow_add,Nat.mul_assoc]
    apply reinstall g.frame g.keys fam _ (g.early cost A).1
    rcases OneSplit.dichotomy (active fam g.frame.prior) tag cut with both|⟨dir,all⟩
    · exact splice g.frame g.keys fam (below.ordinary fam g.frame.prior false)
        (below.ordinary fam g.frame.prior true) (g.early cost _).2
        (rows A cut fam ok both _ (Nat.le_trans start (budget_base g.frame.pos _ _ _)) below)
    obtain ⟨V,le,sol⟩ := below.ordinary fam g.frame.prior dir
    exact ⟨V,le.mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos g.frame.pos)),OneSplit.single all sol⟩

end SWP.RootSearch.Data.Controls
