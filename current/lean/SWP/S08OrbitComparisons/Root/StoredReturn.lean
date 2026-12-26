import SWP.S07OrbitRouting.Routing.StoredCalls

/-! # Return to the original keys with a single charge for the dictionary -/
namespace SWP.Stored
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Family Refinement)
open SWP.ControlGate (Values)
open SWP.Periods (Tree)
variable {a b c d f h l m n p q r s u v w C K N Q : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat}
  {J : Keys O q} {A : Fin q → Prop} {R : Dictionary 2 b} {I : Dictionary b b}
  {V W X : PositiveWord b} {req : Fin N → Values O} {α β : Fin b} {tr : Tree}
variable {pairs : Fin steps.length → PositiveWord b × PositiveWord b}
variable {F : Fin r → Nat}
variable {Z : Keys O Q} {X₀ : Refinement J Z F (K^10)}
open SWP.RootWords (Done limit initial factor budget)
open SWP.Gain (Pair)
variable {code : Pair b 2}
open SWP.RootWords (Levels Entry Frame OrdinaryWork Shapes plainPower)

open RootWords (forgetful)

theorem Program.forget (p : Program K c s h w u S R I code X₀ A req tr)
    (f : Frame K s v gen lab O req) (fam : Family J A)
    (rounds : steps.length = 3*DyadicCalendar.rounds K) (few : b ≤ K^h)
    (apart : LeafWords.Apart R α β) :
    Done S R (forgetful b) J A req
      (budget K (limit K (initial h w u)) (factor c s v) (tr.depth+1)) := by
  obtain ⟨V,l,a⟩ := (p.run f fam rounds few apart).solution
  obtain ⟨W,m,q⟩ := ControlGate.forget X₀ f.big p.keys (Nat.le_refl (K^c)) fam f.prior
    (f.unitAt _ _) (p.refine V a) a
  rw [RootWords.budget_step]
  exact ⟨W,RootWords.free (Nat.le_trans m
    (Nat.mul_le_mul (Nat.pow_le_pow_right f.pos (RootWords.prefix_le c s v)) l)),q⟩

def Last (K c s h w u : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b)
    (J : Keys O q) (A : Fin q → Prop) (req : Fin N → Values O) (tr : Tree) :=
  ∃ I F, ∃ Z : Keys O (q*K^10), ∃ X : Refinement J Z F (K^10),
    ∃ code, Program K c s h w u S R I code X A req tr

theorem last {Z : Keys O (q*K^10)} {X : Refinement J Z F (K^10)}
    (entry : Entry K h w S J A tr I F Z X)
    (keys : q*K^10 ≤ K^s)
    (levels : ∀ d C, Family Z C → LastTree.Reach Z X.color tr (X.Back A) C d →
      (∃ z, C z) → Levels K u S Z C req)
    (work : ∀ code, OrdinaryWork K c s (letters G S code I) (binary R (read code I)) (partner code)
      Z X.color req (limit K (plainPower h w u+1)) tr (X.Back A))
    (refine : Shapes K c s S R Z (X.Back A) req) :
    Last K c s h w u S R J A req tr := by
  obtain ⟨code⟩ := Gain.pairs b 2
  exact ⟨I,F,Z,X,code,keys,entry,levels,work code,refine⟩

end SWP.Stored
