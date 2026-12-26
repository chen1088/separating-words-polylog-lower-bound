import SWP.S06FactorActions.Orbits.OrbitPullNode

/-! # Lemma 6.11, strict prerequisites are exactly the point pullbacks -/
namespace SWP.OrbitPull
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (term Step)
variable {n m r i : Nat} {G : FinGroup n} {A : FinGroup m} {P : FinGroup r} {ψ : Fin n → Fin m}
  {θ : Fin n → Fin r} {x : Fin n} {steps : List Step}

theorem pullback (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier) (x) :
    Passed G steps i A ψ x ↔ OrbitTests.Pullbacks G P θ steps i x :=
  ⟨coordinates a sch,passed a sch⟩

end SWP.OrbitPull
