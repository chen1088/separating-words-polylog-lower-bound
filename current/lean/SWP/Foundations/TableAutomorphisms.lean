import SWP.S03GroupWords.Schreier.Quotients
import SWP.S06FactorActions.Schedules.DyadicSchedule

/-! # Automorphisms of finite group tables -/
namespace SWP
open SWP.PositiveWalk SWP.CosetWords

set_option genInjectivity false in
/-- A group automorphism as an explicit group-table bijection. -/
structure GroupAuto (G : FinGroup n) where
  b : FinBij n
  map_mul : ∀ x y, b.toFun (G.mul x y) = G.mul (b.toFun x) (b.toFun y)

end SWP
