import SWP.S08OrbitComparisons.Root.Inputs

/-! # Actual period trees and entry owners for the root program

The period search trees are constructed here.  The later modules must fill
their local work and leaf programs; this file makes no such completion claim.
-/
namespace SWP.RootPeriods

open SWP
open SWP.PositiveWalk

/-- Three legal trees with the actual root schedule length and common odd
first parameter. -/
theorem trees (K R steps t : Nat)
    (big : 2 ≤ K) (le : steps ≤ 30*DyadicCalendar.ceilLog K)
    (pos : 0 < R) (fit : R ≤ K^t) :
    ∃ T U V : Periods.Tree, LastTree.Three K R steps 30 t T U V :=
  LastTree.trees big le pos fit

end SWP.RootPeriods
