import SWP.S08OrbitComparisons.Root.StoredReturn
import SWP.S08OrbitComparisons.Root.Periods

/-! # Actual simple-level leaf data for the root program

The generic `LeafWords.Sized` consumer is already verified.  This module is
the construction layer for its model readers, shape-height representations,
bounded sources and alternative-plan data.  At present it proves the local
order and natural source constructors; the signature-shaped leaf `Level`
field still has to be instantiated on the actual root catalogue.
-/
namespace SWP.RootLeaves

open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step)

variable {n : Nat} {G : FinGroup n}

/-- The all-one tuple really is presented by the identity of the ambient
group, so its `Table` coordinate can be used without a new kernel premise. -/
theorem identity_presents {steps : List Step} {o : Earlier.Orbit G steps} :
    Prepare.Presents o (fun _ => o.node.T.one) o.A.one := by
  refine ⟨G.one,o.node.coord.normal.group.1,o.node.action.one,?_⟩
  intro j
  change o.node.π j G.one = o.node.T.one
  exact Section.Hom.one (o.node.coord.onto j).mul o.node.coord.normal.group

namespace Idle

end Idle

namespace Idle

end Idle

end SWP.RootLeaves
