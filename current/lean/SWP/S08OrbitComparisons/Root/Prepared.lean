import SWP.S08OrbitComparisons.Root.DirectoryBits

/-! # The full input from the three mixed-row constructions

Choose the model probes before the record and use these very probes
in the book. This fixes the same point numbering and the same model
coordinates for the terminal readers and all three mixed splits. -/
namespace SWP.RootCitations

open SWP.PositiveWalk
open SWP.RootRequests (extraPower extraCost)
open SWP.RootLevel (terminalCost)

namespace Parameters
variable (p : Parameters)

def d := extraPower p.C p.h p.e
def slots := p.s p.d
def terminal (R : Nat) := terminalCost p p.h R p.C p.w (extraCost p p.h)

end Parameters

variable {p : Parameters} {R : Nat}

end SWP.RootCitations
