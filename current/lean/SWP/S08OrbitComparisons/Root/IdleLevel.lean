import SWP.S08OrbitComparisons.Root.Leaves

/-! # Identity terminal data on the literal simple-model list

A simple schedule level already lists every model whose kernel is removed.
The corresponding `RecordRead.Frames` has one entry per listed model and
allows every onto representation.  This avoids enumerating all source maps.
The identity encoding uses the explicit simple quotient epimorphism stored
in `Catalogue.Valid`, with injectivity obtained from its simple kernel.
-/

namespace SWP.RootIdleLevel

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model term)
open SWP.Earlier (Orbit)

variable {n b : Nat} {G : FinGroup n} {steps : List Step}

/-- The epimorphism recorded in a valid catalogue entry is an isomorphism
because a nontrivial quotient of a simple group has trivial kernel. -/
theorem valid_iso {o : Orbit G steps}
    {D : Model} {f : Fin o.node.d → Fin D.size}
    (epi : SimpleQuotients.Epi o.node.T D.group f) : Readout.Iso o.node.T D.group f := by
  refine ⟨epi,?_⟩
  intro x y eq
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply OrbitBudget.kernel_trivial o.node.coord.simple.2
    (Catalogue.live D.simple) epi
  rw [epi.map_mul,epi.inv,eq,D.group.mul_inv]

/-- Compose a literal coordinate quotient with the model isomorphism. -/
def coordinate_map {o : Orbit G steps} {D : Model}
    (f : Fin o.node.d → Fin D.size) (j : Fin o.node.b) : Fin n → Fin D.size :=
  fun g => f (o.node.π j g)

theorem coordinate_onto {o : Orbit G steps} {D : Model}
    {f : Fin o.node.d → Fin D.size} (epi : SimpleQuotients.Epi o.node.T D.group f)
    (j : Fin o.node.b) :
    Onto G (term G steps o.level) D.group (coordinate_map f j) := by
  constructor
  · intro a b ha hb
    unfold coordinate_map
    rw [(o.node.coord.onto j).mul a b ha hb,epi.map_mul]
  intro z
  obtain ⟨y,rfl⟩ := epi.onto z
  obtain ⟨g,hg,rfl⟩ := (o.node.coord.onto j).surj y
  exact ⟨g,hg,rfl⟩

end SWP.RootIdleLevel
