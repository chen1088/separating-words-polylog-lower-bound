import SWP.S08OrbitComparisons.Assembly.OrbitSlots

set_option linter.unusedVariables false

/-! # Response at one point (8.13)

`orbit-merge.tex`, Lemma 8.13 (`lem:orbit-response`): on the accepted
cycle the segment response is
`F(Q)_i = Q_i * f_i(Q_{σ(i)})`.

The finite word computation is exact.  Changing the first entry of a
reference `H :: w` to `q*H :: v` has left difference
`q * Ad_H(leftDifference(w,v))`.  Lemma 8.2 in `SWP.OrbitSlots` identifies
the conjugated tail difference with the ordered product of the transported
later changes.  This is precisely the displayed response formula.
Keeping the reference tail unchanged gives the identity contribution, and
replacing the first entry by the identity instead gives response `1`, the
off-cycle case.

No `propext`, choice, quotient, function extensionality or `simp` is used.
-/

namespace SWP.OrbitResponse

open SWP.PositiveWalk SWP.OrbitSlots

variable {n : Nat}

/-- The left difference of a variant and a reference word. -/
def segmentDifference (G : FinGroup n) (w v : List (Fin n)) : Fin n :=
  G.mul (prod G v) (G.inv (prod G w))

/-- The first contribution is the inserted tuple entry, followed by the
conjugate of all later contributions. -/
theorem segment_response_cons (G : FinGroup n) (q H : Fin n)
    (w v : List (Fin n)) :
    segmentDifference G (H :: w) (G.mul q H :: v) =
      G.mul q (conjBy G H (segmentDifference G w v)) := by
  unfold segmentDifference
  rw [show prod G (G.mul q H :: v) = G.mul (G.mul q H) (prod G v) from rfl,
    show prod G (H :: w) = G.mul H (prod G w) from rfl]
  have h := left_rearrange G H (G.mul q H) (prod G w) (prod G v)
  rw [G.mul_assoc q H (G.inv H), G.mul_inv, G.mul_one] at h
  exact h

/-- The later contributions are the left transports of the tail. -/
theorem segment_response_formula (G : FinGroup n) (q H : Fin n)
    (w v : List (Fin n)) (hlen : w.length = v.length) :
    segmentDifference G (H :: w) (G.mul q H :: v) =
      G.mul q (prod G (leftTransports G H w v)) := by
  rw [segment_response_cons]
  exact congrArg (G.mul q) (leftTransports_formula G H w v hlen)

end SWP.OrbitResponse
