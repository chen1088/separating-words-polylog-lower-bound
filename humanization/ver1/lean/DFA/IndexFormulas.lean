import DFA.Families
import DFA.IndexRows

/-!
# The separate check of the sharp primitive action alternative

This supplement uses the degree formulas in Appendices A and B of
the group note. None is used in DFA.Paper. We need only lower bounds
on each proper subgroup index. A type with several descriptions can
use whichever row applies.
-/

namespace DFA.Verification
noncomputable section
open Classical Reference Catalogue
namespace Indices

/-- In the order of finiteCases. For the Monster we use the complex
character degree 196883 plus one in place of the full permutation degree. -/
def finiteMinima : List ℕ :=
  [5,6,7,8,7, 11,12,22,23,24, 266,100,6156,173067389,
   98280,2300,276, 100,275,1782,2058,1140000,
   143127000,122760,4060,8835156, 3510,31671,306936,
   13571955000,196884,1600]

def points (q n : ℕ) := (q^n-1)/(q-1)

def unitary (q d : ℕ) :=
  if d=3 then (if q=5 then 50 else q^3+1)
  else if d=4 then (q^3+1)*(q+1)
  else if q=2 ∧ d%2=0 then 2^(d-1)*(2^d-1)/3
  else linearFactor q true d * linearFactor q true (d-1)/(q^2-1)

def symplectic (q t : ℕ) (odd : Bool) :=
  if q=2 then 2^(t-1)*(2^t-1)
  else if q=3 ∧ t=2 then 27
  else if q=3 ∧ odd=true then 3^t*(3^t-1)/2
  else points q (2*t)

def orthogonal (q t : ℕ) (minus : Bool) :=
  if minus then (q^t+1)*(q^(t-1)-1)/(q-1)
  else if q≤3 then q^(t-1)*points q t
  else (q^t-1)*(q^(t-1)+1)/(q-1)

def lie (q : ℕ) : Exceptional → ℕ
  | .G2 => if q=3 then 351 else if q=4 then 416 else points q 6
  | .triality => (q^8+q^4+1)*(q+1)
  | .largeRee => (q^6+1)*(q^3+1)*(q+1)
  | .F4 => points q 12 * (q^4+1)
  | .E6 => points q 9 * (q^8+q^4+1)
  | .twistedE6 => points q 12 * (q^6-q^3+1) * (q^4+1)
  | .E7 => points q 14 * (q^9+1) * (q^5+1)
  | .E8 => points q 30 * (q^12+1) * (q^10+1) * (q^6+1)

end Indices

/-- The lower bounds before the arithmetic of the comparison with the
automorphism order. We use the finite row for PSL₂(9) and PSL₄(2). -/
def Family.indices (o b i : ℕ) : Family → Prop
  | .finite => ∃ m, ((o,b),m) ∈ finiteCases.zip Indices.finiteMinima ∧ m ≤ i
  | .line q _ => q ≠ 9 ∧ (if q=11 then 11 else q+1) ≤ i
  | .linear q _ d tw => if tw then Indices.unitary q d ≤ i
      else (q=2 → 5≤d) ∧ Indices.points q d ≤ i
  | .symplectic q _ t odd => (q=2 → 3≤t) ∧ Indices.symplectic q t odd ≤ i
  | .orthogonal q _ t minus => Indices.orthogonal q t minus ≤ i
  | .exceptionalType q _ e => Indices.lie q e ≤ i
  | .smallRee q _ => 27≤q ∧ q^3+1 ≤ i
  | .suzuki q _ => 8≤q ∧ q^2+1 ≤ i

/-- The numerical catalogue with subgroup degrees. This alternative
input uses no matrix presentations and no assertion about primitive
permutation groups. -/
def IndexCoverage : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∃ F : Family, F.orders (Fintype.card T) (inner T).index ∧
      ∀ B : Subgroup T, B ≠ ⊤ → F.indices (Fintype.card T) (inner T).index B.index

end
end DFA.Verification
