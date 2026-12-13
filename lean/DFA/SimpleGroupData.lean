import DFA.PrimitiveCheck
import DFA.OuterReference

/-!
# Data on the orders, outer orders, and indices of simple groups
-/

/-! Coarse numerical data from finite simple group tables. Write o for
the order, b for the outer order, and i for any proper subgroup index.
The numerical comparison derives these data in IndexDerivation.lean
and IndexRows.lean from the cited order and subgroup index tables.
The accompanying note identifies the families and the exceptions. -/
namespace DFA.Verification
noncomputable section
open Classical Reference

/-- With q = p^f we need only the inequality on the field size. -/
def fieldSize (q f : ℕ) : Prop := 0<f ∧ 2^f ≤ q

/-- Lower bounds from the order formulas for the linear and unitary groups.
In ranks two and three we keep the prime-to-characteristic factors. -/
def linearLower (q d o : ℕ) : Prop :=
  q^(d*(d-1)/2) < o ∧
  (d=3 → 3≤q ∧ q^3*(q^2-1)*(q^3-1) ≤ 3*o) ∧
  (d=4 → q^6*(q^2-1)*(q^3-1)*(q^4-1) ≤ 4*o)

/-- Family data used solely for the size of the outer automorphism group.
The proof from matrix models handles the classical and Suzuki
families directly. It uses these rows for the remaining cases. -/
inductive OrderData (o b : ℕ) : Prop
  | small (bounds : (16<o ∧ b≤4) ∨ (256<o ∧ b≤8))
  | projectiveLine (q f : ℕ) (field : fieldSize q f) (start : 8≤q)
      (size : q*(q^2-1)≤2*o) (out : b≤2*f)
  | linearUnitary (q f d : ℕ) (field : fieldSize q f) (start : 3≤d)
      (size : linearLower q d o) (out : b≤2*d*f)
  | symplectic (q f t : ℕ) (field : fieldSize q f) (rank : 2≤t)
      (size : q^(t^2)<o) (out : b≤2*f)
  | orthogonal (q f t : ℕ) (field : fieldSize q f) (rank : 4≤t)
      (size : q^(t*(t-1))<o)
      (out : b≤8*f ∨
        (t=4 ∧ b≤24*f ∧ q^12*(q^2-1)*(q^4-1)^2*(q^6-1) ≤ 4*o))
  | exceptionalType (q f : ℕ) (field : fieldSize q f)
      (out : (b≤f ∧ q<o) ∨ (b≤6*f ∧ q^6<o))

/-- Data needed for the exceptional types. The ordered pair is a lower
exponent for the index and an upper exponent for the order. -/
def exceptional (q k w : ℕ) : Prop :=
  (k=2 ∧ w=6 ∧ 8≤q) ∨ (k=3 ∧ w=8) ∨ (k=4 ∧ w=15) ∨
  (k=6 ∧ w=29) ∨ (k=6 ∧ w=27) ∨ (k=8 ∧ w=53) ∨
  (k=10 ∧ w=79) ∨ (k=12 ∧ w=134) ∨ (k=16 ∧ w=249)

/-- Rows can overlap. A simple isomorphism type need only be covered once. -/
inductive Row (o b i : ℕ) : Prop
  | small (upper : o ≤ 2^256)
      (bounds : (16<o ∧ b≤4) ∨ (256<o ∧ b≤8))
  | binaryLinear (d : ℕ) (rank : 5≤d)
      (size : 16<o ∧ o ≤ 2^(d^2)) (out : b≤2) (idx : 2^d ≤ i+1)
  | projectiveLine (q f : ℕ) (field : fieldSize q f) (start : 8≤q)
      (size : q*(q^2-1)≤2*o ∧ o≤q^3) (out : b≤2*f) (idx : q ≤ i)
  | linear (q f d : ℕ) (field : fieldSize q f)
      (start : (3≤d ∧ 4≤q) ∨ (5≤d ∧ 3≤q))
      (size : linearLower q d o ∧ o ≤ q^(d^2-1))
      (out : b≤2*d*f) (idx : q^(d-1) ≤ i)
  | unitary (q f d : ℕ) (field : fieldSize q f) (start : 3≤d)
      (size : linearLower q d o ∧ o ≤ q^(d^2))
      (out : b≤2*d*f) (idx : q^d ≤ i)
  | symplectic (q f t : ℕ) (field : fieldSize q f) (rank : 2≤t) (start : 3≤q)
      (size : q^(t^2)<o ∧ o ≤ q^(2*t^2+t))
      (out : b≤2*f) (idx : q^(2*t-1) ≤ i)
  | binarySymplectic (t : ℕ) (rank : 4≤t)
      (size : 16<o ∧ o ≤ 2^(2*t^2+t)) (out : b≤2) (idx : 2^(2*t-2) ≤ i)
  | orthogonal (q f t : ℕ) (field : fieldSize q f) (rank : 4≤t)
      (size : q^(t*(t-1))<o ∧ o ≤ q^(2*t^2-t+1))
      (out : b≤8*f ∨
        (t=4 ∧ b≤24*f ∧ q^12*(q^2-1)*(q^4-1)^2*(q^6-1) ≤ 4*o))
      (idx : q^(2*t-2) ≤ i)
  | exceptionalType (q f k w : ℕ) (field : fieldSize q f)
      (data : exceptional q k w) (size : o≤q^w)
      (out : (b≤f ∧ q<o) ∨ (b≤6*f ∧ q^6<o))
      (idx : q^k ≤ i)

/-- Intermediate estimates of the numerical comparison. Apply
IndexCoverage.actions followed by ActionData.tables to obtain them. -/
def SimpleGroupData : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∀ B : Subgroup T, B ≠ ⊤ → Row (Fintype.card T) (inner T).index B.index

end
end DFA.Verification
