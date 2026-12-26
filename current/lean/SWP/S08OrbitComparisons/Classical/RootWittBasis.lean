import SWP.S08OrbitComparisons.Classical.RootWittShape

/-! # The reader basis in Witt coordinates -/
namespace SWP.ClassicalGeometry

open SWP.PositiveWalk
open SWP.Pairing (Mat)
variable {R : Type} [Field R] {b d e h n t q p r u : Nat}
open SWP.Pairing (unit)
open SWP.BlockReader (Rep)
variable {G : FinGroup n}
open SWP.LinearSeries (front back front_pair back_pair lift inject unit_front unit_back
  linear_front linear_back linear_lift linear_inject)
variable {P : Polar R r}
variable {U : Polar R (128+(h+h+b))} {Z : Fin n → Mat R (128+(h+h+b))}

structure Residual (P : Polar R (128+(h+h+b))) : Prop where
  left : ∀ i v, P.B (unit (restPos h b i)) v = v (dualPos h b i)
  right : ∀ i v, P.B (unit (dualPos h b i)) v = P.eps * v (restPos h b i)
  qleft : P.quad = true → ∀ i, P.Q (unit (restPos h b i)) = 0
  qright : P.quad = true → ∀ i, P.Q (unit (dualPos h b i)) = 0

/-- Witt coordinates as supplied by A.11. The final b axes form the
orthogonal complement of all hyperbolic planes. -/
structure WittBasis (P : Polar R (128+(h+h+b))) : Prop where
  first : Frame P
  rest : Residual (h:=h) (b:=b) P
  tail : b ≤ 2

theorem WittBasis.rows (d : WittBasis U) : HyperbolicRows U (numbers h b) := by
  constructor
  · rintro (i|i) x
    · exact d.first.left i x
    exact d.rest.left i x
  rintro (i|i) x
  · exact d.first.right i x
  exact d.rest.right i x

theorem WittBasis.blocks (d : WittBasis U) (rep : Rep G Z) (full : U.Full Z)
    (normal : U.Normalized) (witt : U.ColumnExtension) :
    ∃ (t : Nat) (B : Fin t → BlockReader.Block R (128+(h+h+b))),
      Decomposition G Z B (List.finRange t) := by
  obtain ⟨t,C,p⟩ := d.rows.partition d.tail (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  exact ⟨t,_,p.decomposition rep full normal witt⟩

def Residual.chart (d : Residual U) : Chart U h where
  L x := lift 128 (inject b (inject h x))
  D x := lift 128 (inject b (lift h x))
  x z := front (front (back z))
  y z := back (front (back z))
  linL := (linear_lift _).comp ((linear_inject _).comp (linear_inject _))
  linD := (linear_lift _).comp ((linear_inject _).comp (linear_lift _))
  linX := linear_front.comp (linear_front.comp linear_back)
  linY := linear_back.comp (linear_front.comp linear_back)
  xL := by intro u; simp only [lift,inject,back_pair,front_pair]
  xD := by intro u; simp only [lift,inject,back_pair,front_pair]; rfl
  yL := by intro u; simp only [lift,inject,back_pair,front_pair]; rfl
  yD := by intro u; simp only [lift,inject,back_pair,front_pair]
  left := by
    intro i v
    have e := d.left i v
    rw [restPos,unit_back,unit_front,unit_front] at e
    exact e
  right := by
    intro i v
    have e := d.right i v
    rw [dualPos,unit_back,unit_front,unit_back] at e
    exact e
  valL := by
    intro q i
    have e := d.qleft q i
    rw [restPos,unit_back,unit_front,unit_front] at e
    exact e
  valD := by
    intro q i
    have e := d.qright q i
    rw [dualPos,unit_back,unit_front,unit_back] at e
    exact e

end SWP.ClassicalGeometry
