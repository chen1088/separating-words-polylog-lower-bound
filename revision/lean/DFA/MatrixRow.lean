import DFA.MatrixSize
import DFA.LinearParts
import DFA.CommutatorWidth

/-!
# The row bound in terms of a projective reader

All auxiliary constants here depend on the order of a fixed
perfect source, the support of its matrices, the reader constants
and the cost of spelling elements by a conjugacy class.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Sampling Bounds Series
variable {F I J K C T : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Group K] [Group C] [Group T]
    [Fintype K] [Fintype C] [Fintype T] [IsSimpleGroup C]
    {a : C →* K} {ρ : K →* Square I F} {p : K →* T}
    {q d s m k c b j e w : ℕ}

def fee (s m b : ℕ) := s+1+Factors.countRate s m+2*(m+m)+((m+m)*(m+m)+1)+b

lemma fee_le : b≤fee s m b := Nat.le_add_left _ _

lemma records_le (small : Fintype.card C≤s) :
    Upper (weight q d) (fee s m b) (recordBits q d (Fintype.card C) m) := by
  apply (records q d (Fintype.card C) m).mono
  have h : Factors.countRate (Fintype.card C) m ≤ Factors.countRate s m := by
    unfold Factors.countRate
    gcongr
  unfold fee
  omega

lemma exp_bound :
    Upper (weight (Fintype.card F) d) (fee s (Fintype.card J) b)
      (exponent F (J ⊕ J)) := by
  have e := exponent_le F (J ⊕ J)
  rw [Fintype.card_sum] at e
  apply Upper.mk
  apply e.trans
  exact ((fields _ d _).mono (show _ ≤ fee s (Fintype.card J) b by unfold fee; omega)).out

lemma read_raise (h : e≤2^rowAmount b j (weight q d)) :
    e≤2^rowAmount (fee s m b) j (weight q d) :=
  h.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ fee_le)))

theorem supply (length : Descent.CoarseLength) (out : Assembly.OuterBound)
    (classes : ClassDiameter T (2^(c*(weight (Fintype.card F) (Fintype.card I)+1))))
    (faith : Injective ρ) (A : Factors a ρ J) (onto : Surjective p) (inj : Injective (p.comp a))
    (na : Nonabelian C) (small : Fintype.card C≤s)
    (read : Control.ReadCost T e)
    (re : e≤2^rowAmount b 2 (weight (Fintype.card F) (Fintype.card I)))
    (limit : rowAmount (Orbit.budget c (fee s (Fintype.card J) b)) 2
      (weight (Fintype.card F) (Fintype.card I)) ≤ w) :
    Nonempty (Deep.RowData T w) := by
  have cap := record_size A faith
  have wide := CommWidth.commutator_diameter (Orbit.perfect a (Series.perfect na)) cap
  have size := (group_size faith).trans (matrices _ _)
  let z := weight (Fintype.card F) (Fintype.card I)
  have dim : Fintype.card I≤(z+1)^2 := by
    have l : Fintype.card I+1≤z := Nat.le_mul_of_pos_right _ (gain_pos _)
    nlinarith
  have sol := Solvable.parts length faith dim
  refine Orbit.row classes length out sol (changes faith A) cap wide size
    (records_le small) ?_ exp_bound onto inj na ?_ (fun l hl dv =>
      (prime faith onto l hl dv).trans (vectors _ _)) read (read_raise re) limit
  · exact (lists _ _ _).mono (by unfold fee; omega)
  exact (Upper.const (Fintype.card C)).mono (by unfold fee; omega)

end
end DFA.Revision.MatrixGroup
