import DFA.MatrixRow
import DFA.ReaderPrice

/-!
# From natural matrix data to the row estimates

This step combines the positive law with the reader. The natural
model gives one nonidentity element with a small conjugacy class.
The walk bound pays for every class, and the reader uses short
matrix products for the part that contributes to circuit depth.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Sampling Series Circuit Bounds
variable {F I J K G Q C T : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Group K] [Group G] [Group Q] [Group C] [Group T]
    [Fintype K] [Fintype G] [Fintype Q] [Fintype C] [Fintype T]
    [IsSimpleGroup C] [IsSimpleGroup T]
    {a : C →* K} {ρ : K →* Square I F} {τ : G →* Square I F}
    {q : G →* Q} {p : K →* T}
    {l u s k c w : ℕ}

def classRate (m : ℕ) := 4*m+136

def rowRate (s u m : ℕ) := Orbit.budget (classRate m) (fee s m (2*amplitude (classRate m) u m))

lemma diameter_cost (q d m : ℕ) :
    ClassWalk.bound (q^(2*m*d)) ((weight q d+1)^2) ≤ classCost (classRate m) (weight q d) := by
  have a := lists q d (2*m)
  have b : Upper (weight q d) 1 (weight q d) := Upper.initial Nat.lt_two_pow_self.le
  exact (((((a.pow 2).times 128).mul (b.plus.pow 2).plus).right 2).mono
    (show _ ≤ classRate m by unfold classRate; omega)).out

theorem rows (length : Descent.CoarseLength) (out : Assembly.OuterBound)
    (model : Projective ρ p) (abs : Absolute ρ) (full : Cover ρ τ q)
    (index : Fintype.card Q ≤ Fintype.card F^36)
    (R : Reduction τ l (u*pace I F)) (steps : l≤Fintype.card I)
    (large : 2*Fintype.card J<Fintype.card I)
    (A : Factors a ρ J) (inj : Injective (p.comp a)) (na : Nonabelian C)
    (nt : Nonabelian T) (small : Fintype.card C≤s)
    (limit : rowAmount (rowRate s u (Fintype.card J)) 2
      (weight (Fintype.card F) (Fintype.card I)) ≤ w) :
    Nonempty (Deep.RowData T w) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have size : Fintype.card T≤2^((z+1)^2) :=
    (Fintype.card_le_of_surjective _ model.onto).trans
      ((group_size model.faith).trans (matrices _ _))
  obtain ⟨x,nx⟩ := exists_ne (1:C)
  have low : Update J (ρ (a x)) := ⟨A.U x,A.V x,A.eq x⟩
  have nz : p (a x)≠1 := fun e => nx (inj (e.trans (map_one (p.comp a)).symm))
  let c := classRate (Fintype.card J)
  have le : Fintype.card (conjugates (p (a x)))≤Fintype.card (conjugates (a x)) :=
    Series.class_le (MonoidHom.id K) p model.onto (by simp) (a x)
  have all := ClassWalk.all_classes nt nz size (le.trans (low.class_size model.faith))
  have classes : ClassDiameter T (classCost c z) := fun y hy =>
    (all y hy).weaken (diameter_cost _ _ _)
  have depth : 4*bits I≤classBits c z := by
    have l : bits I≤gain z := gain_mono ((Nat.le_succ _).trans (degree_low _ _))
    unfold classBits
    exact Nat.mul_le_mul (by omega) l
  have r : Control.ReadCost T (price I F l u (Fintype.card J) c) :=
    read full model abs nt R (index.trans (quotient_cost _)) classes
      (by unfold classCost; positivity) depth large low nz
  exact supply length out classes model.faith A model.onto inj na
    small r (signed_bound steps) limit

end
end DFA.Revision.MatrixGroup
