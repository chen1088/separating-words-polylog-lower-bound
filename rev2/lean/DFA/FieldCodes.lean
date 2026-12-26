import Mathlib.FieldTheory.Finite.GaloisField
import DFA.FieldTransport

/-!
# Four field entries suffice to record the residual form

For each admissible size pick one finite field and an enumeration.
A change of field carrying one code to another then carries the
quadratic form itself, even when its polar form is singular.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I J F L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field F] [Field L]

structure FieldOf (q : ℕ) where
  K : Type
  [field : Field K]
  [finite : Fintype K]
  card : Fintype.card K=q

attribute [instance] FieldOf.field FieldOf.finite

variable [Fintype F] [Fintype L] {q r : ℕ}

def common (c : Fintype.card F=q) : FieldOf q :=
  Classical.choice (show Nonempty (FieldOf q) from ⟨⟨F,c⟩⟩)

def chart (c : Fintype.card F=q) : F ≃+* (common c).K :=
  FiniteField.ringEquivOfCardEq (c.trans (common c).card.symm)

def across (c : Fintype.card F=q) (d : Fintype.card L=q) : F ≃+* L :=
  (chart c).trans (chart d).symm

def code (c : Fintype.card F=q) (x : F) : Fin q :=
  Fintype.equivFinOfCardEq (common c).card (chart c x)

lemma transport {c : Fintype.card F=q} {d : Fintype.card L=q} {x : F} {y : L}
    (eq : code c x=code d y) : across c d x=y := by
  apply (chart d).injective
  change chart d ((chart d).symm (chart c x))=_
  rw [RingEquiv.apply_symm_apply]
  exact (Fintype.equivFinOfCardEq (common d).card).injective eq

def encode (c : Fintype.card F=q) (p : r≤2) (D : Square (Fin r) F) :
    Fin 2 → Fin 2 → Fin q :=
  extend (Fin.castLE p) (fun i => extend (Fin.castLE p)
    (fun j => code c (D i j)) (fun _ => code c 0)) (fun _ _ => code c 0)

lemma encoded (c : Fintype.card F=q) (p : r≤2) (D : Square (Fin r) F) (i j : Fin r) :
    encode c p D (Fin.castLE p i) (Fin.castLE p j)=code c (D i j) := by
  rw [encode,(Fin.castLE_injective p).extend_apply,(Fin.castLE_injective p).extend_apply]

lemma entries {c : Fintype.card F=q} {d : Fintype.card L=q} {p : r≤2}
    {D : Square (Fin r) F} {E : Square (Fin r) L}
    (eq : encode c p D=encode d p E) : D.map (across c d).toRingHom=E := by
  ext i j
  apply transport (c:=c) (d:=d)
  rw [← encoded c p D,← encoded d p E,eq]

variable (e : F ≃+* L)
omit [Fintype F] [Fintype L] [Fintype I] [Fintype J]

lemma alt_eq : (alternating I F).map e.toRingHom=alternating I L := by
  ext i j
  cases i <;> cases j <;> simp [alternating,Matrix.one_apply,apply_ite]

lemma herm_eq : (hermitian I J F).map e.toRingHom=hermitian I J L := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [hermitian,Matrix.one_apply,apply_ite]

omit [DecidableEq J] in
lemma split_eq {D : Square J F} {E : Square J L} (a : D.map e.toRingHom=E) :
    (splitMatrix I D).map e.toRingHom=splitMatrix I E := by
  subst E
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [splitMatrix,Matrix.one_apply,apply_ite]

end
end DFA.Revision.ClassicalData
