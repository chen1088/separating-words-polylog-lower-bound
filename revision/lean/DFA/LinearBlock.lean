import DFA.ConjugateRows
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The column subgroup of a special linear group modulo a central kernel
-/

/-! Columns in a special linear subgroup, allowing a central kernel. -/
namespace DFA.Verification
noncomputable section
open Classical Function Matrix

/-- A copy of SL(k+1,q) modulo some subgroup of its center. -/
def LinearBlock (G : Type) [Group G] (q k : ℕ) : Prop :=
  ∃ K : Type, ∃ (_ : Field K) (_ : Fintype K), Fintype.card K=q ∧
    ∃ p : SpecialLinearGroup (Fin k ⊕ Unit) K →* G, p.ker ≤ Subgroup.center _

namespace Columns
variable {I K G : Type} [Field K] [Fintype I] [DecidableEq I] [Group G]

def vector (x : I → K) : Matrix I Unit K := of (fun i _ => x i)

def unipotent (x : I → K) : SpecialLinearGroup (I ⊕ Unit) K :=
  ⟨fromBlocks 1 (vector x) 0 1,by rw [det_fromBlocks_zero₂₁,det_one,det_one,mul_one]⟩

def columnHom : Multiplicative (I → K) →* SpecialLinearGroup (I ⊕ Unit) K where
  toFun x := unipotent x.toAdd
  map_one' := by
    apply Subtype.ext
    exact fromBlocks_one
  map_mul' x y := by
    apply Subtype.ext
    change fromBlocks 1 (vector (x.toAdd+y.toAdd)) 0 1 =
      fromBlocks 1 (vector x.toAdd) 0 1 * fromBlocks 1 (vector y.toAdd) 0 1
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    rw [add_comm (vector y.toAdd)]
    rfl

lemma central {x : I → K} (h : unipotent x ∈ Subgroup.center _) : x=0 := by
  let r : Matrix Unit I K := of (fun _ _ => 1)
  let v : SpecialLinearGroup (I ⊕ Unit) K :=
    ⟨fromBlocks 1 0 r 1,by rw [det_fromBlocks_zero₁₂,det_one,det_one,mul_one]⟩
  have e : fromBlocks 1 0 r 1 * fromBlocks 1 (vector x) 0 1 =
      fromBlocks 1 (vector x) 0 1 * fromBlocks 1 0 r 1 :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp h v)
  rw [fromBlocks_multiply,fromBlocks_multiply] at e
  funext i
  have a := congrArg (fun M => M (Sum.inl i) (Sum.inl i)) e
  simpa [Matrix.mul_apply,r,vector] using a.symm

variable {p : SpecialLinearGroup (I ⊕ Unit) K →* G}

theorem injective (h : p.ker ≤ Subgroup.center _) : Injective (p.comp columnHom) := by
  apply (p.comp columnHom).ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective (central (x:=x.toAdd) (h hx)))

def image (h : p.ker ≤ Subgroup.center _) : (I → K) ≃ (p.comp columnHom).range :=
  Multiplicative.ofAdd.trans (MonoidHom.ofInjective (injective h)).toEquiv

lemma image_zero (h : p.ker ≤ Subgroup.center _) : image h 0=1 :=
  map_one (MonoidHom.ofInjective (injective h))

lemma conjugate {x y : I → K} (B : Matrix I I K) (D : Matrix Unit Unit K)
    (det : B.det*D.det=1) (w : B*vector x=vector y*D) :
    IsConj (p (unipotent x)) (p (unipotent y)) := by
  let C : SpecialLinearGroup (I ⊕ Unit) K :=
    ⟨fromBlocks B 0 0 D,by rwa [det_fromBlocks_zero₂₁]⟩
  have e : C * unipotent x=unipotent y * C := by
    apply Subtype.ext
    change fromBlocks B 0 0 D * fromBlocks 1 (vector x) 0 1 =
      fromBlocks 1 (vector y) 0 1 * fromBlocks B 0 0 D
    simp only [fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,w]
  exact isConj_iff.mpr ⟨p C,by rw [← map_mul,e,map_mul,mul_inv_cancel_right]⟩

end Columns
end
end DFA.Verification

/-! Applying the two conjugacy calculations to SL(k+1,q). -/
namespace DFA.Verification
noncomputable section
open Classical Function Matrix Columns
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]

lemma column_shears (p : SpecialLinearGroup (I ⊕ Unit) K →* G) :
    Shears (fun x => p (unipotent x)) := by
  intro i j ne x t
  apply conjugate (transvection i j t) 1
  · rw [det_transvection_of_ne i j ne,det_one,mul_one]
  rw [Matrix.mul_one,transvection,Matrix.add_mul,Matrix.one_mul]
  ext a b
  by_cases h : a=i
  · simp [h,vector]
  simp [h,vector]

lemma square_conjugate (p : SpecialLinearGroup (Fin 1 ⊕ Unit) K →* G)
    (a : K) (t : Kˣ) :
    IsConj (p (unipotent (fun _ => a))) (p (unipotent (fun _ => a*(t:K)^2))) := by
  apply conjugate (Matrix.diagonal (fun _ => (t:K))) (Matrix.diagonal (fun _ => (↑(t⁻¹):K)))
  · simp [det_diagonal]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  change (t:K)*a=a*(t:K)^2*(↑(t⁻¹):K)
  rw [pow_two,mul_assoc,mul_assoc,Units.mul_inv, mul_one,mul_comm]

theorem LinearBlock.rows [Fintype G] {q k : ℕ} (b : LinearBlock G q k) (pos : 1≤k) :
    HasRows G (q^k) := by
  obtain ⟨K,_,_,rfl,p,h⟩ := b
  rcases pos.eq_or_lt with rfl|big
  · rw [pow_one]
    let e := (Equiv.funUnique (Fin 1) K).symm.trans (Columns.image h)
    exact square_rows e (image_zero h) (square_conjugate p)
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr big
  have r := column_rows _ (Columns.image h) (image_zero h) (column_shears p)
  rwa [Fintype.card_fin] at r

end
end DFA.Verification
