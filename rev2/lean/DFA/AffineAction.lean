import DFA.AffineSize
import DFA.AffineAtom
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The alternating quotient bound for primitive groups of affine type
-/
namespace DFA.DiameterProof.Cubic.Affine
noncomputable section
open Classical Function Equiv Subgroup Socle Verification

variable {G V : Type} [CommGroup G] [AddCommGroup V] [Fintype V]
  {q : ℕ} [Fact q.Prime]

def linear [Module (ZMod q) (Additive G)] :
    MulAut G →* (Additive G ≃ₗ[ZMod q] Additive G) where
  toFun a := {
    MulEquiv.toAdditive a with
    map_smul' := ZMod.map_smul (MulEquiv.toAdditive a) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

lemma card_linear [Module (ZMod q) V] :
    Nat.card (V ≃ₗ[ZMod q] V) = general q (Module.finrank (ZMod q) V) := by
  let b := Module.finBasis (ZMod q) V
  let e := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod q) V).symm.trans
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
  rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]
  rfl

lemma aut_size [Fintype G] (ex : ∀ y : G, y^q=1) :
    ∃ f, q^f = Nat.card G ∧ Nat.card (MulAut G) ∣ general q f := by
  letI : Module (ZMod q) (Additive G) :=
    AddCommGroup.zmodModule (n:=q) (fun y => show y.toMul^q=1 from ex y.toMul)
  refine ⟨Module.finrank (ZMod q) (Additive G),?_,?_⟩
  · have h := Module.card_eq_pow_finrank (K:=ZMod q) (V:=Additive G)
    rw [ZMod.card] at h
    rw [Nat.card_eq_fintype_card]
    exact h.symm.trans (Fintype.card_congr Additive.ofMul.symm)
  rw [← card_linear]
  apply card_dvd_of_injective (linear (q:=q))
  intro a b e
  exact MulEquiv.ext fun x =>
    congrArg (fun u : Additive G ≃ₗ[ZMod q] Additive G => (u (Additive.ofMul x)).toMul) e

variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {F : Type} [Fintype F] [DecidableEq F]

theorem affine_bound (prim : MulAction.IsPreprimitive U (Fin n)) (red : ¬Reduced U)
    {p : U →* alternatingGroup F} (s : Surjective p) (tr : transitive p.ker)
    (x : Fin n) (lo : 2 ≤ Fintype.card F) : Fintype.card F ≤ 16*bits n := by
  obtain ⟨M,h,t,ab⟩ := affine_atom prim red
  obtain ⟨q,hq,ex⟩ := prime_exponent h ab
  letI : Fact q.Prime := ⟨hq⟩
  letI : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun a b => Subtype.ext (mem_centralizer_iff.mp (ab b.property) _ a.property) }
  obtain ⟨f,eq,dv⟩ := aut_size ex
  have sz := centralizer_bound t x ab
  apply section_size hq (eq.trans_le sz)
  haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card F from lo)
  rw [← Fintype.card_perm,← two_mul_card_alternatingGroup,← Nat.card_eq_fintype_card]
  exact Nat.mul_dvd_mul_left 2 ((card_dvd_of_surjective _ (onto_at s tr x)).trans
    ((card_dvd_of_injective _ (faithful_at h.normal t x)).trans dv))

end
end DFA.DiameterProof.Cubic.Affine
