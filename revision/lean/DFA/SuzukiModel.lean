import DFA.SuzukiMatrices
import DFA.ConjugateRows

/-!
# The affine subgroup in the Suzuki model

Only the torus and one root matrix are used. Squaring gives a
nontrivial translation, and conjugation gives all translations.
-/

namespace DFA.Verification.Suzuki
noncomputable section
open Function SemidirectProduct

variable {K T : Type} [Field K] [Group T] {q : ℕ}

/-- The two pieces of the natural representation in Wilson §§4.2, 6.1. -/
def Model (T K : Type) [Group T] [Field K] : Prop :=
  (1:K)+1=0 ∧ ∃ τ : K ≃+* K, (∀ x, τ (τ x)=x^2) ∧
    ∃ ρ : T →* Mat K, Injective ρ ∧
      (∃ g : T, ρ g=root K) ∧ ∀ v : Kˣ, ∃ g : T, ρ g=torus τ v

abbrev Aff (K : Type) [Field K] := Multiplicative K ⋊[scalarAction K] Kˣ

def affine (τ : K ≃+* K) (frob : ∀ x, τ (τ x)=x^2) : Aff K →* Mat K where
  toFun x := translation τ x.left.toAdd * torus τ x.right
  map_one' := by
    change translation τ 0 * torus τ 1 = 1
    rw [translation_zero,torus_one,mul_one]
  map_mul' x y := by
    change translation τ (x.left.toAdd + (x.right:K)*y.left.toAdd) * torus τ (x.right*y.right) =
      translation τ x.left.toAdd * torus τ x.right * (translation τ y.left.toAdd * torus τ y.right)
    rw [translation_add, torus_mul, ← mul_assoc _ (translation τ _) (torus τ y.right),
      mul_assoc _ (torus τ x.right), commute τ frob]
    simp only [mul_assoc]

theorem Model.block [Fintype K] (h : Model T K) (card : Fintype.card K=q) :
    AffineBlock T q := by
  obtain ⟨two,τ,frob,ρ,inj,⟨r,hr⟩,diagonal⟩ := h
  have trans (x : K) : ∃ g : T, ρ g=translation τ x := by
    by_cases nz : x=0
    · exact ⟨1,by rw [nz,translation_zero,map_one]⟩
    let u := Units.mk0 x nz
    obtain ⟨d,hd⟩ := diagonal u
    refine ⟨d*(r*r)*d⁻¹,?_⟩
    rw [map_mul,map_mul,map_mul,hr,root_square τ two,hd,commute τ frob,
      ← hd,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,mul_one]
    rfl
  have lift (a : Aff K) : ∃ g : T, ρ g = affine τ frob a := by
    obtain ⟨x,hx⟩ := trans a.left.toAdd
    obtain ⟨d,hd⟩ := diagonal a.right
    exact ⟨x*d,by rw [map_mul,hx,hd]; rfl⟩
  choose f hf using lift
  let p : Aff K →* T := {
    toFun := f
    map_one' := inj (by rw [hf,map_one,map_one])
    map_mul' := fun x y => inj (by rw [hf,map_mul,map_mul,hf,hf]) }
  refine ⟨K,_,_,card,p,?_⟩
  intro a b he
  have same : affine τ frob a = affine τ frob b :=
    (hf a).symm.trans ((congrArg ρ he).trans (hf b))
  obtain ⟨left,right⟩ := faithful τ a.left.toAdd b.left.toAdd a.right b.right same
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective left) right

end
end DFA.Verification.Suzuki
