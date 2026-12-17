import DFA.ClassicalModels
import Mathlib.Data.ZMod.Defs

/-!
# Fixed root groups and the two Ree subgroups

For a fixed node of the Dynkin diagram, the defining endomorphism on
the two root coordinates raises parameters to the q-th power.
For the two Ree families the relevant direct products occur in a
centralizer or a stabilizer. We take the second factor in each case.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {G H T K L : Type} [Group G] [Group H] [Group T] [Field K] [Field L]
  {q : ℕ}

def fixed (σ : G →* G) : Subgroup G where
  carrier := {x | σ x = x}
  one_mem' := map_one σ
  mul_mem' := by
    intro x y hx hy
    exact (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' := by
    intro x hx
    exact (map_inv σ x).trans (congrArg Inv.inv hx)

/-- A pinned root and its negative in a simply connected algebraic
group. Only the restriction of the defining endomorphism to these two
root groups is specified. See Broto–Møller–Oliver, Notation 2.2(B),
the proof of Proposition 2.5, and Definition 3.1. -/
def Root (T K : Type) [Group T] [Field K] (q : ℕ) : Prop :=
  ∃ L : Type, ∃ (_ : Field L) (_ : K →+* L),
  ∃ G : Type, ∃ (_ : Group G) (σ : G →* G) (ι : SL Plane L →* G), Injective ι ∧
    (∀ (i j : Plane) (h : i ≠ j) (x : L), σ (ι (shear h x)) = ι (shear h (x^q))) ∧
    Projective (fixed σ) T

lemma extend_shear {I : Type} [Fintype I] [DecidableEq I] {i j : I}
    (e : K →+* L) (h : i ≠ j) (x : K) :
    SpecialLinearGroup.map e (shear h x) = shear h (e x) := by
  apply SpecialLinearGroup.ext
  intro r s
  simp [SpecialLinearGroup.map,shear,transvection,RingHom.mapMatrix,
    stdBasisMatrix,Matrix.one_apply,apply_ite e]

theorem Root.block [Fintype K] (h : Root T K q) (card : Fintype.card K=q) :
    LinearBlock T q 1 := by
  obtain ⟨L,_,e,G,_,σ,ι,inj,act,img⟩ := h
  let f := ι.comp (SpecialLinearGroup.map e)
  apply img.subblock card f (inj.comp (extension_injective e))
  intro A
  change A ∈ (fixed σ).comap f
  apply generated _ _ A
  intro i j ne x
  change σ (ι (SpecialLinearGroup.map e (shear ne x))) = ι (SpecialLinearGroup.map e (shear ne x))
  rw [extend_shear,act,subfield_fixed card e]

def DirectProduct (T G H : Type) [Group T] [Group G] [Group H] :=
  ∃ S : Subgroup T, Nonempty ((G × H) ≃* S)

lemma DirectProduct.second (h : DirectProduct T G H) : ∃ i : H →* T, Injective i := by
  obtain ⟨S,⟨e⟩⟩ := h
  let i := MonoidHom.inr G H
  have inj : Injective i := fun _ _ eq => congrArg Prod.snd eq
  exact ⟨S.subtype.comp (e.toMonoidHom.comp i),S.subtype_injective.comp (e.injective.comp inj)⟩

/-- The direct product in an involution centralizer, Wilson §9.3. -/
def SmallRee (T K : Type) [Group T] [Field K] :=
  DirectProduct T (Multiplicative (ZMod 2)) (SL Plane K ⧸ Subgroup.center (SL Plane K))

/-- The direct product in a stabilizer of opposite lines, Wilson §9.4. -/
def LargeRee (T K : Type) [Group T] [Field K] :=
  DirectProduct T Kˣ (SL Plane K)

theorem SmallRee.block [Fintype K] (h : SmallRee T K) (card : Fintype.card K=q) :
    LinearBlock T q 1 := by
  obtain ⟨i,inj⟩ := DirectProduct.second h
  let Z := Subgroup.center (SL Plane K)
  refine ⟨K,_,_,card,i.comp (QuotientGroup.mk' Z),?_⟩
  intro x hx
  have hz : x ∈ (QuotientGroup.mk' Z).ker := inj (hx.trans (map_one i).symm)
  rwa [QuotientGroup.ker_mk'] at hz

theorem LargeRee.block [Fintype K] (h : LargeRee T K) (card : Fintype.card K=q) :
    LinearBlock T q 1 := by
  obtain ⟨i,inj⟩ := DirectProduct.second h
  exact ⟨K,_,_,card,i,(i.ker_eq_bot_iff.mpr inj).le.trans bot_le⟩

end
end DFA.Verification.Models
