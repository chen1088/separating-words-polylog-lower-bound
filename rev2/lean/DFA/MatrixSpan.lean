import DFA.MatrixSize

/-!
# A density argument in coordinates

Assume that the representation is irreducible and that every
commuting endomorphism is scalar. To prescribe a column while
keeping earlier columns zero we use a subspace of the span of
the group. If the new column depended on the earlier ones, the
intertwining map would have to be scalar.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Submodule
variable {F I K : Type} [Field F] [Fintype I] [DecidableEq I] [Group K]
  {ρ : K →* Square I F}

structure Absolute (ρ : K →* Square I F) : Prop where
  simple : ∀ W : Submodule F (I → F), (∀ x : K, ∀ v∈W, run ρ x v∈W) → W=⊥ ∨ W=⊤
  schur : ∀ L : Module.End F (I → F), (∀ x v, L (run ρ x v)=run ρ x (L v)) →
    ∃ c : F, ∀ v, L v=c • v

namespace Absolute

def algebra (ρ : K →* Square I F) := Submodule.span F (Set.range ρ)

lemma translate {M : Square I F} (h : M∈algebra ρ) (x : K) : ρ x*M∈algebra ρ := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨g,rfl⟩ := h
    rw [← map_mul]
    exact subset_span (Set.mem_range_self _)
  | zero => rw [Matrix.mul_zero]; exact (algebra ρ).zero_mem
  | add _ _ _ _ l r => rw [Matrix.mul_add]; exact (algebra ρ).add_mem l r
  | smul a M _ ih => rw [Matrix.mul_smul]; exact (algebra ρ).smul_mem a ih

def imageAt (v : I → F) : Square I F →ₗ[F] (I → F) :=
  (LinearMap.applyₗ v).comp Matrix.toLin'.toLinearMap

lemma imageAt_apply (M : Square I F) (v : I → F) : imageAt v M=M *ᵥ v := rfl

def zeroOn (ρ : K →* Square I F) (S : Finset I) : Submodule F (Square I F) where
  carrier := {M | M∈algebra ρ ∧ ∀ j∈S, imageAt (Pi.single j 1) M=0}
  add_mem' := by
    rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
    exact ⟨(algebra ρ).add_mem ha hb,fun j hj => by rw [map_add,pa j hj,pb j hj,add_zero]⟩
  zero_mem' := ⟨(algebra ρ).zero_mem,fun _ _ => map_zero _⟩
  smul_mem' := by
    rintro a b ⟨hb,pb⟩
    exact ⟨(algebra ρ).smul_mem _ hb,fun j hj => by rw [map_smul,pb j hj,smul_zero]⟩

variable {S : Finset I}

def shift (x : K) (M : zeroOn ρ S) : zeroOn ρ S :=
  ⟨ρ x*M.val,translate M.property.1 x,fun j hj => by
    rw [imageAt_apply,← mulVec_mulVec,← imageAt_apply M.val,M.property.2 j hj,mulVec_zero]⟩

def atVec (ρ : K →* Square I F) (S : Finset I) (v : I → F) :
    zeroOn ρ S →ₗ[F] (I → F) := (imageAt v).comp (zeroOn ρ S).subtype

lemma atVec_val (v : I → F) (M : zeroOn ρ S) : atVec ρ S v M=M.val *ᵥ v := rfl

lemma shift_val (v : I → F) (M : zeroOn ρ S) (x : K) :
    atVec ρ S v (shift x M) = run ρ x (atVec ρ S v M) :=
  (mulVec_mulVec v (ρ x) M.val).symm

lemma dichotomy (abs : Absolute ρ) (S : Finset I) (v : I → F) :
    (∀ M, atVec ρ S v M=0) ∨ Surjective (atVec ρ S v) := by
  have h : ∀ x : K, ∀ u∈LinearMap.range (atVec ρ S v),
      run ρ x u∈LinearMap.range (atVec ρ S v) := by
    rintro x _ ⟨M,rfl⟩
    exact ⟨shift x M,shift_val v M x⟩
  rcases abs.simple _ h with bot|top
  · left
    intro M
    have mem := LinearMap.mem_range_self (atVec ρ S v) M
    rwa [bot,Submodule.mem_bot] at mem
  exact .inr (LinearMap.range_eq_top.mp top)

lemma dependent (abs : Absolute ρ) (u v : I → F)
    (onto : Surjective (atVec ρ S u))
    (kills : ∀ M, atVec ρ S u M=0 → atVec ρ S v M=0) :
    ∃ c : F, ∀ M, atVec ρ S v M=c • atVec ρ S u M := by
  let f := atVec ρ S u
  let g := atVec ρ S v
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr onto)
  let L := g.comp r
  have agree (M) : L (f M)=g M := by
    have h := kills (r (f M)-M) (by
      change f (_-M)=0
      rw [map_sub,← LinearMap.comp_apply,hr,LinearMap.id_apply,sub_self])
    rw [map_sub,sub_eq_zero] at h
    exact h
  have comm (x : K) (w : I → F) : L (run ρ x w)=run ρ x (L w) := by
    obtain ⟨M,rfl⟩ := onto w
    rw [← shift_val,agree M,agree (shift x M)]
    exact shift_val v M x
  obtain ⟨c,h⟩ := abs.schur L comm
  exact ⟨c,fun M => (agree M).symm.trans (h _)⟩

end Absolute
end
end DFA.Revision.MatrixGroup
