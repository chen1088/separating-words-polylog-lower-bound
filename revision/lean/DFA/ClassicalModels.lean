import DFA.Hermitian
import DFA.LinearBlock

/-!
# From the standard classical models to linear blocks

A projective image is given by a surjection with central kernel.
The presentations specify forms and groups. The small special linear
subgroups used to test a permutation action are constructed below.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {G H T K : Type} [Group G] [Group H] [Group T] [Field K]
  {q k d t : ℕ}

def Projective (G T : Type) [Group G] [Group T] : Prop :=
  ∃ p : G →* T, Surjective p ∧ p.ker ≤ Subgroup.center G

variable {I J : Type} [Fintype I] [DecidableEq I]

/-- The projection onto T has scalar kernel in the ambient matrices. -/
def ScalarImage (ρ : G →* SL I K) (T : Type) [Group T] : Prop :=
  ∃ p : G →* T, Surjective p ∧ ∀ a ∈ p.ker, ρ a ∈ Subgroup.center _

lemma ScalarImage.projective {ρ : G →* SL I K} (h : ScalarImage ρ T)
    (inj : Injective ρ) : Projective G T := by
  obtain ⟨p,sur,z⟩ := h
  refine ⟨p,sur,?_⟩
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro b
  apply inj
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (z a ha) (ρ b)

/-- Relabel the coordinates of a determinant-one matrix. -/
def relabel [Fintype J] [DecidableEq J] (e : I ≃ J) : SL I K →* SL J K where
  toFun x := ⟨reindex e e x.val, by rw [det_reindex_self,x.prop]⟩
  map_one' := by
    apply Subtype.ext
    ext a b
    change (1 : Matrix I I K) (e.symm a) (e.symm b) = (1 : Matrix J J K) a b
    simp [Matrix.one_apply]
  map_mul' x y := Subtype.ext (submatrix_mul_equiv x.val y.val e.symm e.symm e.symm).symm

lemma relabel_injective [Fintype J] [DecidableEq J] (e : I ≃ J) :
    Injective (relabel (K:=K) e) := fun _ _ h =>
  Subtype.ext ((reindex e e).injective (congrArg Subtype.val h))

/-- Restricting a central quotient to an embedded subgroup can kill
only central elements of that subgroup. -/
lemma restrict_kernel (p : G →* T) (z : p.ker ≤ Subgroup.center G)
    (i : H →* G) (inj : Injective i) : (p.comp i).ker ≤ Subgroup.center H := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply inj
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (z (show i x ∈ p.ker from hx)) (i y)

abbrev Coord (k : ℕ) := Fin k ⊕ Unit

lemma Projective.block [Fintype K] (img : Projective G T)
    (card : Fintype.card K = q) (i : SL (Coord k) K →* G) (inj : Injective i) :
    LinearBlock T q k := by
  obtain ⟨p,_,z⟩ := img
  exact ⟨K,_,_,card,p.comp i,restrict_kernel p z i inj⟩

lemma Projective.subblock [Fintype K] {U : Subgroup G} (img : Projective U T)
    (card : Fintype.card K = q) (i : SL (Coord k) K →* G) (inj : Injective i)
    (mem : ∀ A, i A ∈ U) : LinearBlock T q k :=
  img.block card (i.codRestrict U mem) (fun _ _ h => inj (congrArg Subtype.val h))

lemma Projective.derived_block [Fintype K] {U : Subgroup G}
    (img : Projective (commutator U) T) (card : Fintype.card K = q)
    (big : 2 ≤ k) (i : SL (Coord k) K →* G) (inj : Injective i)
    (mem : ∀ A, i A ∈ U) : LinearBlock T q k := by
  let j := i.codRestrict U mem
  apply img.subblock card j (fun _ _ h => inj (congrArg Subtype.val h))
  intro A
  have n : 3 ≤ Fintype.card (Coord k) := by simp [Coord]; omega
  have e : j A ∈ (commutator (SL (Coord k) K)).map j :=
    ⟨A, perfect n A, rfl⟩
  rw [map_commutator_eq] at e
  exact Subgroup.commutator_mono le_top le_top e

/-- PSL in dimension two. -/
def Line (T K : Type) [Group T] [Field K] := Projective (SL Plane K) T

abbrev width (d : ℕ) := max 1 (d/2-1)

/-- A standard basis with its first width(d)+1 coordinates distinguished. -/
def Linear (T K : Type) [Group T] [Field K] (d : ℕ) :=
  Projective (SL (Coord (width d) ⊕ Fin (d-(width d+1))) K) T

/-- A unitary space in a hyperbolic basis. In dimension three the first
two basis vectors have Gram matrix c times the standard alternating matrix. -/
def Unitary (T K : Type) [Group T] [Field K] (q d : ℕ) : Prop :=
  ∃ L : Type, ∃ (_ : Field L) (_ : Fintype L), Fintype.card L=q^2 ∧
  ∃ (_ : K →+* L) (σ : L →+* L), (∀ x, σ x = x^q) ∧
    if d=3 then
      ∃ c : L, c≠0 ∧ σ c = -c ∧
        ScalarImage (isometries σ (fromBlocks (planeForm c) 0 0 (1 : Matrix Unit Unit L))).subtype T
    else
      let I := Coord (width d)
      let J := Fin (d%2)
      let B : Matrix (I ⊕ I) (I ⊕ I) L := fromBlocks 0 1 1 0
      ScalarImage (isometries σ (fromBlocks B 0 0 (1 : Matrix J J L))).subtype T

def Symplectic (T K : Type) [Group T] [Field K] (t : ℕ) :=
  let I := Coord (t-1)
  let B : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks 0 1 (-1) 0
  Projective (isometries (RingHom.id K) B) T

/-- On k+1 hyperbolic pairs the form is xᵀy. A remaining summand of
dimension r has its own quadratic form. Its type is immaterial. -/
def Omega (T K : Type) [Group T] [Field K] (k r : ℕ) : Prop :=
  let I := Coord k
  let B : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks 0 1 0 0
  ∃ D : Matrix (Fin r) (Fin r) K,
    let H := orthogonal (fromBlocks B 0 0 D)
    ScalarImage (H.subtype.comp (commutator H).subtype) T

variable [Fintype K]

theorem Line.block (h : Line T K) (card : Fintype.card K=q) : LinearBlock T q 1 :=
  Projective.block h card (MonoidHom.id _) injective_id

theorem Linear.block (h : Linear T K d) (card : Fintype.card K=q) :
    LinearBlock T q (width d) :=
  Projective.block h card (pad _) pad_injective

lemma subfield_fixed {L : Type} [Field L] (card : Fintype.card K = q)
    (e : K →+* L) (x : K) : (e x)^q=e x := by
  classical
  rw [← map_pow,← card]
  congr 1
  have pos : 0 < Fintype.card K := Fintype.card_pos
  by_cases h : x = 0
  · rw [h,zero_pow pos.ne']
  have units : (Units.mk0 x h) ^ Fintype.card Kˣ = 1 := pow_card_eq_one
  have pow : x ^ (Fintype.card K-1) = 1 := by
    rw [Fintype.card_units] at units
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val units)
  calc
    _ = x^(Fintype.card K-1+1) := by rw [Nat.sub_add_cancel pos]
    _ = x := by rw [pow_succ,pow,one_mul]

theorem Unitary.block (h : Unitary T K q d) (card : Fintype.card K=q) :
    LinearBlock T q (width d) := by
  obtain ⟨L,_,_,_,e,σ,frob,form⟩ := h
  have fix (x : K) : σ (e x)=e x := (frob _).trans (subfield_fixed card e x)
  split at form
  · rename_i eq
    subst d
    obtain ⟨c,_,_,img⟩ := form
    let l : Plane ≃ HyperbolicPlane := Fintype.equivOfCardEq (by simp [Plane,HyperbolicPlane])
    have ph := img.projective (Subgroup.subtype_injective _)
    exact ph.subblock card ((pad Unit).comp ((SpecialLinearGroup.map e).comp (relabel l)))
      (pad_injective.comp ((extension_injective e).comp (relabel_injective l)))
      (fun A => unitary_plane fix c (relabel l A))
  have ph := form.projective (Subgroup.subtype_injective _)
  exact ph.subblock card ((pad _).comp (dualPair.comp (SpecialLinearGroup.map e)))
    (pad_injective.comp (dualPair_injective.comp (extension_injective e))) (unitary_pairs fix)

theorem Symplectic.block (h : Symplectic T K t) (card : Fintype.card K=q) :
    LinearBlock T q (t-1) :=
  Projective.subblock h card dualPair dualPair_injective
    (fun A => dual_preserves A (.inr (.inl rfl)))

theorem Omega.block {r : ℕ} (h : Omega T K k r) (card : Fintype.card K=q) (big : 2≤k) :
    LinearBlock T q k := by
  obtain ⟨D,img⟩ := h
  have ph := img.projective ((Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _))
  apply ph.derived_block card big ((pad (Fin r)).comp dualPair)
    (pad_injective.comp dualPair_injective)
  intro A
  exact orthogonal_of_pull (pad_preserves (dualPair A) D (dual_preserves A (.inr (.inr rfl))))

end
end DFA.Verification.Models
