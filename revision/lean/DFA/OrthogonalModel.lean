import DFA.SplitQuadratic

/-!
# The orthogonal rows of the original tables
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {A I J F : Type} [Field F] [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
  {M : Square I F}

variable [DecidableEq I] [DecidableEq J] (C : (Quad.ofMatrix M).Cut J)

omit [Fintype J] in
lemma unchanged (i : A ⊕ A) :
    (expand A C).E (axis F (.inl i))=axis F (.inl i) := by
  have z : (axis F (Sum.inl i : (A ⊕ A) ⊕ J)) ∘ Sum.inr=0 := by
    ext j
    simp [axis_val]
  change Sum.elim _ (C.E (_ ∘ Sum.inr))=_
  rw [z,map_zero]
  ext j
  cases j <;> simp [axis_val]

omit [Fintype J] in
lemma left_pair (i : A) (v : V ((A ⊕ A) ⊕ J) F) :
    (expand A C).space.B (axis F (.inl (.inl i))) v=v (.inl (.inr i)) := by
  rw [Quad.Cut.polarized,unchanged]
  change gram (RingHom.id F) _ _ _=_
  rw [left_axis,polar_value]
  rfl

omit [Fintype J] in
lemma right_pair (i : A) (v : V ((A ⊕ A) ⊕ J) F) :
    (expand A C).space.B (axis F (.inl (.inr i))) v=v (.inl (.inl i)) := by
  rw [Quad.Cut.polarized,unchanged]
  change gram (RingHom.id F) _ _ _=_
  rw [left_axis,polar_value]
  rfl

omit [Fintype J] in
lemma pair_quad (i : A ⊕ A) : (expand A C).space.Q (axis F (.inl i))=0 := by
  by_cases h : (expand A C).Vanishes
  · rw [Quad.Cut.q_space _ h,unchanged]
    change gram (RingHom.id F) (splitMatrix A M) (axis F (.inl i)) (axis F (.inl i))=0
    rw [gram_entry]
    cases i <;> simp [splitMatrix]
  exact Quad.Cut.zero_space _ h _

omit [Fintype J] in
lemma orth_pair (i : A) :
    (expand A C).space.Pair (.inl (.inl i)) (.inl (.inr i)) := by
  refine ⟨⟨?_,pair_quad C _⟩,⟨?_,pair_quad C _⟩,?_,?_⟩
  · simp [left_pair,axis_val]
  · simp [right_pair,axis_val]
  · simp [left_pair,axis_val]
  intro k a b
  rw [left_pair,right_pair,axis_val,axis_val,if_neg b.symm,if_neg a.symm]
  exact ⟨rfl,rfl⟩

variable {T : Type} [Group T] [Fintype T] [IsSimpleGroup T] [Fintype F]
  {q k r : ℕ}

theorem orth (nt : Nonabelian T) (card : Fintype.card F=q) (big : 128≤k)
    (small : r≤2) (x : Models.Omega T F k r) : Natural T q (2*(k+1)+r) := by
  let Z := Coord k
  obtain ⟨D,img⟩ := x
  obtain ⟨t,le,⟨C⟩⟩ := (Quad.ofMatrix D).reduce
  rw [Fintype.card_fin] at le
  have size : Fintype.card Z=k+1 := by simp [Z,Coord]
  have dim : Fintype.card ((Z ⊕ Z) ⊕ Fin t)=2*(k+1)+t := by simp [size,two_mul]
  obtain ⟨H⟩ := paired_order _ _ (Sum.inl_injective.comp Sum.inl_injective)
    (Sum.inl_injective.comp Sum.inr_injective) (fun _ _ e => Sum.inl_ne_inr (Sum.inl.inj e))
    (orth_pair (A:=Z) C) (by omega) (by omega)
  have proj := img.projective ((Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _))
  exact via_derived (Quad.quad_match (splitMatrix Z D)) proj
    (expand Z C).project (expand Z C).onto H (by omega) card (by omega) (by omega) nt

end
end DFA.Revision.ClassicalData
