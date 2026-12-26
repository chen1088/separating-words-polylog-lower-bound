import DFA.PolarForm

/-!
# The nondegenerate space after removing the radical

If the quadratic form is nonzero on the radical, we retain the
alternating form on the quotient. Otherwise both forms descend.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I J F : Type} [Field F]
namespace Quad.Cut
variable {D : Quad I F} (A : D.Cut J)

def Vanishes := ∀ x, A.P x=0 → D.Q x=0

lemma char_two (h : ¬ A.Vanishes) : (2:F)=0 := by
  unfold Vanishes at h
  push_neg at h
  obtain ⟨x,hx,nx⟩ := h
  have e := (A.kernel _).mp hx x
  rw [D.double] at e
  exact (mul_eq_zero.mp e).resolve_right nx

lemma error (x) : A.P (x-A.E (A.P x))=0 := by rw [map_sub,A.section_eq,sub_self]

lemma pair_right (x y) : D.B x (A.E (A.P y))=D.B x y := by
  have z := (A.kernel _).mp (A.error y) x
  rw [map_sub,sub_eq_zero] at z
  exact z.symm

lemma pair_p (x y) : D.B (A.E (A.P x)) (A.E (A.P y))=D.B x y := by
  rw [A.pair_right,D.symm,A.pair_right,D.symm]

lemma add_error (x r) (h : A.P r=0) : D.Q (x+r)=D.Q x+D.Q r := by
  rw [D.polar,(A.kernel r).mp h,add_zero]

lemma factors (h : A.Vanishes) (x) : D.Q (A.E (A.P x))=D.Q x := by
  have e := A.add_error (A.E (A.P x)) _ (A.error x)
  rwa [add_sub_cancel,h _ (A.error x),add_zero,eq_comm] at e

def space : Geometry J F where
  σ := RingHom.id F
  invol _ := rfl
  sign := 1
  B x := (D.B (A.E x)).comp A.E
  swap := fun x y => (D.symm _ _).trans (one_mul _).symm
  sep := by
    intro x h
    rw [← A.section_eq x,A.kernel]
    intro y
    rw [D.symm,← A.pair_right,D.symm]
    exact h _
  Q x := if A.Vanishes then D.Q (A.E x) else 0
  kind := by
    by_cases h : A.Vanishes
    · right
      simp [h,D.scale,D.polar]
    left
    refine ⟨fun _ => if_neg h,.inl (fun x => ?_)⟩
    change D.B (A.E x) (A.E x)=0
    rw [D.double,A.char_two h,zero_mul]

lemma polarized (x y) : A.space.B x y=D.B (A.E x) (A.E y) := rfl

lemma q_space (h : A.Vanishes) (x) : A.space.Q x=D.Q (A.E x) := if_pos h

lemma zero_space (h : ¬ A.Vanishes) (x) : A.space.Q x=0 := if_neg h

lemma intertwine (g : D.group) (x) : A.P (g.val (A.E (A.P x)))=A.P (g.val x) := by
  symm
  rw [← sub_eq_zero,← map_sub,← map_sub,A.kernel]
  intro y
  obtain ⟨z,rfl⟩ := g.val.surjective y
  rw [D.keep]
  exact (A.kernel _).mp (A.error _) _

def induced (g : D.group) : Op J F := A.P.comp (g.val.toLinearMap.comp A.E)

lemma induced_p (g : D.group) (x) : A.induced g (A.P x)=A.P (g.val x) := A.intertwine g x

lemma iso (g : D.group) : A.space.Isometry (A.induced g) := by
  constructor
  · intro x y
    rw [A.polarized,A.polarized]
    exact (A.pair_p _ _).trans (D.keep _ _ _)
  intro x
  by_cases h : A.Vanishes
  · rw [A.q_space h,A.q_space h]
    exact (A.factors h _).trans (g.property _)
  rw [A.zero_space h,A.zero_space h]

lemma induced_injective (g : D.group) : Injective (A.induced g) := by
  intro x y eq
  apply sub_eq_zero.mp
  apply A.space.sep
  intro v
  rw [map_sub,← (A.iso g).1 v x,← (A.iso g).1 v y,eq,sub_self]

variable [Fintype J]

def project : D.group →* preserving A.space where
  toFun g := ⟨LinearEquiv.ofInjectiveEndo (A.induced g) (A.induced_injective g),A.iso g⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact A.section_eq x
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact (A.intertwine g (h.val (A.E x))).symm

lemma action (g : D.group) (x) : (A.project g).val x=A.P (g.val (A.E x)) := rfl

end Quad.Cut

end
end DFA.Revision.ClassicalData
