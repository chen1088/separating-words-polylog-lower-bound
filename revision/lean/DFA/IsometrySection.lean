import DFA.DeterminantSection
import DFA.FormIndex

/-!
# Isometry groups in the original and reduced dimensions
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] [Group T] {q d : ℕ}
variable {H : Geometry I F} {n : ℕ}

def preserving (H : Geometry I F) : Subgroup (LinearGroup I F) where
  carrier := {x | (∀ v w, H.B (x v) (x w)=H.B v w) ∧ ∀ v, H.Q (x v)=H.Q v}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨bx,qx⟩ ⟨by',qy⟩
    exact ⟨fun v w => (bx _ _).trans (by' v w),fun v => (qx _).trans (qy v)⟩
  inv_mem' := by
    rintro x ⟨bx,qx⟩
    constructor
    · intro v w
      change H.B (x.symm v) (x.symm w)=_
      rw [← bx,x.apply_symm_apply,x.apply_symm_apply]
    intro v
    change H.Q (x.symm v)=_
    rw [← qx,x.apply_symm_apply]

lemma is_full (H : Geometry I F) : H.Full (rep (preserving H)) := by
  constructor
  · intro x
    rw [rep_run]
    exact x.property
  intro M h
  have inj : Injective M := by
    intro v w eq
    apply sub_eq_zero.mp
    apply H.sep
    intro u
    rw [map_sub,← h.1,← h.1 u w,eq,sub_self]
  exact ⟨⟨LinearEquiv.ofInjectiveEndo M inj,h⟩,rfl⟩

lemma form_case [Fintype F] [Fintype T] [IsSimpleGroup T] {U : Subgroup (SL I F)}
    (D : Hyperbolic H n) (room : 2*n≤Fintype.card I)
    (h : Match (preserving H) U.subtype) (c : Verification.Models.Projective U T)
    (ord : Fintype.card F=q) (dim : Fintype.card I=d) (large : 128≤d)
    (nt : Nonabelian T) : Natural T q d :=
  from_det (.inr ⟨H,n,room,⟨D⟩,is_full H⟩) h U.subtype_injective ord dim large nt c

variable {G J : Type} [Group G] [Group J]

lemma solvable_factor {N : Subgroup G} [N.Normal] (eq : N=derivedSeries G 2) :
    IsSolvable (G ⧸ N) := by
  refine ⟨2,?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N),← eq,
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

lemma factor_cover {τ : G →* Square I F} (inj : Injective τ)
    (N : Subgroup G) [N.Normal] :
    Nonempty (Cover (τ.comp N.subtype) τ (QuotientGroup.mk' N)) := by
  refine ⟨inj,QuotientGroup.mk'_surjective N,N.subtype,fun _ => rfl,fun g => ?_⟩
  rw [← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

lemma derived_case [Fintype F] [Fintype T] [IsSimpleGroup T]
    {τ : G →* Square I F} (inj : Injective τ) (full : H.Full τ)
    (D : Hyperbolic H n) (room : 2*n≤Fintype.card I)
    (ord : Fintype.card F=q) (dim : Fintype.card I≤d) (large : 128≤Fintype.card I)
    (nt : Nonabelian T) (c : Nonabelian (derivedSeries G 2) →
      Verification.Models.Projective (derivedSeries G 2) T) : Natural T q d := by
  let N := derivedSeries G 2
  letI : N.Normal := derivedSeries_normal G 2
  letI : IsSolvable (G ⧸ N) := solvable_factor rfl
  letI := Fintype.ofInjective _ inj
  letI := Fintype.ofFinite N
  letI := Fintype.ofFinite (G ⧸ N)
  obtain ⟨cov⟩ := factor_cover inj N
  have a : Ambient τ := .inr ⟨H,n,room,⟨D⟩,full⟩
  have r : 8≤n := by have := Block.space D.order; omega
  obtain ⟨B⟩ := Geometry.frame (π:=QuotientGroup.mk' N) D r inj full
  have low := Geometry.Frame.quotient (D:=B) inj (QuotientGroup.mk'_surjective N)
  rw [ord] at low
  have faith : Injective (τ.comp N.subtype) := inj.comp N.subtype_injective
  exact build faith a cov large ord dim low nt c

theorem via_derived [Fintype F] [Fintype T] [IsSimpleGroup T]
    {R : Type} [Fintype R] [DecidableEq R] {U : Subgroup (SL R F)}
    {B : Subgroup (LinearGroup R F)} (h : Match B U.subtype)
    (c : Verification.Models.Projective (commutator U) T)
    (f : B →* (preserving H)) (onto : Surjective f)
    (D : Hyperbolic H n) (room : 2*n≤Fintype.card I)
    (ord : Fintype.card F=q) (dim : Fintype.card I≤d) (large : 128≤Fintype.card I)
    (nt : Nonabelian T) : Natural T q d := by
  apply derived_case (rep_faith _) (is_full H) D room ord dim large nt
  exact fun na => descend c nt _
    (reaches (incl h) (determinant B) (det_kernel h).le) f onto na

end
end DFA.Revision.ClassicalData
