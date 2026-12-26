import DFA.ScalarSection

/-!
# Full groups and determinant-one subgroups

The earlier models are matrix groups. Here we pass to linear
equivalences, and use the determinant image as a solvable quotient.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] [Group T] {q d : ℕ}

abbrev LinearGroup (I F : Type) [Field F] := V I F ≃ₗ[F] V I F

def rep (J : Subgroup (LinearGroup I F)) : J →* Square I F where
  toFun x := mat x.val.toLinearMap
  map_one' := LinearMap.toMatrix'_one
  map_mul' x y := LinearMap.toMatrix'_mul x.val.toLinearMap y.val.toLinearMap

lemma rep_faith (J : Subgroup (LinearGroup I F)) : Injective (rep J) := by
  intro x y e
  exact Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective e))

lemma rep_run {J : Subgroup (LinearGroup I F)} (x : J) :
    MatrixGroup.run (rep J) x=x.val.toLinearMap := draw_mat rfl

def determinant (J : Subgroup (LinearGroup I F)) : J →* Fˣ := LinearEquiv.det.comp J.subtype

variable {J : Subgroup (LinearGroup I F)} {k : K →* SL I F}

def Match (J : Subgroup (LinearGroup I F)) (k : K →* SL I F) :=
  ∀ A, SpecialLinearGroup.toLin' A∈J ↔ ∃ x, k x=A

def incl (h : Match J k) : K →* J :=
  (SpecialLinearGroup.toLin'.comp k).codRestrict J (fun x => (h _).mpr ⟨x,rfl⟩)

lemma incl_injective (h : Match J k) (inj : Injective k) : Injective (incl h) :=
  fun _ _ e => inj (SpecialLinearGroup.toLin'_injective (congrArg Subtype.val e))

lemma det_one (x : J) : determinant J x=1 ↔ (rep J x).det=1 := by
  rw [Units.ext_iff]
  change (LinearEquiv.det x.val).val=1 ↔ (mat x.val.toLinearMap).det=1
  rw [LinearEquiv.coe_det,mat,LinearMap.det_toMatrix']

lemma included (h : Match J k) (x : K) : rep J (incl h x)=(k x).val := by
  change LinearMap.toMatrix' (SpecialLinearGroup.toLin' (k x)).toLinearMap=_
  rw [SpecialLinearGroup.toLin'_to_linearMap,LinearMap.toMatrix'_toLin']

lemma det_kernel (h : Match J k) : (determinant J).ker=(incl h).range := by
  apply le_antisymm
  · intro x m
    let A : SL I F := ⟨rep J x,(det_one x).mp m⟩
    have e : SpecialLinearGroup.toLin' A=x.val := by
      apply LinearEquiv.toLinearMap_injective
      rw [SpecialLinearGroup.toLin'_to_linearMap]
      exact Matrix.toLin'_toMatrix' _
    obtain ⟨y,hy⟩ := (h A).mp (by rw [e]; exact x.property)
    exact ⟨y,rep_faith J ((included h y).trans (congrArg Subtype.val hy))⟩
  rintro _ ⟨x,rfl⟩
  exact (det_one _).mpr (by rw [included]; exact (k x).property)

lemma determinant_cover (h : Match J k) :
    Nonempty (Cover ((rep J).comp (incl h)) (rep J) (determinant J).rangeRestrict) := by
  refine ⟨rep_faith J,MonoidHom.rangeRestrict_surjective _,incl h,fun _ => rfl,fun g => ?_⟩
  rw [← Subtype.val_inj]
  change determinant J g=1 ↔ _
  rw [← MonoidHom.mem_ker,det_kernel h]
  rfl

theorem from_det [Fintype F] [Fintype T] [IsSimpleGroup T]
    (ambient : Ambient (rep J)) (h : Match J k) (inj : Injective k)
    (ord : Fintype.card F=q) (dim : Fintype.card I=d) (large : 128≤d)
    (nt : Nonabelian T) (c : Verification.Models.Projective K T) : Natural T q d := by
  subst q d
  letI := Fintype.ofInjective _ (rep_faith J)
  letI := Fintype.ofInjective _ ((rep_faith J).comp (incl_injective h inj))
  letI := Fintype.ofFinite (determinant J).range
  obtain ⟨cov⟩ := determinant_cover h
  have ok : Injective ((rep J).comp (incl h)) := (rep_faith J).comp (incl_injective h inj)
  refine build ok ambient cov large rfl le_rfl ?_ nt (fun _ => c)
  have sub : Fintype.card (determinant J).range ≤ Fintype.card F :=
    Fintype.card_le_of_injective (fun x : (determinant J).range => x.val.val)
      (fun _ _ eq => Subtype.ext (Units.ext eq))
  exact sub.trans ((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right Fintype.card_pos (by decide : 1≤36)))

lemma linear_case [Fintype F] [Fintype T] [IsSimpleGroup T]
    (c : Verification.Models.Projective (SL I F) T) (ord : Fintype.card F=q)
    (dim : Fintype.card I=d) (large : 128≤d) (nt : Nonabelian T) : Natural T q d := by
  let J : Subgroup (LinearGroup I F) := ⊤
  have h : Match J (MonoidHom.id (SL I F)) := fun A => ⟨fun _ => ⟨A,rfl⟩,fun _ => trivial⟩
  apply from_det _ h injective_id ord dim large nt c
  exact .inl (fun M inj => ⟨⟨LinearEquiv.ofInjectiveEndo M inj,trivial⟩,rfl⟩)

end
end DFA.Revision.ClassicalData
