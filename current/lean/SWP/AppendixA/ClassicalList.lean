import SWP.S08OrbitComparisons.Classical.RootSeriesLift

/-! # The matrix group and its projective image in the classical list -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Kind)
variable {R : Type} [Field R] {a b d e h m n t q p r u : Nat}
variable {T : FinGroup m}

section
variable {K : Subgroup (LinearGroup R d)}

noncomputable def asMatrix (R : Type) [Field R] (d : Nat) :
    LinearGroup R d ≃* General d R :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Vec R d)).symm.trans
    Matrix.GeneralLinearGroup.toLin.symm

noncomputable def matrixGroup (K : Subgroup (LinearGroup R d)) :=
  (asMatrix R d).toMonoidHom.comp K.subtype

noncomputable def imageInPGL (K : Subgroup (LinearGroup R d)) : K →* ProjectiveGroup d R :=
  Matrix.ProjGenLinGroup.mk.comp (matrixGroup K)

theorem ImageMap.matrix_kernel (p : ImageMap K T) (simple : SimpleQuotients.NonabelianSimple T) :
    (imageInPGL K).ker = p.hom.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,imageInPGL,MonoidHom.comp_apply,
    Matrix.ProjGenLinGroup.mk_eq_one,Subgroup.mem_center_iff]
  change (∀ y, y * asMatrix R d x.val = asMatrix R d x.val * y) ↔ _
  constructor
  · intro cen
    apply (p.central simple x).mpr
    intro y
    apply Subtype.ext
    apply (asMatrix R d).injective
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,cen]
  intro a y
  obtain ⟨c,h⟩ := (p.kernel x).mp a
  obtain ⟨z,rfl⟩ := (asMatrix R d).surjective y
  rw [← map_mul,← map_mul]
  apply congrArg (asMatrix R d)
  apply LinearEquiv.ext
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h,h,map_smul]

theorem ImageMap.entry (p : ImageMap K T) (simple : SimpleQuotients.NonabelianSimple T) :
    ProjectiveImage T (matrixGroup K).range := by
  have a : Nonempty (Carrier T ≃* (imageInPGL K).range) := by
    have e : Nonempty ((K ⧸ p.hom.ker) ≃* (imageInPGL K).range) := by
      exact ⟨(QuotientGroup.quotientMulEquivOfEq (p.matrix_kernel simple).symm).trans
        (QuotientGroup.quotientKerEquivRange _)⟩
    obtain ⟨g⟩ := e
    exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _ p.onto).symm.trans g⟩
  rw [imageInPGL,MonoidHom.range_comp] at a
  obtain ⟨g⟩ := a
  exact ⟨(Carrier.index T).symm.trans g.toEquiv,fun x y => map_mul g ⟨x⟩ ⟨y⟩⟩

/-! ## The Lie list with its classical groups in standard coordinates -/

/-- Names for the classical groups in A.6 above the fixed cutoff. These
are PSL, PSp, PSU and the projective image of the derived orthogonal
group, in the hyperbolic coordinates of A.11. Only the groups and their
parameters are specified. -/
inductive ClassicalName (T : FinGroup m) (r q : Nat) : Prop where
  | image {R : Type} [Field R] [Fintype R] {h b : Nat} {k : Kind}
      {J K : Subgroup (LinearGroup R (128+(h+h+b)))}
      (series : Series R h b r q k J K) (proj : ImageMap K T) : ClassicalName T r q

theorem ClassicalName.entry (a : ClassicalName T r q) (simple : SimpleQuotients.NonabelianSimple T) :
    ClassicalEntry T r q := by
  cases a with
  | image s proj => exact .image s.shape (proj.entry simple)

/-- In ranks 9 through 159 only the projective dimension and matrix
field matter. Starting at rank 160 we use the actual classical series.
The low-rank names and the type labels are retained in F. -/
def classicalList (F : Degree.Family) : Degree.Family := fun T r q =>
  F T r q ∧ SimpleQuotients.NonabelianSimple T ∧ 2 ≤ q ∧
  (9 ≤ r → r < 160 → ClassicalEntry T r q) ∧ (160 ≤ r → ClassicalName T r q)

theorem classicalList_section (F : Degree.Family) (a : classicalList F T r q) : lieList F T r q := by
  refine ⟨a.1,a.2.2.1,fun h => ?_⟩
  by_cases small : r < 160
  · exact a.2.2.2.1 h small
  exact (a.2.2.2.2 (by omega)).entry a.2.1

theorem classicalList_numbered (F : Degree.Family) : Bands.ClassicalModels (classicalList F) numberedFields :=
  fun n T r q h => numbered_models F n T r q (classicalList_section F h)

theorem classicalList_order {F : Degree.Family} (a : Degree.OrderInput F t) :
    Degree.OrderInput (classicalList F) t := fun h => a h.1

theorem classicalList_degree {F : Degree.Family} (a : Degree.DegreeInput F t) :
    Degree.DegreeInput (classicalList F) t := ⟨a.1,fun h => a.2 h.1⟩

end

/-! ## Numerical inputs for the named classical groups -/

/-- A.13 in the large dimensions used for the list. -/
def IsometryIndices :=
  ∀ {R : Type} [Field R] [Fintype R] {h b r q k}
    {J K : Subgroup (LinearGroup R (128+(h+h+b)))},
    Series R h b r q k J K → 2 ≤ q → 160 ≤ 128+(h+h+b) →
    K.relIndex J = indexSize q (Fintype.card R) k

noncomputable def outerOrder (T : FinGroup m) :=
  (MulAut.conj : Carrier T →* MulAut (Carrier T)).range.index

/-- A.15. The order of Out(T), with no assertion about representatives. -/
def OuterOrders :=
  ∀ {R : Type} [Field R] [Fintype R] {h b r q k}
    {J K : Subgroup (LinearGroup R (128+(h+h+b)))} {m} {T : FinGroup m},
    Series R h b r q k J K → ImageMap K T → SimpleQuotients.NonabelianSimple T →
    2 ≤ q → 160 ≤ 128+(h+h+b) →
    outerOrder T = absoluteDegree R * outerFactor r q b k

/-- A.16 for the simple Lie-type entries with their indicated parameters. -/
def ClassNumbers (F : Degree.Family) :=
  ∀ {m r q} {T : FinGroup m}, SimpleQuotients.NonabelianSimple T → F T r q → ClassNumber T r q

theorem outer_order_bound [Fintype R] {k : Kind} (simple : SimpleQuotients.NonabelianSimple T)
    (order : outerOrder T = absoluteDegree R * outerFactor r q b k) :
    OrderBound R T r q b k := by
  let f := (MulAut.conj : Carrier T →* MulAut (Carrier T))
  have e : Nat.card f.range = m :=
    (Nat.card_congr (MonoidHom.ofInjective (Carrier.inner_injective simple)).toEquiv).symm.trans
      Carrier.card
  unfold OrderBound
  rw [← f.range.card_mul_index,e,mul_assoc,← order]
  exact le_rfl

/-! ## Building the high-rank models in Lemma 6.20 -/

/-- For every high-rank row of the classification, assemble the ambient
group, projective map, reader, matching inclusion and natural actions.
The cutoff is an absolute constant independent of all models. -/
theorem classical_model {F : Degree.Family}
    (indices : IsometryIndices) (witt : WittExtension) (outer : OuterOrders)
    (classes : ClassNumbers F) (row : classicalList F T r q) (high : 159 < r) :
    Realized T r q := by
  obtain ⟨lie,simple,big,_,name⟩ := row
  cases name high with
  | @image R _ _ h b k J K s proj =>
    have dim : 160 ≤ 128+(h+h+b) := high.trans_le (s.shape.parameter_le big).2
    have idx := indices s big dim
    have bound := outer_order_bound simple (outer s proj simple big dim)
    exact s.model proj simple big dim idx witt bound (classes simple lie)

theorem classified_models {F : Degree.Family}
    (list : ModelBounds.ListInput (classicalList F) ModelList.Alt a b)
    (degree : Degree.DegreeInput F d) (orders : Degree.OrderInput F e)
    (indices : IsometryIndices) (witt : WittExtension) (outer : OuterOrders)
    (classes : ClassNumbers F)
    (width : ∀ {n} (U : FinGroup n), SimpleQuotients.NonabelianSimple U → NormalSubsetWidth U u)
    (sch : Projective.Schreier) :
    ModelProbes.Classified (classicalList F) a b d e 159 u (120*u) :=
  ⟨list,classicalList_degree degree,classicalList_order orders,
    fun _ row high => (classical_model indices witt outer classes row high).large width sch⟩

end SWP.ClassicalGeometry
