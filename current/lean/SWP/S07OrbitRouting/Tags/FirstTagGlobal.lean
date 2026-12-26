import SWP.S07OrbitRouting.Tags.FirstTagBudget

/-! # Lemma 7.2: construct the type primes and bound the actual first tag

The broad prefix count allows the quadratic number of logarithmic schedule
levels used by the root construction; its fixed overhead is absorbed into
the absolute type-prime exponent. A finite isomorphism search then chooses
a coherent representative at each level. `complete_first_tag` constructs
the global odd prime labels, enumerates the actual catalogue, creates the
exact first tags, and proves their rounded integer-dyadic bound from the
verified point-group charge budget.
-/

namespace SWP.FirstTag

open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitPull (Eligible)
open SWP.Earlier (Orbit Catalogue Tags)
open SWP.ModelList (Equivalent)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)

variable {n b f : Nat} {G : FinGroup n} {steps : List Step} {O : Fin b → Orbit G steps}
  {x y : Fin b} {lab : Nat → Model → Nat}

open SWP.TypePrimes

def broadJobExponent (K M : Nat) := TypePrimes.modelDegreeExponent K M + 5 + 2

/-- Count the scheduled type pairs when there are quadratically many
logarithmic levels. The fixed coefficient 30 costs five further powers of
the degree bound, plus two for the quadratic level bound. -/
theorem broad_scheduled_count_bound {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N q threshold M E K : Nat}
    {P : Model → ModelBounds.Name M → Prop}
    (total : ∀ T, ∃ z, P T z)
    (same : ∀ T U z, P T z → P U z → ∃ f, SimpleQuotients.Epi T.group U.group f)
    (cases : ∀ T z, P T z →
      (z.2.1 = 0 ∧ z.2.2 = 0 ∧ T.size ≤ E) ∨
      (5 ≤ z.2.1 ∧ z.2.2 = 0 ∧ Alt T z.2.1 ∧ T.size = Label.order z.2.1) ∨
      (0 < z.2.1 ∧ 2 ≤ z.2.2 ∧ F T.group z.2.1 z.2.2))
    (degree : Degree.DegreeInput F K)
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Fin q)
    (level_unique : ∀ i j, level i = level j →
      ModelList.Equivalent (fees i).model (fees j).model → i = j)
    (qle : q ≤ 30 * threshold^2) (high : ∀ i, threshold < (fees i).degree) :
    TypePrimes.CountBound (broadJobExponent K M) fees := by
  intro b hb
  by_cases small : threshold < b
  · obtain ⟨names, bounds, chosen⟩ := TypePrimes.bounded_names total cases degree hb fees
      (fun i => (fees i).degree ≤ b) (fun _ h => h)
    have thresholdB : threshold ≤ b := Nat.le_of_lt small
    have qb : q ≤ 30 * b^2 := by
      apply Nat.le_trans qle
      exact Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left thresholdB 2)
    have count := TypePrimes.selected_jobs_count same level_unique chosen bounds
    have coefficient : (b^K+1)*(b^K+1)*M ≤ b^TypePrimes.modelDegreeExponent K M :=
      ModelBounds.polynomial hb K M
    have thirty : 30 ≤ b^5 := by
      exact Nat.le_trans (by decide : 30 ≤ 2^5) (Nat.pow_le_pow_left hb 5)
    calc
      TypePrimes.countLe b fees ≤
          (b^K+1)*(b^K+1)*M*q := count
      _ = ((b^K+1)*(b^K+1)*M) * q := rfl
      _ ≤ b^TypePrimes.modelDegreeExponent K M * (30*b^2) :=
        Nat.mul_le_mul coefficient qb
      _ = (b^TypePrimes.modelDegreeExponent K M * 30) * b^2 :=
        (Nat.mul_assoc _ _ _).symm
      _ ≤ (b^TypePrimes.modelDegreeExponent K M*b^5)*b^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ thirty)
      _ = b^broadJobExponent K M := by
        unfold broadJobExponent
        rw [← Nat.pow_add,← Nat.pow_add]
  · have ble : b ≤ threshold := Nat.le_of_not_gt small
    have zero : TypePrimes.countLe b fees = 0 := by
      apply TypePrimes.countLe_eq_zero_of_all_gt
      intro i
      exact Nat.lt_of_le_of_lt ble (high i)
    rw [zero]
    exact Nat.zero_le _

/-- The broad schedule has distinct odd primes before all its levels. -/
theorem broad_type_primes {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N q threshold M E K : Nat}
    (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K)
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Fin q)
    (level_unique : ∀ i j, level i = level j →
      ModelList.Equivalent (fees i).model (fees j).model → i = j)
    (qle : q ≤ 30 * threshold^2) (high : ∀ i, threshold < (fees i).degree) :
    ∃ prime : Fin N → Nat,
      (∀ i, Periods.Prime (prime i) ∧ (fees i).degree ≤ prime i ∧
        prime i ≤ (fees i).degree^TypePrimes.primeExponent (broadJobExponent K M)) ∧
      (∀ i j, i ≠ j → prime i ≠ prime j) ∧ (∀ i, prime i ≠ 2) := by
  obtain ⟨P,total,same,cases⟩ := classify
  have one : 1 ≤ broadJobExponent K M := by
    unfold broadJobExponent TypePrimes.modelDegreeExponent
    exact Nat.le_add_left 1 _
  obtain ⟨prime,good,inj⟩ := TypePrimes.type_primes_at (broadJobExponent K M) one fees
      (broad_scheduled_count_bound total same cases degree fees level level_unique qle high)
  exact ⟨prime,fun i => ⟨(good i).1,(good i).2.2.1,(good i).2.2.2⟩,inj,
    fun i => (good i).2.1⟩

/-- Find a scheduled representative of a model class at one level. -/
def findModel {N : Nat} (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Nat)
    (i : Nat) (D : Model) : List (Fin N) → Nat
  | [] => N
  | j::js =>
    if level j = i then
      if isoBool D (fees j).model then j.val else findModel fees level i D js
    else findModel fees level i D js

/-- Constructive global labels from any full high-degree schedule. -/
def assignedLabel {N : Nat} (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Nat)
    (prime : Fin N → Nat) (i : Nat) (D : Model) : Nat :=
  let j := findModel fees level i D (Catalog.points N)
  if h : j < N then prime ⟨j,h⟩ else 1

theorem findModel_present {N : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Nat} {i : Nat} {D : Model} {j : Fin N} :
    ∀ xs, j ∈ xs → level j = i → Equivalent D (fees j).model →
      findModel fees level i D xs < N := by
  intro xs
  induction xs with
  | nil => intro mem; cases mem
  | cons k ks ih =>
    intro mem hl equiv
    cases mem with
    | head =>
      rw [findModel,ite_eq_left hl,ite_eq_left (isoBool_iff.mpr equiv)]
      exact j.isLt
    | tail _ mem =>
      by_cases hk : level k = i
      · by_cases hit : isoBool D (fees k).model = true
        · rw [findModel,ite_eq_left hk,ite_eq_left hit]
          exact k.isLt
        · rw [findModel,ite_eq_left hk,ite_eq_right hit]
          exact ih mem hl equiv
      · rw [findModel,ite_eq_right hk]
        exact ih mem hl equiv

theorem findModel_spec {N : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Nat} {i : Nat} {D : Model} :
    ∀ xs, findModel fees level i D xs < N →
      ∃ j, j ∈ xs ∧ j.val = findModel fees level i D xs ∧
        level j = i ∧ Equivalent D (fees j).model := by
  intro xs found
  induction xs with
  | nil => rw [findModel] at found; exact (Nat.lt_irrefl N found).elim
  | cons j js ih =>
    by_cases hl : level j = i
    · by_cases hit : isoBool D (fees j).model = true
      · rw [findModel,ite_eq_left hl,ite_eq_left hit]
        exact ⟨j,List.Mem.head js,rfl,hl,isoBool_iff.mp hit⟩
      · rw [findModel,ite_eq_left hl,ite_eq_right hit] at found
        obtain ⟨k,km,code,lev,eq⟩ := ih found
        rw [findModel,ite_eq_left hl,ite_eq_right hit,← code]
        exact ⟨k,List.Mem.tail j km,rfl,lev,eq⟩
    · rw [findModel,ite_eq_right hl] at found
      obtain ⟨k,km,code,lev,eq⟩ := ih found
      rw [findModel,ite_eq_right hl,← code]
      exact ⟨k,List.Mem.tail j km,rfl,lev,eq⟩

theorem assignedLabel_of_present {N : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Nat} {i : Nat} {D : Model} {j : Fin N}
    (unique : ∀ u v, level u = level v → Equivalent (fees u).model (fees v).model → u = v)
    (prime : Fin N → Nat) (hl : level j = i) (eq : Equivalent D (fees j).model) :
    assignedLabel fees level prime i D = prime j := by
  have found := findModel_present (Catalog.points N) (Catalog.point j) hl eq
  obtain ⟨k,km,code,lev,eqk⟩ := findModel_spec (Catalog.points N) found
  have kl : level k = level j := lev.trans hl.symm
  have ke : Equivalent (fees k).model (fees j).model := eqk.symm.trans eq
  have same := unique k j kl ke
  change (if h : findModel fees level i D (Catalog.points N) < N then
    prime ⟨findModel fees level i D (Catalog.points N),h⟩ else 1) = prime j
  rw [dite_eq_left found]
  have fin : (⟨findModel fees level i D (Catalog.points N),found⟩ : Fin N) = j :=
    Fin.ext (code.symm.trans (congrArg Fin.val same))
  rw [fin]

theorem assignedLabel_coherent {N : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Nat} {i : Nat} {D E : Model}
    (unique : ∀ u v, level u = level v → Equivalent (fees u).model (fees v).model → u = v)
    (prime : Fin N → Nat) (eq : Equivalent D E) :
    assignedLabel fees level prime i D = assignedLabel fees level prime i E := by
  by_cases found : findModel fees level i D (Catalog.points N) < N
  · obtain ⟨j,jm,code,hl,eqj⟩ := findModel_spec (Catalog.points N) found
    have eqE : Equivalent E (fees j).model := eq.symm.trans eqj
    rw [assignedLabel_of_present unique prime hl eqj,
      assignedLabel_of_present unique prime hl eqE]
  · have noE : ¬findModel fees level i E (Catalog.points N) < N := by
      intro present
      obtain ⟨j,jm,code,hl,eqj⟩ := findModel_spec (Catalog.points N) present
      have eqD : Equivalent D (fees j).model := eq.trans eqj
      exact found (findModel_present (Catalog.points N) (Catalog.point j) hl eqD)
    change (if h : findModel fees level i D (Catalog.points N) < N then
      prime ⟨findModel fees level i D (Catalog.points N),h⟩ else 1) =
      (if h : findModel fees level i E (Catalog.points N) < N then
      prime ⟨findModel fees level i E (Catalog.points N),h⟩ else 1)
    rw [dite_eq_right found,dite_eq_right noE]

theorem assignedLabel_pos_odd {N : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Nat} {prime : Fin N → Nat}
    (good : ∀ j, Periods.Prime (prime j)) (odd : ∀ j, prime j ≠ 2) (i : Nat) (D : Model) :
    0 < assignedLabel fees level prime i D ∧ ¬2 ∣ assignedLabel fees level prime i D := by
  change (if h : findModel fees level i D (Catalog.points N) < N then
    prime ⟨findModel fees level i D (Catalog.points N),h⟩ else 1) > 0 ∧
    ¬2 ∣ (if h : findModel fees level i D (Catalog.points N) < N then
    prime ⟨findModel fees level i D (Catalog.points N),h⟩ else 1)
  by_cases found : findModel fees level i D (Catalog.points N) < N
  · rw [dite_eq_left found]
    exact ⟨(good _).pos,(Periods.isPrime_iff.mp (by decide : Periods.isPrime 2 = true)).not_divides
      (good _) (Ne.symm (odd _))⟩
  rw [dite_eq_right found]
  exact ⟨Nat.succ_pos 0,
    fun h => Nat.not_succ_le_self 1 (Nat.le_of_dvd Nat.zero_lt_one h)⟩

/-- Construct the globally coherent type primes for all scheduled model
classes. Only the fixed number of levels, a finite complete high-degree
class roster, and its uniqueness within a level are needed. An eligible
presentation need not be literally identical to its roster representative:
coherence assigns the same prime to equivalent presentations. -/
theorem prime_labels_exist {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N M E K L : Nat} (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K) {steps : List Step}
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Nat)
    (bounded : ∀ j, level j < steps.length)
    (unique : ∀ u v, level u = level v → Equivalent (fees u).model (fees v).model → u = v)
    (high : ∀ j, L < (fees j).degree)
    (length_le : steps.length ≤ 30*L^2)
    (cover : ∀ i D d, Eligible steps i D → Series.Minimum D.group d → L < d →
      ∃ j, level j = i ∧ Equivalent D (fees j).model ∧ (fees j).degree = d) :
    ∃ lab, (∀ i D, 0 < lab i D ∧ ¬2 ∣ lab i D) ∧
      PrimeLabels lab steps L (TypePrimes.primeExponent (broadJobExponent K M)) := by
  let levels : Fin N → Fin steps.length := fun j =>
    ⟨level j,bounded j⟩
  have uu : ∀ u v, levels u = levels v → Equivalent (fees u).model (fees v).model → u = v :=
    fun u v e eq => unique u v (congrArg Fin.val e) eq
  obtain ⟨prime,good,distinct,odd⟩ := broad_type_primes classify degree fees levels uu length_le high
  let lab : Nat → Model → Nat := fun i D => assignedLabel fees level prime i D
  refine ⟨lab,?_,?_,?_,?_⟩
  · intro i D
    exact assignedLabel_pos_odd (fun j => (good j).1) odd i D
  · intro i D d elig min large
    obtain ⟨j,lev,model,deg⟩ := cover i D d elig min large
    have eq : lab i D = prime j := assignedLabel_of_present unique prime lev model
    rw [eq,← deg]
    exact good j
  · intro i D j E d e eligD eligE minD minE largeD largeE sep
    obtain ⟨u,levU,modelU,degU⟩ := cover i D d eligD minD largeD
    obtain ⟨v,levV,modelV,degV⟩ := cover j E e eligE minE largeE
    have eqU : lab i D = prime u := assignedLabel_of_present unique prime levU modelU
    have eqV : lab j E = prime v := assignedLabel_of_present unique prime levV modelV
    rw [eqU,eqV]
    apply distinct
    intro same
    subst v
    cases sep with
    | inl ne => exact ne (levU.symm.trans levV)
    | inr diff =>
      exact diff (modelU.trans modelV.symm)
  · intro i D E eligD eligE eq
    unfold lab
    exact assignedLabel_coherent unique prime eq

/-- Complete Lemma 7.2 on an actual numbered catalogue and its finite
high-degree schedule roster. The labels and the exact first tags are
constructed, not supplied. The point data are the ordinary faithful
transitive inputs required to apply 6.4. -/
theorem complete_first_tag {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N M E K L : Nat} (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K) {steps : List Step}
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Nat)
    (bounded : ∀ j, level j < steps.length)
    (unique : ∀ u v, level u = level v → Equivalent (fees u).model (fees v).model → u = v)
    (high : ∀ j, L < (fees j).degree)
    (length_le : steps.length ≤ 30*L^2)
    (cover : ∀ i D d, Eligible steps i D → Series.Minimum D.group d → L < d →
      ∃ j, level j = i ∧ Equivalent D (fees j).model ∧ (fees j).degree = d)
    {S : Fin a → Fin n} {xs : List (PositiveWord a)} (sch : Projective.Schreier)
    (input : Series.ProductInput)
    (points : ∀ {b} {O : Fin b → Orbit G steps} (y : Fin b),
      ∃ r, ∃ A : Support.Action (O y).P r, Blocks.Transitive A ∧
        Faithful A Whole ∧ 0 < r ∧ r ≤ K*K) :
    ∃ lab, (∀ i D, 0 < lab i D) ∧ (∀ i D, ¬2 ∣ lab i D) ∧
      ∃ b, ∃ O : Fin b → Orbit G steps, Catalogue.Ready lab O ∧
        ∀ y, ∃ D E F, Tags L S O xs D E F ∧ (∀ x, ¬2 ∣ (O x).ell) ∧
          D y ≤ 2^(DyadicCalendar.ceilLog
            (K^(10*TypePrimes.primeExponent (broadJobExponent K M)))) := by
  obtain ⟨lab,good,pl⟩ := prime_labels_exist classify degree fees level bounded unique
    high length_le cover
  obtain ⟨b,O,cat⟩ := Catalogue.enumerate G steps lab
  refine ⟨lab,fun i D => (good i D).1,fun i D => (good i D).2,b,O,cat,?_⟩
  intro y
  obtain ⟨r,A,tr,faith,pos,fit⟩ := points y
  obtain ⟨D,E,F,tag⟩ := Earlier.make_tags L S O xs
    (cat.positive (fun i D => (good i D).1)) (cat.cases sch)
    (fun x => Catalogue.radical_cases _)
  exact ⟨D,E,F,tag,cat.odd (fun i D => (good i D).2),
    first_tag_bound sch cat tag pl input tr faith pos fit⟩

end SWP.FirstTag
