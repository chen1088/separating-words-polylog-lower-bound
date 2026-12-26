import SWP.S07OrbitRouting.Tags.RootSlotsInput

/-! # Instantiate the first-tag construction from a model-list package

The raw class roster in `ModelList.Lists` is refined into literal scheduled
models and minimum degrees. No choice is made on isomorphism classes and no
literal equality is inferred from an epimorphism. The final theorem supplies
all roster inputs to `complete_first_tag` directly.
-/

namespace SWP.FirstTag
namespace Roster

open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitPull (Eligible)
open SWP.ModelList (Equivalent)
open SWP.OrbitBudget (Fee)
open SWP.CosetWords (Whole)

variable {n K : Nat} {G : FinGroup n} {steps : List Step} {ys zs : List Fee} {L : Nat}

/-- A class-distinct fee list is genuinely duplicate-free. -/
theorem list_nodup {xs : List Fee} (a : ModelList.Distinct xs) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun hx => a.1 ⟨x,hx,Equivalent.refl _⟩) (ih a.2)

/-- The two source families have no common model presentation. -/
theorem cross_different (a : ModelList.Lists G ys zs) {u v : Fee}
    (hu : u ∈ ys) (hv : v ∈ zs) (eq : u.model = v.model) : False := by
  obtain ⟨_,_,_,part⟩ := a.data
  exact part.apart hu hv (by rw [eq]; exact Equivalent.refl _)

theorem source_nodup (a : ModelList.Lists G ys zs) : (ys ++ zs).Nodup := by
  refine List.nodup_append.mpr ⟨list_nodup a.clean.1, list_nodup a.clean.2, ?_⟩
  exact fun _ hu _ hv eq => cross_different a hu hv (congrArg Fee.model eq)

theorem minimum_unique {n : Nat} {T : FinGroup n} {a b : Nat}
    (ha : Series.Minimum T a) (hb : Series.Minimum T b) : a = b :=
  Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

/-- Fee uniqueness across source families at the isomorphism-class level. -/
theorem fee_equiv_unique (a : ModelList.Lists G ys zs)
    {u v : Fee} (hu : u ∈ ys ∨ u ∈ zs) (hv : v ∈ ys ∨ v ∈ zs)
    (eq : Equivalent u.model v.model) : u = v := by
  cases hu with
  | inl hu =>
    cases hv with
    | inl hv => exact a.clean.1.unique hu hv eq
    | inr hv =>
      obtain ⟨_,_,_,part⟩ := a.data
      exact (part.apart hu hv eq).elim
  | inr hu =>
    cases hv with
    | inl hv =>
      obtain ⟨_,_,_,part⟩ := a.data
      exact (part.apart hv hu eq.symm).elim
    | inr hv => exact a.clean.2.unique hu hv eq

theorem enumerate_nodup {X : Type} (xs : List X) (nd : xs.Nodup) :
    ∃ f : Fin xs.length → X, (∀ i, f i ∈ xs) ∧
      (∀ x ∈ xs, ∃ i, f i = x) ∧ ∀ i j, f i = f j → i = j :=
  ⟨xs.get, xs.get_mem, fun _ hx => List.mem_iff_get.mp hx, fun _ _ => nd.get_inj_iff.mp⟩

/-- The literal model presentations in the simple steps of a schedule. -/
def models : List Step → List Model
  | [] => []
  | .derived :: rest => models rest
  | .simple l :: rest => l ++ models rest

theorem models_append (s t : List Step) : models (s ++ t) = models s ++ models t := by
  induction s with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | derived =>
      change models (ss ++ t) = models ss ++ models t
      exact ih
    | simple l =>
      change l ++ models (ss ++ t) = (l ++ models ss) ++ models t
      rw [ih,List.append_assoc]

theorem models_round_succ (A B : Nat → List Model) (k : Nat) :
    models (Schedule.rounds A B (k+1)) =
      models (Schedule.rounds A B k) ++ A (k+1) ++ B (k+1) := by
  change models (Schedule.rounds A B k ++
    [.derived,.simple (A (k+1)),.simple (B (k+1))]) =
    models (Schedule.rounds A B k) ++ A (k+1) ++ B (k+1)
  rw [models_append]
  change models (Schedule.rounds A B k) ++
    (A (k+1) ++ (B (k+1) ++ [])) =
    (models (Schedule.rounds A B k) ++ A (k+1)) ++ B (k+1)
  simp [List.append_assoc]

theorem eligible_models {i : Nat} {D : Model} {steps : List Step} :
    Eligible steps i D → D ∈ models steps := by
  intro h
  induction steps generalizing i with
  | nil => obtain ⟨_,e,_⟩ := h; cases e
  | cons s rest ih =>
    cases s with
    | derived =>
      cases i with
      | zero => obtain ⟨_,e,_⟩ := h; cases e
      | succ i => exact ih h
    | simple l =>
      rw [models]
      cases i with
      | zero =>
        obtain ⟨_,e,mem⟩ := h
        cases e
        exact Sampling.mem_append_left mem _
      | succ i =>
        obtain ⟨l,e,mem⟩ := h
        exact Sampling.mem_append_right _ (ih ⟨l,e,mem⟩)

theorem models_round_members {A B : Nat → List Model} {D : Model} (t : Nat)
    (mem : D ∈ models (Schedule.rounds A B t)) :
    ∃ i, D ∈ A i ∨ D ∈ B i := by
  induction t with
  | zero => cases mem
  | succ t ih =>
    rw [models_round_succ] at mem
    rcases List.mem_append.mp mem with first|second
    · rcases List.mem_append.mp first with old|current
      · obtain ⟨i,h⟩ := ih old
        exact ⟨i,h⟩
      exact ⟨t+1,Or.inl current⟩
    exact ⟨t+1,Or.inr second⟩

/-- Every model of the plan literally comes from one of the two cuts. -/
theorem plan_models {D : Model} (mem : D ∈ models (ModelList.plan ys zs K)) :
    ∃ t, D ∈ ModelList.list ys K t ∨ D ∈ ModelList.list zs K t := by
  exact models_round_members (DyadicCalendar.rounds K) mem

/-- The raw source and level grid. All its entries are ordinary data. -/
def grid (xs : List Fee) (steps : List Step) : List (Fee × Fin steps.length) :=
  xs ×ˢ Catalog.points steps.length

theorem grid_source {xs : List Fee} {x : Fee × Fin steps.length}
    (mem : x ∈ grid xs steps) : x.1 ∈ xs :=
  (List.mem_product.mp mem).1

theorem grid_mem {xs : List Fee} (fee : Fee) (i : Fin steps.length)
    (mem : fee ∈ xs) : (fee,i) ∈ grid xs steps :=
  List.mem_product.mpr ⟨mem,Catalog.point _⟩

theorem grid_nodup {xs : List Fee} (nd : xs.Nodup) : (grid xs steps).Nodup :=
  nd.product (TypePrimes.catalog_points_nodup _)

theorem source_split {ys zs : List Fee} {fee : Fee}
    (mem : fee ∈ ys ++ zs) : fee ∈ ys ∨ fee ∈ zs :=
  List.mem_append.mp mem

/-- High-degree candidates carry no unproved eligibility flags. -/
def high (xs : List Fee) (L : Nat) (steps : List Step) : List (Fee × Fin steps.length) :=
  Periods.keep (fun u => decide (L < u.1.degree)) (grid xs steps)

theorem high_source {xs : List Fee} {x : Fee × Fin steps.length}
    (mem : x ∈ high xs L steps) : x.1 ∈ xs :=
  grid_source (Periods.keep_mem.mp mem).1

theorem high_large {xs : List Fee} {x : Fee × Fin steps.length}
    (mem : x ∈ high xs L steps) : L < x.1.degree :=
  of_decide_eq_true (Periods.keep_mem.mp mem).2

theorem high_mem {xs : List Fee} (fee : Fee) (i : Fin steps.length)
    (mem : fee ∈ xs) (large : L < fee.degree) : (fee,i) ∈ high xs L steps := by
  apply Periods.keep_mem.mpr
  exact ⟨grid_mem fee i mem,decide_eq_true large⟩

/-- The finite literal roster used by the global prime constructor. -/
def Data (_G : FinGroup n) (ys zs : List Fee) (steps : List Step) (L : Nat) : Prop :=
  ∃ size, ∃ fees : Fin size → Fee, ∃ level : Fin size → Nat,
    (∀ i, level i < steps.length) ∧
    (∀ i, fees i ∈ ys ∨ fees i ∈ zs) ∧
    (∀ i, L < (fees i).degree) ∧
    (∀ i j, level i = level j → Equivalent (fees i).model (fees j).model → i = j) ∧
    ∀ i D d, Eligible steps i D →
    Series.Minimum D.group d → L < d →
    ∃ j, level j = i ∧
      (fees j).model = D ∧ (fees j).degree = d

/-- Build the roster directly from the generated schedule. -/
theorem roster (ls : ModelList.Lists G ys zs) (L : Nat) :
    Data G ys zs (ModelList.plan ys zs K) L := by
  let chosen := high (ys++zs) L (ModelList.plan ys zs K)
  have unique : chosen.Nodup := Periods.keep_unique _ (grid_nodup (source_nodup ls))
  let fees := chosen.get
  have members := chosen.get_mem
  let level : Fin chosen.length → Nat := fun j => (fees j).2.val
  refine ⟨chosen.length,fun j => (fees j).1,level,fun j => (fees j).2.isLt,
    fun j => source_split (high_source (members j)),
    fun j => high_large (members j),?_,?_⟩
  · intro i j lev equiv
    apply unique.get_inj_iff.mp
    apply Prod.ext ?_ (Fin.ext lev)
    exact fee_equiv_unique ls (source_split (high_source (members i)))
      (source_split (high_source (members j))) equiv
  · intro i D d elig min large
    have mem := eligible_models (i:=i) (D:=D) elig
    obtain ⟨t,current⟩ := plan_models mem
    have source : ∃ fee ∈ ys ++ zs, D = fee.model := by
      rcases current with left | right
      · obtain ⟨fee,selected,literal⟩ := Sweep.mem_map_cases left
        exact ⟨fee,List.mem_append_left _ ((ModelList.selected _ _ _).mp selected).1,literal⟩
      · obtain ⟨fee,selected,literal⟩ := Sweep.mem_map_cases right
        exact ⟨fee,List.mem_append_right _ ((ModelList.selected _ _ _).mp selected).1,literal⟩
    obtain ⟨fee,original,literal⟩ := source
    have deg : fee.degree = d := minimum_unique fee.minimum (literal ▸ min)
    let ix : Fin (ModelList.plan ys zs K).length := ⟨i,Catalogue.eligible_lt elig⟩
    have inList : (fee,ix) ∈ chosen := high_mem fee ix original (deg.symm ▸ large)
    obtain ⟨j,e⟩ := List.mem_iff_get.mp inList
    exact ⟨j,congrArg (fun z => z.2.val) e,
      (congrArg (fun z => z.1.model) e).trans literal.symm,
      (congrArg (fun z => z.1.degree) e).trans deg⟩

theorem steps_length_bound (K : Nat) (big : 2 ≤ K) :
    (ModelList.plan ys zs K).length ≤ 30*(DyadicCalendar.ceilLog K)^2 := by
  have p := Nat.mul_le_mul_left 3 (DyadicCalendar.rounds_bound K)
  rw [ModelList.plan_length,Nat.pow_succ,Nat.pow_one]
  have log : 1*DyadicCalendar.ceilLog K ≤ DyadicCalendar.ceilLog K*DyadicCalendar.ceilLog K :=
    Nat.mul_le_mul_right _ (DyadicCalendar.ceilLog_positive big)
  rw [Nat.one_mul] at log
  calc
    3 * DyadicCalendar.rounds K ≤ 3 * (10*DyadicCalendar.ceilLog K) := p
    _ = 30*DyadicCalendar.ceilLog K := (Nat.mul_assoc 3 10 _).symm
    _ ≤ 30*(DyadicCalendar.ceilLog K*DyadicCalendar.ceilLog K) :=
      Nat.mul_le_mul_left 30 log

/-- The first-tag theorem directly from an ordinary `Lists G ys zs`
package. Its complete literal schedule roster is constructed above. -/
theorem complete_from_lists {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {M E : Nat} (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K) (ls : ModelList.Lists G ys zs)
    (big : 2 ≤ K)
    {S : Fin a → Fin n} {xs : List (PositiveWord a)} (sch : Projective.Schreier)
    (input : Series.ProductInput)
    (points : ∀ {b} {O : Fin b → Earlier.Orbit G (ModelList.plan ys zs K)} (y : Fin b),
      ∃ r, ∃ A : Support.Action (O y).P r, Blocks.Transitive A ∧
        Faithful A Whole ∧ 0 < r ∧ r ≤ K*K) :
    ∃ lab, (∀ i D, 0 < lab i D) ∧ (∀ i D, ¬2 ∣ lab i D) ∧
      ∃ b, ∃ O : Fin b → Earlier.Orbit G (ModelList.plan ys zs K),
        Catalogue.Ready lab O ∧ ∀ y, ∃ D E F,
          Earlier.Tags (DyadicCalendar.ceilLog K) S O xs D E F ∧
          (∀ x, ¬2 ∣ (O x).ell) ∧
          D y ≤ 2^(DyadicCalendar.ceilLog (K^
            (10*TypePrimes.primeExponent (broadJobExponent K M)))) := by
  let steps := ModelList.plan ys zs K
  let L := DyadicCalendar.ceilLog K
  obtain ⟨size,fees,level,bounded,source,large,unique,covered⟩ :=
    Roster.roster (K:=K) ls L
  have count : steps.length ≤ 30*L^2 := steps_length_bound K big
  have complete : ∀ i D d, OrbitPull.Eligible steps i D →
      Series.Minimum D.group d → L < d →
      ∃ j, level j = i ∧ Equivalent D (fees j).model ∧ (fees j).degree = d := by
    intro i D d elig min lt
    obtain ⟨j,lev,model,deg⟩ := covered i D d elig min lt
    refine ⟨j,lev,?_,deg⟩
    rw [model]
    exact Equivalent.refl _
  exact FirstTag.complete_first_tag classify degree fees level bounded unique
    large count complete sch input points

end Roster
end SWP.FirstTag
