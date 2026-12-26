import SWP.S08OrbitComparisons.Root.Letters
import SWP.S06FactorActions.Models.GlobalFrame

/-! # Root input modules: catalogue, keys, weights, runs and point data

This module collects actual data already constructed by the ordinary
model-list and tag theorems.  It is the input layer for the three period
programs, not an assumption that those programs exist.
-/
namespace SWP.RootInputs

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitBudget (Fee)
open SWP.Earlier (Orbit)
open SWP.ModelList (Lists)

variable {n K : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}

/-- The faithful transitive point actions are reconstructed from each
literal orbit rather than supplied as a bespoke roster premise. -/
theorem point_actions {steps : List Step} {num : Nat}
    {O : Fin num → Orbit G steps} {lab : Nat → Model → Nat}
    (j : Reduce.Separating G gen K) (valid : ∀ x, Catalogue.Valid lab (O x))
    (x : Fin num) :
    ∃ r, ∃ A : Support.Action (O x).P r, Blocks.Transitive A ∧
      Faithful A CosetWords.Whole ∧ 0 < r ∧ r ≤ K*K := by
  obtain ⟨A,law,trans,faith⟩ := OrbitPoint.induced (O x).node
  exact ⟨_,A,trans,faith,
    OrbitPoint.positive (valid x),
    Nat.le_trans (OrbitPoint.count j (valid x)) (Nat.le_of_eq (Nat.pow_two _))⟩

/-- A common finite run grid, selected before the root catalogue. -/
theorem run_grid (R₁ R₂ : Nat) :
    ∃ P Q : Fin (R₁^8*R₂^8) → Nat, TwoLeaves.Runs R₁ R₂ P Q :=
  TwoLeaves.grid R₁ R₂

/-- The record readers and earlier setups use exactly the literal catalogue,
not assertions on equivalent but unidentified models. -/
theorem records_and_setups {steps : List Step} {num : Nat}
    {O : Fin num → Orbit G steps} {lab : Nat → Model → Nat}
    (j : Reduce.Separating G gen K) (ready : Catalogue.Ready lab O)
    (out : Split.OuterInput) :
    (∃ pt : ∀ y, RecordRead.Point (O y) K,
      ∀ y, OrbitPoint.Matches (O y) (pt y)) ∧
      ∀ y, Earlier.Setup K (O y) :=
  ⟨OrbitPoint.records j ready,OrbitPoint.all_setups j ready out⟩

/-- The completed 7.2 construction exposes its actual globally coherent
prime labels, with the explicit integer-dyadic exponent required by the
schedule inversion package. -/
theorem labelled_catalogue {F : Degree.Family} {N E D : Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (ls : Lists G ys zs) (big : 2 ≤ K) :
    ∃ lab : Nat → Model → Nat,
      FirstTag.PrimeLabels lab (ModelList.plan ys zs K) (DyadicCalendar.ceilLog K)
        (TypePrimes.primeExponent (FirstTag.broadJobExponent D N)) ∧
      (∀ i D, 0 < lab i D) ∧ (∀ i D, ¬2 ∣ lab i D) ∧
      ∃ num : Nat, ∃ O : Fin num → Orbit G (ModelList.plan ys zs K),
        Catalogue.Ready lab O := by
  obtain ⟨size,fees,level,bounded,source,large,unique,covered⟩ :=
    FirstTag.Roster.roster (K:=K) ls (DyadicCalendar.ceilLog K)
  have count : (ModelList.plan ys zs K).length ≤ 30*(DyadicCalendar.ceilLog K)^2 :=
    FirstTag.Roster.steps_length_bound K big
  have complete : ∀ i D d, OrbitPull.Eligible (ModelList.plan ys zs K) i D →
      Series.Minimum D.group d → DyadicCalendar.ceilLog K < d →
      ∃ k, level k = i ∧ ModelList.Equivalent D (fees k).model ∧ (fees k).degree = d := by
    intro i D d elig min lt
    obtain ⟨k,lev,model,deg⟩ := covered i D d elig min lt
    refine ⟨k,lev,?_,deg⟩
    rw [model]
    exact ModelList.Equivalent.refl _
  obtain ⟨lab,good,pl⟩ := FirstTag.prime_labels_exist classify degree
    fees level bounded unique large count complete
  obtain ⟨num,O,ready⟩ := Catalogue.enumerate G (ModelList.plan ys zs K) lab
  exact ⟨lab,pl,(fun i D => (good i D).1),(fun i D => (good i D).2),num,O,ready⟩

end SWP.RootInputs
