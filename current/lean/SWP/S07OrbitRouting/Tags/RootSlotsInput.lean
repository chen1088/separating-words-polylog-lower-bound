import SWP.S07OrbitRouting.Tags.FirstTagGlobal

/-! # Schedule-level type-prime items for the global earlier-run programs

Each item retains a literal fee and its actual coherent type prime. The
indexed forms below retain the schedule level as well, which is essential
when proving that a multi-level list of first/second-family slots satisfies
`Earlier.Assigned`.
-/

namespace SWP.Earlier
namespace RootSlots

open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.FirstTag (PrimeLabels)
open SWP.OrbitBudget (Fee)
open SWP.OrbitPull (Eligible)

variable {steps : List Step} {lab : Nat → Model → Nat} {L C : Nat}

/-- Literal fee/type-prime items at a single schedule level. -/
def items (lab : Nat → Model → Nat) (i : Nat) (xs : List Fee) : List Item :=
  xs.map (fun fee => (fee,lab i fee.model))

theorem mem_items {i : Nat} {xs : List Fee} {v : Fee} {p : Nat}
    (mem : (v,p) ∈ (items (fun i D => lab i D) i xs)) : v ∈ xs ∧ p = lab i v.model := by
  obtain ⟨fee,source,eq⟩ := Sweep.mem_map_cases mem
  cases eq
  exact ⟨source,rfl⟩

theorem primes_at {i : Nat} {xs : List Fee}
    (eligible : ∀ fee ∈ xs, Eligible steps i fee.model)
    (labels : PrimeLabels lab steps L C) :
    Earlier.Primes L (items lab i xs) := by
  intro v p mem large
  obtain ⟨source,prime⟩ := mem_items (lab:=lab) (i:=i) mem
  rw [prime]
  have bounds := labels.1 i v.model v.degree (eligible v source) v.minimum large
  exact ⟨bounds.1,bounds.2.1⟩

/-- Every selected item still has its original literal fee, high minimum
degree, coherent prime and run divisibility. -/
theorem picked_fee {i : Nat} {xs : List Fee} {p : Nat}
    (mem : p ∈ picked L M (items lab i xs)) :
    ∃ fee ∈ xs, L < fee.degree ∧ p = lab i fee.model ∧ p ∣ M := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [items,List.map_cons,picked] at mem
    by_cases take : L < x.degree ∧ Periods.divides (lab i x.model) M = true
    · rw [ite_eq_left take] at mem
      cases mem with
      | head =>
        exact ⟨x,List.Mem.head xs,take.1,rfl,(Periods.divides_iff _ _).mp take.2⟩
      | tail _ mem =>
        obtain ⟨fee,source,large,prime,dvd⟩ := ih mem
        exact ⟨fee,List.Mem.tail x source,large,prime,dvd⟩
    · rw [ite_eq_right take] at mem
      obtain ⟨fee,source,large,prime,dvd⟩ := ih mem
      exact ⟨fee,List.Mem.tail x source,large,prime,dvd⟩

inductive Mode where
  | derived
  | alt
  | second

set_option genInjectivity false in
/-- An indexed slot records its literal source and its slot kind. The
primes themselves are added only after forgetting the metadata. -/
structure IndexedSlot where
  level : Nat
  mode : Mode
  source : List Fee

def materialize (lab : Nat → Model → Nat) (edge : IndexedSlot) : Slot :=
  match edge.mode with
  | .derived => .derived
  | .alt => .alt (items lab edge.level edge.source)
  | .second => .second (items lab edge.level edge.source)

/-- The original list of slots is recovered by forgetting the index. -/
def forget (lab : Nat → Model → Nat) : List IndexedSlot → List Slot
  | [] => []
  | edge :: rest => materialize lab edge :: forget lab rest

theorem assigned_indexed (labels : PrimeLabels lab steps L C) :
    ∀ (edges : List IndexedSlot),
      (∀ edge ∈ edges, ∀ fee ∈ edge.source,
        Eligible steps edge.level fee.model) →
      Assigned L (forget lab edges) := by
  intro edges
  induction edges with
  | nil => intro _; trivial
  | cons edge edges ih =>
    intro good
    have tail := (ih (fun other mem => good other (List.Mem.tail edge mem)) : Assigned L (forget lab edges))
    change Assigned L (materialize lab edge :: forget lab edges)
    cases edge with
    | mk level mode source =>
      cases mode with
      | derived => exact tail
      | alt =>
        exact ⟨primes_at (i:=level) (good ⟨level,Mode.alt,source⟩ (List.Mem.head edges)) labels,tail⟩
      | second =>
        exact ⟨primes_at (i:=level) (good ⟨level,Mode.second,source⟩ (List.Mem.head edges)) labels,tail⟩

end RootSlots
end SWP.Earlier
