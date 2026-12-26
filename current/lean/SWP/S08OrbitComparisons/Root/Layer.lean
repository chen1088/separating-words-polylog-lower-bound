import SWP.S08OrbitComparisons.Root.Locate

/-! # One system of coordinates for relations and terminal words

Every simple model is taken directly from the schedule. Each map to a
listed model can be relabelled by an isomorphism to be a valid map.
The reader and the name source agree on these same maps.
-/
namespace SWP.RootLevel

open SWP.PositiveWalk SWP.Counting
open SWP.LevelNames (Short reading)
open SWP.Schedule (Step Model term)
open SWP.Readout (Iso)
open SWP.Support (Action)
open SWP.RootRelations (Context)
open SWP.OrbitBudget (entry)

variable {n b a Q L i : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {steps : List Step} {mods : List Model}

abbrev group (ms : List Model) (j : Fin ms.length) := (ms.get j).group
abbrev Tests (n : Nat) (ms : List Model) :=
  ∀ j, (Fin n → Fin (ms.get j).size) → Prop

structure Chart (G : FinGroup n) (H : Fin n → Prop) (ms : List Model) where
  valid : Tests n ms
  onto : ∀ j π, valid j π → Onto G H (group ms j) π
  full : ∀ j π, Onto G H (group ms j) π →
    ∃ k f, Iso (group ms j) (group ms k) f ∧ valid k (fun x => f (π x))

namespace Chart

variable (c : Chart G H mods)

theorem normalize (E : Model) (mem : E ∈ mods) (π) (ep : Onto G H E.group π) :
    ∃ k f, Iso E.group (group mods k) f ∧ c.valid k (fun x => f (π x)) := by
  obtain ⟨j,rfl⟩ := List.get_of_mem mem
  exact c.full j π ep

theorem covers (E : Model) (mem : E ∈ mods) (π) (ep : Onto G H E.group π) :
    ∃ k ρ, c.valid k ρ ∧ ∀ z, H z → (ρ z = (group mods k).one ↔ π z = E.group.one) := by
  obtain ⟨j,f,iso,ok⟩ := c.normalize _ mem π ep
  exact ⟨_,_,ok,fun _ _ => kernel iso _⟩

def context (sub : FiniteSubgroup G H) (S : Fin b → Fin n) : Context :=
  ⟨n,G,H,sub,b,S,mods,mods.length,mods.get,List.get_mem mods,c.valid,c.onto,c.covers⟩

def frames (u : Chart G (term G steps i) mods)
    (stage : entry steps i = some (.simple mods)) : RecordRead.Frames G steps i where
  count := mods.length
  model := mods.get
  eligible := fun j => ⟨mods,stage,List.get_mem mods j⟩
  valid := u.valid
  onto := u.onto
  covers := by
    rintro E ⟨ms,v,mem⟩ π ep
    have eq := Option.some.inj (v.symm.trans stage)
    cases eq
    exact u.covers E mem π ep

end Chart

def nameCost := Naming.orderExp 8 + Naming.naturalExp 72 + 14

def NTests (C : Points.Circuit a Q) (Z : Fin a → SignedWord b) (G : FinGroup n)
    (S : Fin b → Fin n) (H : Fin n → Prop) (ms : List Model) {d : Fin ms.length → Nat}
    (act : ∀ j, Action (group ms j) (d j)) : Tests n ms :=
  fun j π => Onto G H (group ms j) π ∧ Error.Covers (act j) (reading G S π Z) ∧
    C.Labels (reading G S π Z) (act j)

/-- The two possible decoders retain their depth and their evaluated labels. -/
inductive Coding (G : FinGroup n) (S : Fin b → Fin n) (ms : List Model)
    (V : Tests n ms) (Z : Fin a → SignedWord b) (Q : Nat) : Prop where
  | order (C : Readout.Circuit a ms.length Q) (small : C.Small (orderDepth Q 8))
      (models : Readout.Models (group ms) Q)
      (supply : LevelNames.OrderSupply a 8 C (group ms))
      (ok : ∀ j π, V j π → Readout.Covers (reading G S π Z) ∧
        C.Labels (group ms) (group ms j) (reading G S π Z) j id)
  | natural (C : Points.Circuit a Q) (small : C.Small (naturalDepth Q 72))
      (supply : LevelNames.NaturalSupply a 72 C)
      (d : Fin ms.length → Nat) (act : ∀ j, Action (group ms j) (d j))
      (alt : ∀ j, Pure.Alternating (act j)) (low : ∀ j, 10 ≤ d j)
      (le : ∀ j, d j ≤ Q) (distinct : ∀ j k, d j = d k → j = k)
      (ok : ∀ j π, V j π → Error.Covers (act j) (reading G S π Z) ∧
        C.Labels (reading G S π Z) (act j))

set_option genInjectivity false in
structure Layer (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (ms : List Model) (Q L : Nat) where
  chart : Chart G H ms
  few : ms.length ≤ Q
  degree : ∀ j, ∃ d, Section.Degree (group ms j) d ∧ d ≤ Q
  a : Nat
  Z : Fin a → SignedWord b
  count : a ≤ Q^72
  short : ∀ i, Short G S H (Q^14*L) (Z i)
  coding : Coding G S ms chart.valid Z Q

end SWP.RootLevel
