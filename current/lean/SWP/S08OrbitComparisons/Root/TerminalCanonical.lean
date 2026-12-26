import SWP.S08OrbitComparisons.Root.IdleLevel

/-! # Canonical terminal representations from covered quotient maps

An order reader may choose an isomorphism to another model.  A second read,
together with the circuit's canonicity theorem, normalizes that choice to the
identity on the selected model.  This file keeps that construction explicit:
no preferred ambient representation is identified with the canonical one.
-/
noncomputable section

namespace SWP.RootTerminal

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.LevelNames (reading)
open SWP.Readout (Covers)

variable {n b c a Q : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {ord : Fin c → Nat} {models : ∀ j, FinGroup (ord j)} {Z : Fin a → SignedWord b}
  {C : Readout.Circuit a c Q}

/-- Valid terminal maps are precisely the bounded, covered representations
whose circuit label on their own model is the identity. -/
def Tests (C : Readout.Circuit a c Q) (models : ∀ j, FinGroup (ord j))
    (Z : Fin a → SignedWord b) (H : Fin n → Prop) (j : Fin c)
    (π : Fin n → Fin (ord j)) : Prop :=
  Onto G H (models j) π ∧ Covers (reading G S π Z) ∧
    C.Labels models (models j) (reading G S π Z) j id

/-- Compose an onto map from a level with a model isomorphism. -/
theorem onto_iso {m l : Nat} {T : FinGroup m} {F : FinGroup l}
    {π : Fin n → Fin m} {ρ : Fin m → Fin l}
    (onto : Onto G H T π) (iso : Readout.Iso T F ρ) :
    Onto G H F (fun x => ρ (π x)) := by
  constructor
  · intro x y hx hy
    rw [onto.mul x y hx hy, iso.1.map_mul]
  · intro z
    obtain ⟨y, rfl⟩ := iso.1.onto z
    obtain ⟨x, hx, rfl⟩ := onto.surj y
    exact ⟨x, hx, rfl⟩

/-- Compose a quotient isomorphism with a model isomorphism. -/
theorem iso_iso {m l d : Nat} {T : FinGroup m} {F : FinGroup l}
    {D : FinGroup d} {f : Fin d → Fin m} {ρ : Fin m → Fin l}
    (left : Readout.Iso D T f) (right : Readout.Iso T F ρ) :
    Readout.Iso D F (fun z => ρ (f z)) := by
  constructor
  · constructor
    · intro x y
      exact congrArg ρ (left.1.map_mul x y) |>.trans (right.1.map_mul (f x) (f y))
    · intro z
      obtain ⟨y, rfl⟩ := right.1.onto z
      obtain ⟨x, rfl⟩ := left.1.onto y
      exact ⟨x, rfl⟩
  · intro x y eq
    exact left.2 x y (right.2 (f x) (f y) eq)

/-- Reading after composing with an isomorphism still covers the target. -/
theorem covered_iso {m l : Nat} {T : FinGroup m} {F : FinGroup l}
    {π : Fin n → Fin m} {ρ : Fin m → Fin l}
    (cover : Covers (reading G S π Z)) (iso : Readout.Iso T F ρ) :
    Covers (fun i => ρ (reading G S π Z i)) := by
  intro z
  obtain ⟨y, rfl⟩ := iso.1.onto z
  obtain ⟨i, hi⟩ := cover y
  exact ⟨i, congrArg ρ hi⟩

/-- The zero-alternative plan for an arbitrary finite model family. -/
def empty_plan (ord : Fin c → Nat) (H : Fin n → Prop) (t h : Nat) :
    LeafWords.Alternatives G S H ord 0 t h where
  index := Fin.elim0
  cond := Fin.elim0
  target := fun i => Fin.elim0 i
  height := fun i => Fin.elim0 i
  valid := fun i => Fin.elim0 i

end SWP.RootTerminal
