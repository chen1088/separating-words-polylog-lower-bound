import SWP.S06FactorActions.Models.ModelListRound

/-! # Compute the least admissible diameter from the distinct representatives -/

namespace SWP.ModelList
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.OrbitBudget (Fee)
variable {a d e j k m n r s u C L Δ : Nat} {G : FinGroup n} {x : Fin n}
variable {xs ys zs : List Fee}

section
variable {S : Fin 2 → Fin n}

def delta : List Fee → Nat
  | [] => 2
  | x::xs => max (CosetWords.diam x.model.group) (delta xs)

theorem delta_iff : delta xs ≤ Δ ↔ Within xs Δ := by
  induction xs with
  | nil => exact ⟨fun h => ⟨h,fun _ m => (List.not_mem_nil m).elim⟩,And.left⟩
  | cons e xs ih =>
    rw [delta]
    constructor
    · intro h
      have a := ih.mp (Nat.le_trans (ControlGate.branches _ _).2 h)
      refine ⟨a.1,?_⟩
      intro u mem
      cases mem with
      | head => exact Nat.le_trans (ControlGate.branches _ _).1 h
      | tail _ m => exact a.2 _ m
    intro h
    exact CosetReader.max_le (h.2 _ (.head _)) (ih.mpr ⟨h.1,fun u m => h.2 u (.tail _ m)⟩)

theorem within_delta (xs : List Fee) : Within xs (delta xs) := delta_iff.mp (Nat.le_refl _)

theorem Lists.least (a : Lists G ys zs) (j : Reduce.Separating G S k) :
    delta ys ≤ Δ ↔ AllTables.Majorant G S k Δ :=
  delta_iff.trans (a.iff j).symm

end

section
open SWP.Reduce (atDegree Jointly)
variable {S : Fin 2 → Fin n}
open SWP.Reduce (bound Supply)
open SWP.Catalogue (Passes)

/-! ## Supply the schedule and transfer the bounded root response -/

def plan (ys zs : List Fee) (k : Nat) :=
  Schedule.rounds (list ys k) (list zs k) (DyadicCalendar.rounds k)

theorem plan_length (ys zs : List Fee) (k) : (plan ys zs k).length = 3*DyadicCalendar.rounds k :=
  Schedule.round_length _ _ _

theorem Lists.supply (a : Lists G ys zs) (C : ∀ d, Table (Fin d) → Prop)
    (h : Passes G (plan ys zs k) S L) : Supply G S C k L :=
  Catalogue.supply_iff.mpr ⟨_,_,a.covered k S C,h⟩

theorem monotone (le : k ≤ Δ) (r C) : bound C r k ≤ bound C r Δ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le C)

/-- The remaining word problem on the scheduled simple steps. The lists
must consist exactly of the actual simple types, each taken once. -/
def Seeds (k r C : Nat) :=
  ∀ {n} {G : FinGroup n} {S}, Jointly G S (atDegree k) →
    ∃ ys zs, Lists G ys zs ∧ Passes G (plan ys zs k) S (bound C r (delta ys))

theorem Seeds.prepared (s : Seeds k r C) : AllTables.Prepared k r C := by
  intro n G S j Δ w
  obtain ⟨ys,zs,a,h⟩ := s j
  exact (a.supply _ h).mono (monotone ((a.least j.separating).mpr w) _ _)

end

end SWP.ModelList
