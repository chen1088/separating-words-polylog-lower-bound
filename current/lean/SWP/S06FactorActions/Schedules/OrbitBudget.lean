import SWP.S06FactorActions.Schedules.OrbitBudgetEvent
import SWP.Foundations.LogLaws

/-! # Charging actual simple projections of scheduled terms -/

namespace SWP.OrbitBudget
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
variable {n m b d s r t l : Nat} {G : FinGroup n} {x h : Fin n}

section
open SWP.Schedule (term Step)

set_option genInjectivity false in
structure Charge where
  level : Nat
  fee : Fee

def entry : List Step → Nat → Option Step
  | [],_ => none
  | a::_,0 => some a
  | _::xs,i+1 => entry xs i

def Occurs (G : FinGroup n) (steps : List Step) (c : Charge) :=
  ∃ l, entry steps c.level = some (Step.simple l) ∧ c.fee.model ∈ l ∧
    ∃ p, Onto G (term G steps c.level) c.fee.model.group p

def Separate (c u : Charge) :=
  c.level ≠ u.level ∨ Different c.fee.model u.fee.model

def event (G : FinGroup n) (steps : List Step) (c : Charge) : Event n :=
  ⟨c.fee,term G steps c.level,term G steps (c.level+1),inferInstance⟩

variable {steps : List Step} {c u : Charge}

theorem take_next {i} {a : Step} (h : entry steps i = some a) :
    steps.take (i+1) = steps.take i ++ [a] := by
  induction steps generalizing i with
  | nil => cases h
  | cons s l ih =>
    cases i with
    | zero =>
      change some s = some a at h
      cases h
      rfl
    | succ i => exact congrArg (List.cons s) (ih (i:=i) h)

theorem earlier (steps : List Step) (le : s ≤ t) (hx : term G steps t x) :
    term G steps s x := by
  suffices aux : ∃ l, steps.take t = steps.take s ++ l by
    obtain ⟨l,e⟩ := aux
    unfold term at hx
    rw [e,Schedule.append] at hx
    exact Schedule.run_sub (Schedule.run_group (whole_subgroup _) _) l _ hx
  clear hx
  induction steps generalizing s t with
  | nil => cases s <;> cases t <;> exact ⟨[],rfl⟩
  | cons a l ih =>
    cases s with
    | zero => exact ⟨_,rfl⟩
    | succ s =>
      cases t with
      | zero => exact (Nat.not_succ_le_zero _ le).elim
      | succ t =>
        obtain ⟨v,e⟩ := ih (Nat.le_of_succ_le_succ le)
        exact ⟨v,congrArg (List.cons a) e⟩

theorem Occurs.valid (h : Occurs G steps c) : NormalEvent G (event G steps c) := by
  obtain ⟨l,m,mem,p,ep⟩ := h
  refine ⟨Schedule.term_normal G _ _,Schedule.term_normal G _ _,
    fun _ hx => earlier steps (Nat.le_succ c.level) hx,p,ep,?_⟩
  intro x hx
  change Schedule.run G Whole (steps.take (c.level+1)) x at hx
  rw [take_next m,Schedule.append] at hx
  change Schedule.Simple G (term G steps c.level) l x at hx
  exact hx.2 _ mem p ep

theorem Separate.apart (h : Separate c u) (G : FinGroup n) (steps) :
    Apart (event G steps c) (event G steps u) := by
  rcases h with ne|diff
  · rcases Nat.lt_trichotomy c.level u.level with a|b|d
    · exact .inr (.inr (fun _ hx => earlier steps a hx))
    · exact (ne b).elim
    exact .inr (.inl (fun _ hx => earlier steps d hx))
  exact .inl diff

end

section
open SWP.Schedule (Step)
variable {U : Action G r} {steps : List Step} {cs : List Charge}

/-! ## Lemma 6.4, cost of repeated types -/

def product : List Charge → Nat
  | [] => 1
  | c::cs => c.fee.degree * product cs

theorem mass_eq (G : FinGroup n) (steps) (cs : List Charge) :
    mass (cs.map (event G steps)) = product cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (Nat.mul c.fee.degree) ih

theorem cost (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (pos : 0 < r) (valid : ∀ c ∈ cs, Occurs G steps c)
    (rel : cs.Pairwise Separate) : product cs ≤ r^5 := by
  rw [← mass_eq G steps]
  apply normal_bound input tr faith pos
  · intro e mem
    obtain ⟨c,hc,rfl⟩ := Sweep.mem_map_cases mem
    exact (valid c hc).valid
  clear valid
  induction rel with
  | nil => exact .nil
  | cons off _ ih =>
    refine .cons ?_ ih
    intro e mem
    obtain ⟨c,hc,rfl⟩ := Sweep.mem_map_cases mem
    exact (off c hc).apart _ _

variable {W : Type} [Zero W] [One W] [Add W] [LE W] {lg : Nat → W}

def sum (lg : Nat → W) : List Charge → W
  | [] => 0
  | c::cs => lg c.fee.degree + sum lg cs

theorem positive (cs : List Charge) : 0 < product cs := by
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih => exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) c.fee.minimum.1.1) ih

theorem log_product (laws : Label.LogLaws lg) (cs : List Charge) :
    lg (product cs) = sum lg cs := by
  induction cs with
  | nil => exact laws.one
  | cons c cs ih =>
    rw [product,sum,laws.mul (Nat.lt_of_lt_of_le (by decide) c.fee.minimum.1.1) (positive cs),ih]

/-- Any list of actual projections with at most one representative
per level and isomorphism class. The same type may recur at any
number of different levels. -/
theorem budget (laws : Label.LogLaws lg) (input : Series.ProductInput)
    (tr : Blocks.Transitive U) (faith : Faithful U Whole) (pos : 0 < r)
    (valid : ∀ c ∈ cs, Occurs G steps c) (rel : cs.Pairwise Separate) :
    sum lg cs ≤ Label.scale 5 (lg r) := by
  have le := laws.mono (positive cs) (cost input tr faith pos valid rel)
  rwa [log_product laws,laws.pow pos] at le

end

end SWP.OrbitBudget
