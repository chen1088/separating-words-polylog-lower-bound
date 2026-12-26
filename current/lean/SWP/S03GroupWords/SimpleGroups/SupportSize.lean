import SWP.S03GroupWords.Permutations.Restrictions
import SWP.S03GroupWords.SimpleGroups.ThreeCycles

/-! # Even permutations supported on a subset -/

namespace SWP.Extract

open SWP.PositiveWalk SWP.Counting SWP.Pure
open SWP.Support (Action)
open SWP.Label (order)
variable {n m d r k j : Nat} {G : FinGroup n} {A : Action G d} {Q : Fin n → Prop}
  {U : Fin d → Prop} {x y g : Fin n} {a b c i : Fin d}

section

def Drop (U : Fin d → Prop) (a i : Fin d) := U i ∧ i ≠ a

instance dropDec (U : Fin d → Prop) [DecidablePred U] (a) : DecidablePred (Drop U a) :=
  fun i => inferInstanceAs (Decidable (U i ∧ i ≠ a))

variable [DecidablePred U]

theorem drop_count (ha : U a) : coreCard (Drop U a) + 1 = coreCard U := by
  have cnt := card_split (P:=U) (Q:=fun i => i = a) (fun i h => h.symm ▸ ha)
  rw [card_single a (fun i => Iff.rfl),Nat.add_comm] at cnt
  exact cnt

theorem drop_le (U : Fin d → Prop) [DecidablePred U] (a) :
    coreCard U ≤ coreCard (Drop U a) + 1 := by
  by_cases h : U a
  · exact Nat.le_of_eq (drop_count h).symm
  · exact Nat.le_succ_of_le (card_mono (fun i hi => ⟨hi,fun eq => h (eq ▸ hi)⟩))

theorem third (size : 3 ≤ coreCard U) (a b : Fin d) : ∃ c, U c ∧ c ≠ a ∧ c ≠ b := by
  have h := Nat.le_trans size (drop_le U a)
  have k := Nat.le_trans (Nat.le_of_succ_le_succ h) (drop_le (Drop U a) b)
  obtain ⟨c,⟨hc,ca⟩,cb⟩ := card_witness (P:=Drop (Drop U a) b) (Nat.le_of_succ_le_succ k)
  exact ⟨c,hc,ca,cb⟩

theorem inside_group (A : Action G d) (U : Fin d → Prop) : FiniteSubgroup G (Inside A U) := by
  refine ⟨fun i ne => (ne (A.one i)).elim,?_,?_⟩
  · intro x y hx hy i mv
    by_cases e : A.act y i = i
    · exact hx i (fun f => mv (by rw [A.mul,e,f]))
    exact hy i e
  · intro x hx i mv
    exact hx i (fun e => mv (A.inj x _ _ ((A.redo x i).trans e.symm)))

omit [DecidablePred U] in
theorem triple_inside (ha : U a) (hb : U b) (hc : U c)
    (act : ∀ i, A.act g i = cycle a b c i) : Inside A U g := by
  intro i ne
  by_cases l : i = a
  · rwa [l]
  by_cases m : i = b
  · rwa [m]
  by_cases r : i = c
  · rwa [r]
  exact (ne ((act i).trans (cycle_fixed l m r))).elim

theorem inside_transitive (alt : Alternating A) (size : 3 ≤ coreCard U) (ha : U a) (hb : U b) :
    Orbit A (Inside A U) a b := by
  by_cases e : a = b
  · rw [e]; exact orbit_self A (inside_group A U) _
  obtain ⟨c,hc,ca,cb⟩ := third size a b
  have t : Triple a b c := ⟨e,ca.symm,cb.symm⟩
  obtain ⟨g,act⟩ := alt.full _ (cycle_even t)
  exact ⟨g,triple_inside ha hb hc act,(act a).trans (cycle_a t)⟩

theorem inside_lower (alt : Alternating A) (U : Fin d → Prop) [DecidablePred U] :
    order (coreCard U) ≤ coreCard (Inside A U) := by
  suffices aux : ∀ j (P : Fin d → Prop) [DecidablePred P], coreCard P = j →
      order j ≤ coreCard (Inside A P) from aux _ U rfl
  intro j
  induction j with
  | zero => exact fun P _ _ => card_pos (P:=Inside A P) (inside_group A P).1
  | succ j ih =>
    intro P inst cnt
    rcases Nat.lt_or_ge j 2 with small | large
    · rw [order,ite_eq_left (show j + 1 ≤ 2 from small)]
      exact card_pos (P:=Inside A P) (inside_group A P).1
    obtain ⟨a,ha⟩ := card_witness (P:=P) (by rw [cnt]; exact Nat.succ_pos _)
    have c := Nat.succ.inj ((drop_count ha).trans cnt)
    have st : coreCard (Inside A (Drop P a)) ≤ coreCard (Stab A (Inside A P) a) := by
      apply card_mono
      intro g hg
      exact ⟨fun i ne => (hg i ne).1,hg.fix (fun h => h.2 rfl)⟩
    have full := card_mono (P:=P) (Q:=Orbit A (Inside A P) a)
      (fun _ hi => inside_transitive alt (by rw [cnt]; exact Nat.succ_le_succ large) ha hi)
    rw [Label.order_step large,orbit_stabilizer A (inside_group A P) a]
    exact Nat.mul_le_mul (Nat.le_trans (ih _ c) st) (Nat.le_trans (Nat.le_of_eq cnt.symm) full)

end

section

set_option genInjectivity false in
structure Cell (d : Nat) where
  has : Fin d → Prop
  dec : DecidablePred has

attribute [instance] Cell.dec

def Cell.size (P : Cell d) := coreCard P.has

end

end SWP.Extract

namespace SWP.Extract

open SWP.PositiveWalk SWP.Counting SWP.Pure
open SWP.Support (Action)
open SWP.Label (order)
variable {n d j : Nat} {G : FinGroup n} {A : Action G d} {Q : Fin n → Prop} {U : Fin d → Prop}
  {a i : Fin d}

section

variable [DecidablePred U]

theorem outside (lt : coreCard U < d) : ∃ i, ¬U i := by
  rcases casesOf (fun i => ¬U i) with yes | no
  · exact yes
  exact (Nat.ne_of_lt lt (card_full (P:=U) (fun i =>
    (Decidable.em _).elim id (fun ne => (no i ne).elim)))).elim

theorem add_count (ha : ¬U a) : coreCard (fun i => U i ∨ i = a) = coreCard U + 1 := by
  have step := card_split (P:=fun i => U i ∨ i = a) (Q:=U) (fun _ h => .inl h)
  have e := card_single (P:=fun i => (U i ∨ i = a) ∧ ¬U i) a
    (fun _ => ⟨fun h => h.1.resolve_left h.2,fun e => ⟨.inr e,e.symm ▸ ha⟩⟩)
  rw [e] at step
  exact step.symm

theorem inside_order (ord : n = order d) (alt : Alternating A) (le : 2 ≤ coreCard U) :
    coreCard (Inside A U) = order (coreCard U) := by
  apply Nat.le_antisymm _ (inside_lower alt U)
  obtain ⟨j,h⟩ := SWP.gap (coreCard_le_n U)
  induction j generalizing U with
  | zero =>
    have eq : coreCard U = d := h
    rw [eq,← ord]
    exact coreCard_le_n _
  | succ j ih =>
    have lt : coreCard U < d := by
      apply Nat.lt_of_lt_of_le _ (Nat.le_of_eq h)
      rw [Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    obtain ⟨a,ha⟩ := outside lt
    let V := fun i => U i ∨ i = a
    have va : V a := .inr rfl
    have count : coreCard V = coreCard U + 1 := add_count ha
    have hd : 3 ≤ coreCard V := by rw [count]; exact Nat.succ_le_succ le
    have eq : coreCard V + j = d := by rw [count,Nat.succ_add,← Nat.add_succ,h]
    have bound := ih (U:=V) (Nat.le_of_succ_le hd) eq
    have st : coreCard (Inside A U) ≤ coreCard (Stab A (Inside A V) a) :=
      card_mono (fun _ hg => ⟨fun i mv => .inl (hg i mv),hg.fix ha⟩)
    have act : coreCard V ≤ coreCard (Orbit A (Inside A V) a) :=
      card_mono (fun _ hi => inside_transitive alt hd va hi)
    rw [orbit_stabilizer A (inside_group A V) a,count,Label.order_step le] at bound
    rw [count] at act
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul st act) bound) (Nat.succ_pos _)

end

end SWP.Extract

namespace SWP.Motion

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.Extract (Inside)
open SWP.Label (order)
variable {n m d b s a c : Nat} {G : FinGroup n} {J : FinGroup m} {ρ : Fin n → Fin m}
  {A : Action G d} {z : Fin d} {i : Fin s} {t : Fin s → Nat} {P : Fin n → Nat → Prop}

section

open SWP.Extract (Drop inside_group drop_count third triple_inside)
open SWP.Pure (Triple cycle_even cycle_a)

/-- The index argument needs containment, with no faithfulness assumption
on the ambient group. -/
theorem inside_lower (alt : Natural.Contains A) (Y : Fin d → Prop) [DecidablePred Y] :
    order (coreCard Y) ≤ coreCard (Inside A Y) := by
  suffices aux : ∀ j (P : Fin d → Prop) [DecidablePred P], coreCard P = j →
      order j ≤ coreCard (Inside A P) from aux _ Y rfl
  intro j
  induction j with
  | zero => exact fun P _ _ => card_pos (P:=Inside A P) (inside_group A P).1
  | succ j ih =>
    intro P inst cnt
    rcases Nat.lt_or_ge j 2 with small | large
    · rw [order,ite_eq_left (show j + 1 ≤ 2 from small)]
      exact card_pos (P:=Inside A P) (inside_group A P).1
    obtain ⟨a,ha⟩ := card_witness (P:=P) (by rw [cnt]; exact Nat.succ_pos _)
    have eq := Nat.succ.inj ((drop_count ha).trans cnt)
    have st : coreCard (Inside A (Drop P a)) ≤ coreCard (Stab A (Inside A P) a) :=
      card_mono (fun _ hg => ⟨fun i ne => (hg i ne).1,hg.fix (fun h => h.2 rfl)⟩)
    have orb : coreCard P ≤ coreCard (Orbit A (Inside A P) a) := by
      apply card_mono
      intro b hb
      by_cases e : a = b
      · rw [e]; exact orbit_self A (inside_group A P) _
      obtain ⟨c,hc,ca,cb⟩ := third (U:=P) (by rw [cnt]; exact Nat.succ_le_succ large) a b
      have t : Triple a b c := ⟨e,ca.symm,cb.symm⟩
      obtain ⟨g,act⟩ := alt _ (cycle_even t)
      exact ⟨g,triple_inside ha hb hc act,(act a).trans (cycle_a t)⟩
    rw [Label.order_step large,orbit_stabilizer A (inside_group A P) a]
    exact Nat.mul_le_mul (Nat.le_trans (ih _ eq) st) (Nat.le_trans (Nat.le_of_eq cnt.symm) orb)

end

end SWP.Motion
