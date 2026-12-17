import DFA.FrequencyGain

/-!
# Constructing the sequence of alphabets

All effects refer to the same pair of binary variables, even though
each application of normal replacement changes the available alphabet.
-/
namespace DFA.Revision
noncomputable section
open Classical Assembly Descent Finset

variable {r t n i j c : ℕ}

def orderCap (t : ℕ) := 2*t*deep t

lemma Settings.config (h : Settings r t) (out : OuterBound) :
    Deep.Config (deep t) (periodLog r) (orderCap t) ∧
    orderCap t*orderCap t≤periodLog r+1 := by
  have d : deep t≤orderCap t := Nat.le_mul_of_pos_left _ (by have := h.pos; omega)
  have u : orderCap t ≤ 2^(4*t) := by
    rw [show 4*t=2*t+2*t by ring,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have f : orderCap t*orderCap t ≤ r+1 :=
    (Nat.mul_le_mul u u).trans ((pow_add 2 _ _).symm.le.trans
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans h.space))
  have a : t ≤ r+1 := h.room
  have z : r+1≤periodLog r := by have := h.large; unfold periodLog; omega
  have l : orderCap t≤periodLog r :=
    (Nat.le_mul_of_pos_right _ ((Nat.two_pow_pos _).trans_le d)).trans (f.trans z)
  refine ⟨⟨?_,d.trans l,l,out⟩,f.trans (z.trans (Nat.le_succ _))⟩
  rw [orderCap,pow_mul]
  exact Nat.factorial_le_pow _

def Visits (c r t : ℕ) :=
  ∀ g, Range r g t → ∀ C : State r, Achieve C (c*price r g t) (Pass r g)

structure Prefix (r t j n : ℕ) (A B : Sub r) : Prop extends Basics r t A B where
  visit : ∀ i<n, 2^i ∣ j+1 → Pass r (level t i) A B

theorem through_levels (out : OuterBound) (h : Settings r t)
    (can : Visits c r t) (C : State r) (j : ℕ) (le : n≤lastLevel r t+1) :
    Achieve C (segment c r t j n) (Prefix r t j n) := by
  induction n with
  | zero =>
    obtain ⟨cfg,fit⟩ := h.config out
    rw [segment,range_zero,sum_empty,add_zero]
    exact (begin_epoch cfg fit C).implies fun _ _ _ p => ⟨p,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ i ih =>
    have prev := ih (by omega)
    rw [segment,sum_range_succ,← add_assoc]
    by_cases time : 2^i ∣ j+1
    · rw [if_pos time]
      apply prev.next (can _ (h.range (Nat.le_of_succ_le_succ le)))
      intro A B D old last before visit
      refine ⟨before.toBasics.later last.le,?_⟩
      intro k l hit
      by_cases e : k=i
      · subst k
        exact visit.earlier old last.le
      exact (before.visit k (by omega) hit).later last.le
    rw [if_neg time,add_zero]
    apply prev.implies
    intro A B _ p
    refine ⟨p.toBasics,?_⟩
    intro k l hit
    have e : k≠i := fun e => time (e ▸ hit)
    exact p.visit k (by omega) hit

theorem calendars (out : OuterBound) (h : Settings r t)
    (can : Visits c r t) :
    ∃ W : ℕ → State r, (∀ n, (W n).len≤2^run c r t n) ∧
      ∀ z : Tests r, Schedule r t (fun n => (W n).diff z) := by
  choose next pay effect using fun j (C : State r) => through_levels out h can C j le_rfl
  refine ⟨history r next,?_,?_⟩
  · intro n
    induction n with
    | zero => rw [run,range_zero,sum_empty,pow_zero]; exact le_rfl
    | succ j ih =>
      rw [run,sum_range_succ,pow_add,history]
      exact le_trans (pay _ _) (Nat.mul_le_mul_right _ ih)
  intro z
  exact ⟨h.large,h.space,fun j => (effect j _ z).1,fun j => (effect j _ z).2.toBasics,
    fun j i hi => (effect j _ z).2.visit i (Nat.lt_succ_of_le ((h.scales i).mpr hi))⟩

theorem law (len : CoarseLength) (out : OuterBound)
    (h : Settings r t) (can : Visits c r t) :
    hS (2^r)≤2^total c r t := by
  obtain ⟨W,bound,ok⟩ := calendars out h can
  let D := W (1+128*r/t)
  have agree (z : Tests r) :
      NormalWords.val z (D.block D.x)=NormalWords.val z (D.block D.y) := by
    have e : D.diff z=⊥ := Schedule.finish len out _ (ok z)
    exact (NormalWords.identical e D.y).symm
  have witness : AtLength (PermutationLaw (2^r)) D.len :=
    ⟨_,_,D.inj.ne D.ne,rfl,D.same D.y,from_fixed _ _ agree⟩
  exact (Nat.find_min' (permutation_exists _) witness).trans (bound _)

end
end DFA.Revision
