import SWP.S04Periods.RepeatedTests

/-! # Period trees and paths with exceptions -/

namespace SWP.Periods
open SWP.Sampling

section
variable {R E m n h D : Nat} {xs : Node} {u : Test} {p q : Pair}

set_option genInjectivity false in
inductive Tree where
  | leaf (D : Nat)
  | fork (u : Test) (S T : Tree)

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .fork _ S T => max S.depth T.depth + 1

/-- Even unreachable leaves must have valid labels. -/
def Tree.WellFormed (R : Nat) : Tree → Prop
  | .leaf D => 0 < D ∧ D ≤ R^8
  | .fork u S T => u.Legal R ∧ S.WellFormed R ∧ T.WellFormed R

/-- On either branch a drop can replace the current period by any positive
divisor, including the original period, spending exactly one exception. -/
def Step (u : Test) (b : Bool) (p q : Pair) : Prop :=
  (q = p ∧ u.answer p.1 = b) ∨ Drop p q

inductive EndsAt : Tree → Pair → Pair → Nat → Prop where
  | here {D : Nat} {p : Pair} : EndsAt (.leaf D) p p D
  | left {u : Test} {S T : Tree} {p r q : Pair} {D : Nat} :
      Step u false p r → EndsAt S r q D → EndsAt (.fork u S T) p q D
  | right {u : Test} {S T : Tree} {p r q : Pair} {D : Nat} :
      Step u true p r → EndsAt T r q D → EndsAt (.fork u S T) p q D

def PeriodTree (R E : Nat) (tr : Tree) : Prop :=
  tr.WellFormed R ∧ ∀ h, Admissible R h → ∀ q D, EndsAt tr (h,E) q D → q.1 ∣ D

/-- The certificate uses the exact reachable node after each split. -/
def Certified (R : Nat) : Node → Tree → Prop
  | xs, .leaf D => GoodLabel R D xs
  | xs, .fork u S T => u.Legal R ∧ Certified R (child u.answer false xs) S ∧
      Certified R (child u.answer true xs) T

theorem Certified.formed {tr : Tree} (c : Certified R xs tr) : tr.WellFormed R := by
  induction tr generalizing xs with
  | leaf D => exact ⟨c.1,c.2.1⟩
  | fork u S T ihS ihT => exact ⟨c.1,ihS c.2.1,ihT c.2.2⟩

theorem step_child {b : Bool} (v : Valid R E xs) (hp : p ∈ xs) (step : Step u b p q) :
    q ∈ child u.answer b xs := by
  apply (child_mem v).mpr
  rcases step with ⟨e,he⟩ | hd
  · subst q; exact Or.inl ⟨hp,he⟩
  · exact Or.inr ⟨p,hp,hd⟩

theorem Certified.sound {tr : Tree} (c : Certified R xs tr) (v : Valid R E xs)
    (hp : p ∈ xs) (path : EndsAt tr p q D) : q.1 ∣ D := by
  induction path generalizing xs with
  | here => exact c.2.2 _ hp
  | left step _ ih => exact ih c.2.1 (child_valid v _ _) (step_child v hp step)
  | right step _ ih => exact ih c.2.2 (child_valid v _ _) (step_child v hp step)

def Completion (R n m : Nat) (xs : Node) : Prop :=
  ∃ tr : Tree, Certified R xs tr ∧ m + tr.depth ≤ n

theorem leaf_completion (good : GoodLabel R D xs) (le : m ≤ n) :
    Completion R n m xs := ⟨.leaf D,good,le⟩

theorem fork_completion (leg : u.Legal R)
    (left : Completion R n (m+1) (child u.answer false xs))
    (right : Completion R n (m+1) (child u.answer true xs)) : Completion R n m xs := by
  obtain ⟨S,cs,hs⟩ := left
  obtain ⟨T,ct,ht⟩ := right
  refine ⟨.fork u S T,⟨leg,cs,ct⟩,?_⟩
  change m + (max S.depth T.depth + 1) ≤ n
  rw [← Nat.add_assoc,Nat.add_right_comm,Nat.max_def]
  by_cases h : S.depth ≤ T.depth
  · rw [ite_eq_left h]; exact ht
  · rw [ite_eq_right h]; exact hs

theorem Branches.build {P : Nat → Node → Prop} (leg : u.Legal R)
    (b : Branches u P m xs) (finish : ∀ {j z}, P j z → Completion R n j z) :
    Completion R n m xs := by
  induction b with
  | stop h => exact finish h
  | ask _ _ ihS ihT => exact fork_completion leg ihS ihT

/-- A nonempty restart strictly decreases the available integer bound.
An empty child or a final divisibility leaf uses at most 2E+1 tests. -/
theorem build_tree (hR : 0 < R) (v : Valid R E xs) (fit : Fits n (mass xs)) (pos : 0 < n) :
    ∃ tr : Tree, Certified R xs tr ∧ tr.depth ≤ n + 2*E := by
  suffices result : ∀ k, ∀ {n : Nat} {xs : Node}, n ≤ k → Valid R E xs →
      Fits n (mass xs) → 0 < n → ∃ tr : Tree, Certified R xs tr ∧ tr.depth ≤ n+2*E from
    result n (Nat.le_refl _) v fit pos
  intro k
  induction k with
  | zero =>
    intro n xs le _ _ hn
    exact (Nat.not_succ_le_zero _ (Nat.le_trans hn le)).elim
  | succ k ih =>
    intro n xs le val good hn
    rcases terminal_decision (exponent R xs) val with all | _
    · exact ⟨.leaf (common R xs),⟨common_pos _ _,frequent_bound hR val,all⟩,Nat.zero_le _⟩
    obtain ⟨u,leg,br⟩ := round_exists hR val
    suffices done : Completion R (n+2*E) 0 xs from by
      obtain ⟨tr,c,h⟩ := done
      rw [Nat.zero_add] at h
      exact ⟨tr,c,h⟩
    apply Branches.build leg br
    intro j z stop
    obtain ⟨lo,hi,vz,endcase⟩ := stop
    have free : j ≤ n+2*E := Nat.le_trans hi
      (by rw [Nat.add_comm (2*E)]; exact Nat.add_le_add_right hn _)
    rcases endcase with leaf | sh
    · exact leaf_completion leaf free
    cases z with
    | nil =>
      exact leaf_completion (D := 1) ⟨Nat.zero_lt_one,Nat.pow_pos hR,fun _ h => nomatch h⟩ free
    | cons x zs =>
      have hz := mass_positive vz (fun h => nomatch h)
      obtain ⟨d,eq,fd,hd⟩ := good.consume sh hz
      have lt : d < n := by rw [eq]; exact Nat.lt_add_of_pos_left lo
      have dk := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)
      obtain ⟨tr,ct,ht⟩ := ih dk vz fd hd
      refine ⟨tr,ct,?_⟩
      rw [eq, Nat.add_assoc]
      exact Nat.add_le_add_left ht _

end

section
variable {R E k n : Nat} {p : Pair}

/-! ## Period trees (Theorem 4.1)

At R = 2^k the depth is at most 21k + 58E + 1. The more precise
certificate with powers of 9 and 10 is also available. All tests are on
odd primes in range and all leaf labels are checked, even on empty paths.
-/

def seed (E h : Nat) : Node := if divides 2 h then [] else [(h,E)]
def initial (R E : Nat) := expand (upTo R) (seed E)

theorem initial_mem : p ∈ initial R E ↔ Admissible R p.1 ∧ p.2 = E := by
  constructor
  · intro hp
    obtain ⟨h,m,e⟩ := mem_expand_elim hp
    unfold seed at e
    by_cases h2 : divides 2 h = true
    · rw [ite_eq_left h2] at e; cases e
    · rw [ite_eq_right h2] at e
      rw [unique_one e]
      exact ⟨⟨(upTo_mem.mp m).1,(upTo_mem.mp m).2,fun d => h2 ((divides_iff _ _).mpr d)⟩,rfl⟩
  · rintro ⟨ha,eq⟩
    apply mem_expand_intro (upTo_mem.mpr ⟨ha.1,ha.2.1⟩)
    have ne : ¬ divides 2 p.1 = true := fun e => ha.2.2 ((divides_iff _ _).mp e)
    rw [seed,ite_eq_right ne]
    obtain ⟨h,j⟩ := p
    change j = E at eq
    subst j; exact List.Mem.head _

theorem initial_valid (R E : Nat) : Valid R E (initial R E) :=
  fun _ h => ⟨(initial_mem.mp h).1,Nat.le_of_eq (initial_mem.mp h).2⟩

theorem initial_mass (R E : Nat) : mass (initial R E) ≤ 256^E * R^3 := by
  unfold mass initial
  rw [wsum_expand]
  calc
    wsum (fun h => wsum weight (seed E h)) (upTo R) ≤
        wsum (fun _ => R^2 * 256^E) (upTo R) := by
      apply wsum_le
      intro h m
      unfold seed
      by_cases h2 : divides 2 h = true
      · rw [ite_eq_left h2]; exact Nat.zero_le _
      · rw [ite_eq_right h2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (upTo_mem.mp m).2 _)
    _ = 256^E * R^3 := by
      rw [wsum_const, upTo_length, Nat.mul_comm (R^2), Nat.mul_assoc, Nat.pow_succ R 2]

theorem initial_dyadic (le : R ≤ 2^k) (E : Nat) : mass (initial R E) ≤ 2^(8*E + 3*k) := by
  apply Nat.le_trans (initial_mass _ _)
  rw [Nat.pow_add, Nat.mul_comm 3 k, Nat.pow_mul, Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem initial_sound {tr : Tree} (cert : Certified R (initial R E) tr) :
    PeriodTree R E tr := by
  refine ⟨cert.formed,?_⟩
  intro h hh q D path
  exact cert.sound (initial_valid R E) (initial_mem.mpr ⟨hh,rfl⟩) path

theorem period_tree (hR : 0 < R) (le : R ≤ 2^k) (E : Nat) :
    ∃ tr : Tree, PeriodTree R E tr ∧ tr.depth ≤ 21*k + 58*E + 1 := by
  have fit := fits_dyadic (initial_dyadic le E)
  obtain ⟨tr,c,ht⟩ := build_tree hR (initial_valid R E) fit (Nat.succ_pos _)
  refine ⟨tr,initial_sound c,?_⟩
  rw [Nat.add_right_comm _ 1, Nat.mul_add, ← Nat.mul_assoc 7 8, ← Nat.mul_assoc 7 3,
    Nat.add_comm (7*8*E), Nat.add_assoc (7*3*k), ← Nat.add_mul] at ht
  exact ht

end

end SWP.Periods
