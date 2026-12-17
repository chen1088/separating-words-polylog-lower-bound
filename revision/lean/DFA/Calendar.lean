import DFA.SimpleRounds
import DFA.Stages
import Mathlib.GroupTheory.Solvable
import DFA.Summation
import DFA.Comparisons

/-!
# Solvable images, the full schedule, and the total cost
-/

/-! Consecutive abelian comparisons handle any solvable image
of bounded order. We need no normality on the image of its map. -/
namespace DFA.Descent
noncomputable section
open Classical Function
variable {r j : ℕ} {P G : Type} [Group P] [Group G] {A B D : Subgroup P}

def SolvableStep (j : ℕ) (A D : Subgroup P) :=
  ∀ S : Type, ∀ [Group S] [Fintype S] [IsSolvable S], Fintype.card S≤2^j →
    ∀ f : A →* S, ∀ x : A, x.val∈D → f x=1

lemma half_card [Fintype G] (U : Subgroup G) [Fintype U] (ne : U≠⊤)
    (cap : Fintype.card G≤2^(j+1)) : Fintype.card U≤2^j := by
  have h : 2≤U.index := Subgroup.one_lt_index_of_ne_top ne
  have e := U.index_mul_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e
  rw [pow_succ'] at cap
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h).trans (e.le.trans cap)) (by decide)

lemma SolvableStep.start (A : Subgroup P) : SolvableStep 0 A A := by
  intro S _ fin _ cap f x _
  haveI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp cap
  exact Subsingleton.elim _ _

lemma SolvableStep.later (h : SolvableStep j A B) (le : D≤B) : SolvableStep j A D :=
  fun S _ _ _ c f x hx => h S c f x (le hx)

theorem SolvableStep.next (ab : Abelian A B) (old : B≤A) (le : D≤B)
    (tail : SolvableStep j B D) : SolvableStep (j+1) A D := by
  intro S gr fin sol cap f x hx
  rcases subsingleton_or_nontrivial S with tiny|non
  · exact Subsingleton.elim _ _
  let p : S →* Abelianization S := Abelianization.of
  have small : Fintype.card p.ker≤2^j := by
    refine half_card p.ker ?_ cap
    rw [show p.ker=commutator S from Abelianization.ker_of S]
    exact (IsSolvable.commutator_lt_top_of_nontrivial S).ne
  have hit := ab _ (p.comp f) (range_comm _)
  let g := (f.comp (Subgroup.inclusion old)).codRestrict p.ker
    (fun y => MonoidHom.mem_ker.mpr (hit (Subgroup.inclusion old y) y.property))
  exact congrArg Subtype.val (tail _ small g ⟨x.val,le hx⟩ hx)

end
end DFA.Descent

/-! Each stage contains r+1 abelian comparisons. Record their effect
on a subsequent interval without storing the intervening alphabets. -/
namespace DFA.Descent
variable {P : Type} [Group P] {A B U V : Subgroup P} {r m : ℕ}

def Rounds (k : ℕ) (A B : Subgroup P) :=
  ∀ j D, D≤B → SolvableStep j B D → SolvableStep (k+j) A D

lemma Rounds.later (p : Rounds m A B) (le : U≤B) : Rounds m A U := by
  intro j D h tail
  refine p j D (h.trans le) ?_
  intro S gr fin sol cap f x hx
  exact tail S cap (f.comp (Subgroup.inclusion le)) ⟨x.val,h hx⟩ hx

structure StrongCalendar (r : ℕ) (H : ℕ → Subgroup P) : Prop extends Calendar r H where
  sol : ∀ t, Rounds (r+1) (H t) (H (t+1))

lemma StrongCalendar.many {H : ℕ → Subgroup P} (C : StrongCalendar r H) (t n : ℕ) :
    SolvableStep ((r+1)*n) (H t) (H (t+n)) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact SolvableStep.start _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (_*_),Nat.add_comm n 1,← Nat.add_assoc]
    exact C.sol _ _ _ (C.dec (Nat.le_add_right _ _)) (ih (t+1))

end DFA.Descent

namespace DFA.Assembly
noncomputable section
open Classical Function NormalWords Descent
variable {c a r : ℕ}

lemma abelian_tight (C : State r) :
    Achieve C (walkFee r (8*(r+1))) Abelian := by
  obtain ⟨w,inj,same,b,works⟩ := Delta.abelian_replacement
    (points r) (window r) (inputLog r) (E:=Fin (points r))
    (Fintype.card_fin _).le (ambient_any r _) _ (population r)
    (fun z => C.read z) C.ne
  apply accept_code C w inj same (b.trans (walk_cost (within_wide C) (ab_cost r)))
  intro z
  obtain ⟨sub,norm,h⟩ := works z (Finset.mem_univ _)
  exact ⟨.step .same sub norm,fun A _ => of_comm h A⟩

theorem solvable_rounds (j : ℕ) (C : State r) :
    Achieve C (j*walkFee r (8*(r+1))) (Rounds j) := by
  induction j generalizing C with
  | zero =>
    rw [zero_mul]
    apply Achieve.id
    intro A j D _ h
    rwa [zero_add]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    apply (abelian_tight C).next ih
    intro A U D old le ab p n V h tail
    rw [Nat.succ_add]
    exact SolvableStep.next ab old.le (h.trans le.le) (p _ _ h tail)

lemma solvable_budget (C : State r) :
    Achieve C (fee r 0) (Rounds (r+1)) := by
  apply (solvable_rounds _ C).weaken
  unfold fee walkFee
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (r^3)]

def StrongStage (r t : ℕ) (A B : Sub r) :=
  Descent.Stage r t A B ∧ Rounds (r+1) A B

end
end DFA.Assembly

/-! Assemble the comparisons into a strong calendar.
The extra allowance is recorded separately for the frequency sum. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent Finset
variable {a r n : ℕ}

def segmentFee (a r t n : ℕ) :=
  fee r 0 + ∑ i ∈ range n, if 2^i ∣ (t+1) then stepPrice a r (2^i) else 0

def roundFee (a r t : ℕ) := segmentFee a r t (height r+1)
def runFee (a r n : ℕ) := ∑ t ∈ range n, roundFee a r t

theorem direct_through [Fact Linear.TwoClasses] [Fact OrderList] (out : OuterBound)
    (diam : CubeBound a) (t : ℕ) (C : State r) (le : n≤height r+1) :
    Achieve C (segmentFee a r t n) (Through r t n) := by
  induction n with
  | zero =>
    rw [segmentFee,range_zero,sum_empty,add_zero]
    exact (abelian_round C).implies (fun _ _ _ h => ⟨h,fun _ lt => False.elim (by omega)⟩)
  | succ i ih =>
    have hi : i≤height r := by omega
    have prev := ih (by omega)
    rw [segmentFee,sum_range_succ,← add_assoc]
    by_cases h : 2^i ∣ (t+1)
    · rw [if_pos h]
      apply prev.next (uniform_both out diam (eligible hi))
      intro A B D old last ready new
      refine ⟨fun S _ => (ready.ab S).later last.le,?_⟩
      intro j lt hj
      by_cases same : j=i
      · subst j
        exact new.earlier old last.le
      exact (ready.level j (by omega) hj).later last.le
    rw [if_neg h,add_zero]
    apply prev.implies
    intro A B _ ready
    refine ⟨ready.ab,?_⟩
    intro j lt hj
    have ne : j≠i := by rintro rfl; exact h hj
    exact ready.level _ (by omega) hj

theorem direct_round [Fact Linear.TwoClasses] [Fact OrderList] (out : OuterBound)
    (diam : CubeBound a) (t : ℕ) (C : State r) :
    Achieve C (roundFee a r t) (Descent.Stage r t) :=
  (direct_through out diam t C le_rfl).implies
    (fun _ _ chain p => ⟨chain,p.ab,fun i hi => p.level i (Nat.lt_succ_of_le hi)⟩)

theorem direct_stage [Fact Linear.TwoClasses] [Fact OrderList] (out : OuterBound)
    (diam : CubeBound a) (t : ℕ) (C : State r) :
    Achieve C (2*roundFee a r t) (StrongStage r t) := by
  have b : fee r 0 ≤ roundFee a r t := Nat.le_add_right _ _
  rw [two_mul]
  apply ((solvable_budget C).weaken b).next (direct_round out diam t)
  intro A B D old le sol level
  exact ⟨⟨old.trans le,fun S _ => (level.ab S).earlier old le.le,
    fun i hi p => (level.level i hi p).earlier old le.le⟩,sol.later le.le⟩

theorem direct_calendar [Fact Linear.TwoClasses] [Fact OrderList] (out : OuterBound)
    (diam : CubeBound a) (r : ℕ) :
    ∃ W : ℕ → State r, (∀ n, (W n).len≤2^(2*runFee a r n)) ∧
      ∀ z : Tests r, StrongCalendar r (fun n => (W n).diff z) := by
  choose next pay stage using fun t (C : State r) => direct_stage out diam t C
  refine ⟨history r next,?_,fun z => ⟨⟨fun t => (stage t _ z).2.1⟩,fun t => (stage t _ z).2.2⟩⟩
  intro n
  induction n with
  | zero =>
    rw [runFee,Finset.range_zero,Finset.sum_empty,mul_zero,pow_zero]
    exact le_rfl
  | succ t ih =>
    rw [runFee,Finset.sum_range_succ,mul_add,pow_add,history]
    exact le_trans (pay _ _) (Nat.mul_le_mul_right _ ih)

end
end DFA.Assembly

/-! The total has a cubic logarithm. -/
namespace DFA.Assembly
open Descent Finset
variable {r g a : ℕ}

def directFee (a : ℕ) := 1000+10*units a

theorem direct_frequency (pg : 0<g) (cap : g≤2*(r+1)) (t : ℕ) :
    (∑ i ∈ range t, if g ∣ (i+1) then stepPrice a r g else 0) ≤ t*average a r g := by
  rw [← weighted pg]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro i _
  split
  · exact by_frequency pg cap
  exact le_rfl

lemma direct_frequency_sum (a r t : ℕ) :
    runFee a r t ≤ t*fee r 0 + t*∑ i ∈ range (height r+1), average a r (2^i) := by
  unfold runFee roundFee segmentFee
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_comm,mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  exact direct_frequency (Nat.two_pow_pos _) (eligible (Nat.le_of_lt_succ (mem_range.mp hi))) _

lemma direct_average (a r : ℕ) :
    fee r 0 + (∑ i ∈ range (height r+1), average a r (2^i)) ≤
      directFee a * (r+1)^2 := by
  unfold directFee fee
  rw [Nat.add_zero,Nat.add_mul]
  exact Nat.add_le_add_left (average_sum a r) _

theorem direct_cost (a r : ℕ) :
    2*runFee a r (256*r) ≤ 512*directFee a * (r+1)^3 := by
  apply (Nat.mul_le_mul_left 2 (direct_frequency_sum _ _ _)).trans
  rw [← Nat.mul_add]
  apply (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (show r≤r+1 from Nat.le_succ r)) (direct_average a r))).trans
  exact le_of_eq (by ring)

end DFA.Assembly
