import SWP.S06FactorActions.Schedules.OrbitBudget
import SWP.S03GroupWords.Classical.SimultaneousLinearBand

/-! # Minimum-degree estimates for counting models -/

namespace SWP.ModelBounds
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Model)
open SWP.OrbitBudget (Fee Different)
open SWP.Degree (Family DegreeInput OrderInput)
variable {n m d i b k u r q t K C M E : Nat} {G : FinGroup n} {T : FinGroup m} {F : Family}
  {a : Fee}

theorem faithful (a : Fee) : Degree.FaithfulMinimum a.model.group a.degree := by
  have live := Coord.nonidentity a.model.simple
  obtain ⟨j,min,h⟩ := Degree.least_faithful a.model.simple.2 live
  have e := Nat.le_antisymm (min.minimum.2 _ a.minimum.1) (a.minimum.2 _ min.degree)
  rwa [← e]

theorem degree_bound {H : Fin n → Prop} [DecidablePred H] {U : Support.Action G k}
    (h : FiniteSubgroup G H) (faith : Faithful U H) {p : Fin n → Fin a.model.size}
    (ep : Onto G H a.model.group p) : a.degree ≤ k := by
  obtain ⟨j,min,le⟩ := Degree.section_degree (Coord.nonidentity a.model.simple) h faith ep
  exact Nat.le_trans (a.minimum.2 _ min.degree) le

theorem order_bound (a : Fee) : a.model.size ≤ period a.degree := by
  obtain ⟨U,h⟩ := (faithful a).1
  exact Primitive.faith_order h

theorem factorial_mono (le : b ≤ d) : period b ≤ period d := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [period,Nat.mul_succ]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem alt_degree (big : 5 ≤ d) (size : a.model.size = Label.order d) : d ≤ a.degree := by
  have h := order_bound a
  rw [size] at h
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    apply Nat.le_of_not_gt
    intro gt
    have le := Nat.le_trans h (factorial_mono (Nat.le_of_lt_succ gt))
    have eq := Label.order_factorial (Nat.le_trans (by decide : 2 ≤ 5) big)
    rw [period] at eq
    have t := Nat.mul_le_mul_left 2 le
    rw [eq,Nat.mul_comm 2] at t
    exact Nat.not_lt_of_ge t (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_lt_of_le (by decide : 2 < 5) big) (period_pos _))

theorem rank (degree : DegreeInput F K) (lie : F a.model.group r q)
    (pos : 0 < r) (big : 2 ≤ q) (le : a.degree ≤ b) :
    r ≤ b^K ∧ q ≤ b^K := by
  have h := Nat.le_trans (degree.2 lie _ (faithful a)) (Nat.pow_le_pow_left le K)
  have t := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) pos
  rw [Nat.pow_one] at t
  exact ⟨Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left big _) h),Nat.le_trans t h⟩

section

/-! ## Uniform classification data and numerical names -/

abbrev AltFamily := Model → Nat → Prop
abbrev Name (M : Nat) := Fin M × Nat × Nat

/-- A.6, expressed using a bounded number of names per parameter
pair. Use (0,0) for the sporadic and Tits exceptions, (d,0) for
alternating groups and (r,q) for Lie type. A name determines the
isomorphism type. A model may have more than one name. -/
def ListInput (F : Family) (Alt : AltFamily) (M E : Nat) :=
  ∃ names : Model → Name M → Prop,
    (∀ T, ∃ z, names T z) ∧
    (∀ T U z, names T z → names U z → ∃ f, SimpleQuotients.Epi T.group U.group f) ∧
    ∀ T z, names T z →
      (z.2.1 = 0 ∧ z.2.2 = 0 ∧ T.size ≤ E) ∨
      (5 ≤ z.2.1 ∧ z.2.2 = 0 ∧ Alt T z.2.1 ∧ T.size = Label.order z.2.1) ∨
      (0 < z.2.1 ∧ 2 ≤ z.2.2 ∧ F T.group z.2.1 z.2.2)

def Second (Alt : AltFamily) (T : Model) := ∀ d, 10 ≤ d → ¬Alt T d

variable {Alt : AltFamily}

theorem names (classify : ListInput F Alt M E) (degree : DegreeInput F K) (big : 2 ≤ b)
    (a : Fin n → Fee) (le : ∀ i, (a i).degree ≤ b)
    (distinct : ∀ i j, i ≠ j → Different (a i).model (a j).model) :
    ∃ c : Fin n → Name M, (∀ i j, c i = c j → i = j) ∧
      ∀ i, (c i).2.1 ≤ b^K ∧ (c i).2.2 ≤ b^K := by
  obtain ⟨P,total,unique,cases⟩ := classify
  obtain ⟨c,h⟩ := CosetWords.finite_selection (fun i z => P (a i).model z)
    (fun i => total _)
  refine ⟨c,?_,?_⟩
  · intro i j eq
    apply Decidable.byContradiction
    intro ne
    apply distinct i j ne
    exact unique _ _ _ (h i) (by rw [eq]; exact h j)
  intro i
  rcases cases _ _ (h i) with ⟨z,w,_⟩|⟨d,q,_,order⟩|⟨r,q,lie⟩
  · rw [z,w]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · have h := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) degree.1
    rw [Nat.pow_one] at h
    rw [q]
    exact ⟨Nat.le_trans (alt_degree d order) (Nat.le_trans (le i) h),Nat.zero_le _⟩
  exact rank degree lie r q (le i)

theorem second_cases (classify : ListInput F Alt M E) (a : Model) (family : Second Alt a) :
    a.size ≤ E + period 9 ∨ ∃ r q, 0 < r ∧ 2 ≤ q ∧ F a.group r q := by
  obtain ⟨P,total,_,cases⟩ := classify
  obtain ⟨z,h⟩ := total a
  rcases cases _ _ h with ⟨_,_,e⟩|⟨_,_,alt,size⟩|lie
  · exact .inl (Nat.le_trans e (Nat.le_add_right _ _))
  · have small : z.2.1 ≤ 9 := Nat.le_of_not_gt (fun lt => family _ lt alt)
    left
    rw [size]
    exact (Nat.le_trans (Label.order_le_factorial _)
      (Nat.le_trans (factorial_mono small) (Nat.le_add_left _ _)))
  exact .inr ⟨_,_,lie⟩

end

section
open SWP.SimultaneousLinear (pack unpack count)
variable {Alt : AltFamily}

/-! ## Lemma 6.14, counting parameter pairs by a polynomial -/

theorem count_names (c : Fin n → Name M) (inj : ∀ i j, c i = c j → i = j)
    (le : ∀ i, (c i).2.1 ≤ t ∧ (c i).2.2 ≤ t) :
    n ≤ (t+1)*(t+1)*M := by
  let r := fun i => (⟨(c i).2.1,Nat.lt_succ_of_le (le i).1⟩ : Fin (t+1))
  let q := fun i => (⟨(c i).2.2,Nat.lt_succ_of_le (le i).2⟩ : Fin (t+1))
  apply count (fun i => pack (c i).1 (pack (r i) (q i)))
  intro i j e
  obtain ⟨a,u⟩ := unpack e
  obtain ⟨x,y⟩ := unpack u
  exact inj i j (Prod.ext a (Prod.ext (congrArg Fin.val x) (congrArg Fin.val y)))

theorem polynomial (big : 2 ≤ b) (K M) :
    (b^K+1)*(b^K+1)*M ≤ b^((K+1)+(K+1)+M) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have le : b^K + 1 ≤ b^(K+1) := by
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_left (b^K) big
    rw [Nat.mul_two] at h
    exact Nat.le_trans (Nat.add_le_add_left (Nat.pow_pos pos) _) h
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul le le)
    (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left big _))

theorem models (classify : ListInput F Alt M E) (degree : DegreeInput F K) (big : 2 ≤ b)
    (a : Fin n → Fee) (le : ∀ i, (a i).degree ≤ b)
    (distinct : ∀ i j, i ≠ j → Different (a i).model (a j).model) :
    n ≤ b^((K+1)+(K+1)+M) := by
  obtain ⟨c,inj,cap⟩ := names classify degree big a le distinct
  exact Nat.le_trans (count_names c inj cap) (polynomial big K M)

end

section
variable {Alt : AltFamily}

/-! ## Lemma 6.15, order outside the large alternating family -/

def coefficient (E C K : Nat) := DyadicCalendar.ceilLog (E + period 9) + C*K*K

theorem lie_order (degree : DegreeInput F K) (order : OrderInput F C)
    (big : 2 ≤ q) (lie : F a.model.group r q) :
    a.model.size ≤ a.degree^((C*K*K)*DyadicCalendar.cap a.degree) := by
  have le := degree.2 lie _ (faithful a)
  have t := Nat.le_trans (Nat.pow_le_pow_left big r) (Nat.le_trans le
    (Nat.pow_le_pow_left (DyadicCalendar.cap_covers a.degree) K))
  rw [← Nat.pow_mul] at t
  have rank := Outer.exp_cancel t
  have bound := order lie
  rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm (C*r) r,Nat.pow_mul] at bound
  have e := Nat.le_trans bound (Nat.pow_le_pow_left le (C*r))
  rw [← Nat.pow_mul,Nat.mul_comm K,Nat.mul_assoc C r,Nat.mul_comm r K,
    ← Nat.mul_assoc] at e
  apply Nat.le_trans e
  rw [Nat.mul_assoc (C*K),Nat.mul_comm K (DyadicCalendar.cap _)]
  exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) a.minimum.1.1)
    (Nat.mul_le_mul_left _ rank)

theorem second_order (classify : ListInput F Alt M E) (degree : DegreeInput F K)
    (order : OrderInput F C) (family : Second Alt a.model) :
    a.model.size ≤ a.degree^(coefficient E C K * DyadicCalendar.cap a.degree) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.minimum.1.1
  rcases second_cases classify a.model family with le|⟨r,q,_,big,lie⟩
  · have cap : 0 < DyadicCalendar.cap a.degree := Nat.pow_pos (by decide)
    refine Nat.le_trans le (Nat.le_trans (DyadicCalendar.ceilLog_spec _).1
      (Nat.le_trans (Nat.pow_le_pow_left a.minimum.1.1 _) (Nat.pow_le_pow_right pos ?_)))
    exact Nat.le_trans (Nat.le_add_right _ (C*K*K)) (Nat.le_mul_of_pos_right _ cap)
  exact Nat.le_trans (lie_order degree order big lie) (Nat.pow_le_pow_right pos
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end

/-! ## Counting distinct outer automorphism classes -/

/-- Distinctness is modulo postcomposition by an inner automorphism.
Counting arbitrary lists with this property bounds the actual number
of outer classes, even for a covering list with repetitions. -/
def DistinctOuter (T : FinGroup m) (f : Fin n → Fin m → Fin m) :=
  ∀ i j x, (∀ z, f i z = conjugate T x (f j z)) → i = j

theorem representatives {a : Fin t → Fin m → Fin m} (cover : Outer.Covers T a)
    {f : Fin n → Fin m → Fin m} (auto : ∀ i, Outer.Auto T (f i))
    (dist : DistinctOuter T f) : n ≤ t := by
  let P := fun i (u : Fin t × Fin m) => ∀ z, f i z = conjugate T u.2 (a u.1 z)
  have exists_name (i) : ∃ u, P i u := by
    obtain ⟨j,x,h⟩ := cover (f i) (auto i)
    exact ⟨(j,x),h⟩
  obtain ⟨u,h⟩ := CosetWords.finite_selection P exists_name
  apply SimultaneousLinear.count (fun i => (u i).1)
  intro i j eq
  apply dist i j (T.mul (u i).2 (T.inv (u j).2))
  intro z
  rw [h i z,h j z,← conjugate_mul,T.mul_assoc,T.inv_mul,T.mul_one,eq]

theorem outer (input : Outer.OuterDegreeInput a.model.group)
    (le : a.degree ≤ k) {f : Fin n → Fin a.model.size → Fin a.model.size}
    (auto : ∀ i, Outer.Auto a.model.group (f i)) (dist : DistinctOuter a.model.group f) :
    2^n ≤ a.degree^3 ∧ 2^n ≤ k^3 := by
  obtain ⟨t,h,reps,cover⟩ := input a.model.simple a.degree a.minimum.1
  have e := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (representatives cover auto dist)) h
  exact ⟨e,Nat.le_trans e (Nat.pow_le_pow_left le 3)⟩

section
variable {Alt : AltFamily}

/-! ## Lemmas 6.14–6.16, uniform bounds for the two model families -/

theorem section_outer {H : Fin n → Prop} [DecidablePred H] {U : Support.Action G k}
    (h : FiniteSubgroup G H) (faith : Faithful U H) {p : Fin n → Fin a.model.size}
    (ep : Onto G H a.model.group p) (input : Outer.OuterDegreeInput a.model.group)
    {f : Fin t → Fin a.model.size → Fin a.model.size}
    (auto : ∀ i, Outer.Auto a.model.group (f i)) (dist : DistinctOuter a.model.group f) :
    2^t ≤ a.degree^3 ∧ 2^t ≤ k^3 :=
  outer (a:=a) input (degree_bound (a:=a) h faith ep) auto dist

end

end SWP.ModelBounds
