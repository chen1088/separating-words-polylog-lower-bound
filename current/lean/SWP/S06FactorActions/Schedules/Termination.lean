import SWP.S05SimpleGroups.DegreeSection
import SWP.S06FactorActions.Schedules.OrbitSeries
import SWP.S06FactorActions.Schedules.Schedule

/-! # Killing a direct power at an eligible step -/

namespace SWP.Termination
open SWP.PositiveWalk SWP.Counting SWP.Section SWP.OrbitSeries
open SWP.Schedule
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi NonabelianSimple comm)
variable {n m r b k d s t j : Nat} {G : FinGroup n} {T : FinGroup m} {H K L : Fin n → Prop}
  {π : Fin b → Fin n → Fin m} {x : Fin n} {A B : Nat → List Model} {U : Support.Action G r}

/-- Representation up to a change of finite group table. -/
def Represented (T : FinGroup m) (l : List Model) :=
  ∃ D ∈ l, ∃ f, Epi T D.group f ∧ ∀ y, f y = D.group.one → y = T.one

/-- Every eligible nonabelian simple section of a subnormal subgroup
has its model in one of the two lists in the indicated round. -/
def Covers (G : FinGroup n) (k : Nat) (A B : Nat → List Model) :=
  ∀ {H m d t} {T : FinGroup m} {f}, Subnormal.Chain G Whole H →
    Onto G H T f → NonabelianSimple T → Series.Minimum T d → 0 < t →
    d ≤ 2^(DyadicCalendar.scale k t) → Represented T (A t) ∨ Represented T (B t)

theorem abelian_comm (a : Powers.Abelian T) (u v) : comm T u v = T.one := by
  unfold SimpleQuotients.comm conjugate
  rw [a u v,T.mul_assoc v u,T.mul_inv,T.mul_one,T.mul_inv]

theorem abelian (h : FiniteSubgroup G H) (p : Direct G H K T π) (a : Powers.Abelian T)
    (sub : ∀ y, L y → H y) (hx : Derived G L x) : K x := by
  apply hx _ (p.normal h).group
  intro u v hu hv
  apply (p.ker _).mpr
  have u' := sub _ hu
  have v' := sub _ hv
  refine ⟨derived_sub h _ (derived_mem u' v'),?_⟩
  intro i
  rw [comm_map h (p.proj i) u' v',abelian_comm a]

theorem simple {l : List Model} (h : FiniteSubgroup G H) (p : Direct G H K T π)
    (hs : NonabelianSimple T) (rep : Represented T l) (normal : NormalIn G H L)
    (hx : Simple G L l x) : K x := by
  obtain ⟨D,mem,f,ep,ker⟩ := rep
  refine (p.ker x).mpr ⟨normal.sub _ hx.1,?_⟩
  intro i
  rcases Decidable.em (π i x = T.one) with eq|ne
  · exact eq
  have a := normal.full h (p.onto i) hs ⟨_,hx.1,ne⟩
  apply ker
  apply hx.2 D mem (fun y => f (π i y))
  constructor
  · intro u v hu hv
    rw [a.mul _ _ hu hv,ep.map_mul]
  intro z
  obtain ⟨y,rfl⟩ := ep.onto z
  obtain ⟨u,hu,rfl⟩ := a.surj y
  exact ⟨_,hu,rfl⟩

/-! ## Normal subgroups at all round boundaries -/

def After (G : FinGroup n) (A B : Nat → List Model) (t : Nat) :=
  Schedule.run G Whole (rounds A B t)

instance afterDec (G : FinGroup n) (A B : Nat → List Model) (t : Nat) :
    DecidablePred (After G A B t) := runDec _ _ _

theorem after_normal (G : FinGroup n) (A B t) : NormalIn G Whole (After G A B t) :=
  run_normal (whole_subgroup _) (normal_self (whole_subgroup _)) _

theorem next_round (G : FinGroup n) (A B t) :
    After G A B (t+1) =
    Simple G (Simple G (Derived G (After G A B t)) (A (t+1))) (B (t+1)) := by
  unfold After
  rw [rounds,Schedule.append]
  rfl

theorem earlier (le : s ≤ t) (hx : After G A B t x) : After G A B s x := by
  induction le with
  | refl => exact hx
  | @step t _ ih =>
    rw [next_round] at hx
    exact ih (derived_sub (after_normal _ _ _ _).group _ hx.1.1)

theorem in_term (h : FiniteSubgroup G H) (sub : ∀ y, After G A B t y → H y) (l) :
    NormalIn G H (Schedule.run G (After G A B t) l) := by
  have a := after_normal G A B t
  exact run_normal h ⟨a.group,sub,fun g _ => a.stable g trivial⟩ _

theorem abelian_round (h : FiniteSubgroup G H) (p : Direct G H K T π)
    (a : Powers.Abelian T) (sub : ∀ y, After G A B t y → H y)
    (hx : After G A B (t+1) x) : K x := by
  rw [next_round] at hx
  exact abelian h p a sub hx.1.1

theorem simple_round (h : FiniteSubgroup G H) (p : Direct G H K T π)
    (hs : NonabelianSimple T) (sub : ∀ y, After G A B t y → H y)
    (rep : Represented T (A (t+1)) ∨ Represented T (B (t+1)))
    (hx : After G A B (t+1) x) : K x := by
  rw [next_round] at hx
  rcases rep with rep|rep
  · exact simple h p hs rep (in_term h sub [.derived]) hx.1
  exact simple h p hs rep (in_term h sub [.derived,.simple (A (t+1))]) hx

/-! ## A waiting bound for one simple power -/

def Descends (G : FinGroup n) (A B : Nat → List Model) (j d : Nat) (K : Fin n → Prop) :=
  ∃ a, 2^a ≤ d^2 ∧ ∀ x, After G A B (j+a) x → K x

theorem crosses (h : FiniteSubgroup G H) (p : Direct G H K T π)
    (hs : NonabelianSimple T) (sub : ∀ y, After G A B j y → H y)
    (ch : Subnormal.Chain G Whole H) (μ : Series.Minimum T d) (dk : d ≤ k)
    (list : Covers G k A B) (i : Fin b) :
    Descends G A B j d K := by
  obtain ⟨pos,_,le,ok,_⟩ := DyadicCalendar.first_eligible μ.1.1 dk j
  let a := DyadicCalendar.delay (DyadicCalendar.cap d) j
  have rep := list ch (p.onto i) hs μ (Nat.lt_of_lt_of_le pos (Nat.le_add_left _ j)) ok
  refine ⟨a,le,?_⟩
  have pa : 0 < a := pos
  change Represented T (A (j+a)) ∨ Represented T (B (j+a)) at rep
  generalize a = w at pa rep ⊢
  cases w with
  | zero => exact (Nat.lt_irrefl _ pa).elim
  | succ w =>
    exact fun _ hx => simple_round h p hs
      (fun _ hy => sub _ (earlier (Nat.le_add_right j w) hy)) rep hx

theorem layer [DecidablePred H] (faith : Faithful U Whole) (rk : r ≤ k)
    (list : Covers G k A B) (ch : Subnormal.Chain G Whole H)
    (p : Direct G H K T π) (hs : Powers.Simple T) (live : ∃ x, x ≠ T.one)
    (μ : Series.Minimum T d) (sub : ∀ y, After G A B j y → H y) :
    Descends G A B j d K := by
  have h := ch.group (whole_subgroup G)
  have le := Nat.le_trans (by decide : 2^1 ≤ 2^2) (Nat.pow_le_pow_left μ.1.1 2)
  rcases Powers.noncommuting_or_abelian T with nc | ab
  · cases b with
    | zero =>
      refine ⟨0,Nat.le_trans (by decide : 2^0 ≤ 2^1) le,?_⟩
      exact fun x hx => (p.ker _).mpr ⟨sub _ hx,fun i => i.elim0⟩
    | succ b =>
      let i : Fin (b+1) := ⟨0,Nat.succ_pos _⟩
      have faithful : Faithful U H := fun x _ => faith x trivial
      obtain ⟨v,min,vr⟩ := Degree.section_degree live h faithful (p.onto i)
      exact crosses h p ⟨nc,hs⟩ sub ch μ
        (Nat.le_trans (μ.2 _ min.degree) (Nat.le_trans vr rk)) list i
  exact ⟨1,le,fun _ hx => abelian_round h p ab sub hx⟩

/-! ## Termination on one orbit -/

theorem descend [dh : DecidablePred H] (faith : Faithful U Whole) (rk : r ≤ k)
    (list : Covers G k A B) (ch : Subnormal.Chain G Whole H)
    (p : Tower G H K d) (sub : ∀ y, After G A B j y → H y) :
    Descends G A B j d K := by
  induction p generalizing j dh with
  | same eq => exact ⟨0,Nat.le_refl _,fun _ hx => (eq _).mpr (sub _ hx)⟩
  | layer hs live μ p => exact layer faith rk list ch p hs live μ sub
  | join up _ left right =>
    obtain ⟨a,ea,ha⟩ := left ch sub
    obtain ⟨b,eb,hb⟩ := right (ch.trans (up.chain (ch.group (whole_subgroup _)))) ha
    refine ⟨a+b,?_,?_⟩
    · rw [Nat.pow_add,Nat.mul_pow]
      exact Nat.mul_le_mul ea eb
    rw [← Nat.add_assoc]
    exact hb

theorem orbit (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (pos : 0 < r) (rk : r ≤ k) (list : Covers G k A B) :
    ∀ x, After G A B (DyadicCalendar.rounds k) x → x = G.one := by
  obtain ⟨s,le,p⟩ := series input tr faith pos
  obtain ⟨a,ea,ha⟩ := descend (j:=0) faith rk list .top p (fun _ _ => trivial)
  have bound := Nat.le_trans ea (Nat.pow_le_pow_left le 2)
  rw [← Nat.pow_mul] at bound
  have small : a ≤ DyadicCalendar.rounds k := DyadicCalendar.of_two_pow_le (Nat.le_trans bound
    (Nat.le_trans (Nat.pow_le_pow_left rk 10) (DyadicCalendar.ceilLog_spec (k^10)).1))
  rw [Nat.zero_add] at ha
  exact fun _ hx => ha _ (earlier small hx)

section
variable {f : Fin n → Fin m} {R : Fin m → Prop}

/-! ## Inheriting the model lists on a quotient -/

theorem pull_chain (ep : Epi G T f) (h : Subnormal.Chain T Whole R) :
    Subnormal.Chain G Whole (fun x => R (f x)) := by
  induction h with
  | top => exact .top
  | @step M L _ norm ih =>
    apply ih.step
    refine ⟨⟨?_,?_,?_⟩,fun _ hx => norm.sub _ hx,?_⟩
    · change L (f G.one)
      rw [ep.one]; exact norm.group.1
    · intro x y hx hy
      rw [ep.map_mul]; exact norm.group.2.1 _ _ hx hy
    · intro x hx
      rw [ep.inv]; exact norm.group.2.2 _ hx
    intro g hg x hx
    rw [ep.conj]; exact norm.stable _ hg _ hx

theorem Covers.image (list : Covers G k A B) (ep : Epi G T f) : Covers T k A B := by
  intro R u d t F p ch q simple μ pos le
  apply list (pull_chain ep ch) (f:=fun x => p (f x)) _ simple μ pos le
  constructor
  · intro x y hx hy
    rw [ep.map_mul,q.mul _ _ hx hy]
  intro z
  obtain ⟨u,hu,e⟩ := q.surj z
  obtain ⟨x,rfl⟩ := ep.onto u
  exact ⟨_,hu,e⟩

theorem maps (ep : Epi G T f) (hx : After G A B j x) : After T A B j (f x) :=
  ((whole ep).along _).into _ hx

theorem transitive (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (pos : 0 < r) (rk : r ≤ k) (list : Covers G k A B)
    (hx : After G A B (DyadicCalendar.rounds k) x) : ∀ i, U.act x i = i := by
  obtain ⟨m,p,s,e⟩ := Split.classes (Split.agreement U) (Series.pos G)
  have ep := Split.induced_onto e
  have act : Blocks.Transitive (Split.induced e) := by
    intro i j
    obtain ⟨g,hg⟩ := tr i j
    exact ⟨p g,(Split.reduce e g i).trans hg⟩
  have killed := orbit input act (Split.induced_faithful e) pos rk (list.image ep) _ (maps ep hx)
  exact fun i => ((e.same _ _).mp killed i).trans (U.one _)

end

/-! ## Restricting a transition action to one orbit -/

theorem restrict (U : Support.Action G r) (z : Fin r) :
    ∃ d, 0 < d ∧ d ≤ r ∧ ∃ V : Support.Action G d, Blocks.Transitive V ∧
      ∀ x, (∀ i, V.act x i = i) → U.act x z = z := by
  let P := Orbit U Whole z
  have self := orbit_self U (whole_subgroup _) z
  obtain ⟨e,c,v⟩ := number P self
  have le := card_mono (P:=P) (Q:=Whole) (fun _ _ => trivial)
  rw [card_full (P:=Whole) (fun _ => trivial)] at le
  let act := fun g i => c (U.act g (e i))
  have law (g i) : e (act g i) = U.act g (e i) :=
    v.decode _ ((orbit_move (whole_subgroup _) trivial).mpr (v.valid i))
  have one (i) : act G.one i = i := by
    apply v.inj
    rw [law,U.one]
  have mul (g h i) : act (G.mul g h) i = act g (act h i) := by
    apply v.inj
    rw [law,U.mul,law,law]
  refine ⟨_,card_pos self,le,⟨act,one,mul⟩,?_,?_⟩
  · intro i j
    obtain ⟨a,_,ha⟩ := v.valid i
    obtain ⟨b,_,hb⟩ := v.valid j
    refine ⟨G.mul b (G.inv a),v.inj _ _ ?_⟩
    change e (act _ _) = _
    rw [law,U.mul,← ha,U.undo,hb]
  intro x fix
  have eq := (law x (c z)).symm.trans (congrArg e (fix (c z)))
  rwa [v.decode _ self] at eq

theorem assignment (input : Series.ProductInput) (faith : Faithful U Whole)
    (rk : r ≤ k) (list : Covers G k A B) (hx : After G A B (DyadicCalendar.rounds k) x) :
    x = G.one := by
  apply faith x trivial
  intro z
  obtain ⟨d,pos,le,V,tr,point⟩ := restrict U z
  exact point x (transitive input tr pos (Nat.le_trans le rk) list hx)

/-! ## Lemma 6.5, termination on all assignments -/

/-- Each nonidentity element is detected on an assignment, whose
eligible simple sections are represented in the common schedule. -/
def Assignments (G : FinGroup n) (k : Nat) (A B : Nat → List Model) :=
  ∀ x, (∀ {m r} {T : FinGroup m} (f : Fin n → Fin m) (U : Support.Action T r),
    Epi G T f → Faithful U Whole → r ≤ k → Covers T k A B → f x = T.one) → x = G.one

theorem simultaneous (input : Series.ProductInput) (all : Assignments G k A B)
    (hx : After G A B (DyadicCalendar.rounds k) x) : x = G.one := by
  apply all
  intro m r T f U ep faith rk list
  exact assignment input faith rk list (maps ep hx)

theorem take_all (l : List Step) : l.take l.length = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change s :: l.take l.length = s :: l
    exact congrArg (List.cons s) ih

theorem termination (input : Series.ProductInput) (all : Assignments G k A B) (x) :
    term G (rounds A B (DyadicCalendar.rounds k)) (3 * DyadicCalendar.rounds k) x ↔ x = G.one := by
  unfold term
  rw [← round_length A B (DyadicCalendar.rounds k),take_all]
  exact ⟨simultaneous input all,fun e => e.symm ▸ (after_normal G A B _).group.1⟩

end SWP.Termination
