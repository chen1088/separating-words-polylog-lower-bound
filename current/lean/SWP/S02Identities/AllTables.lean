import SWP.S06FactorActions.Reduction.ReducePrice
import SWP.S02Identities.QuantitativeTransfer

/-! # Bounding every alternating section by the number of states -/

namespace SWP.AllTables
open SWP.PositiveWalk SWP.Counting
open SWP.Label (order order_factorial)
open SWP.Support (Action)
open SWP.Reduce (atDegree Jointly Transition Roots bound)
open SWP.CosetWords (Whole diam)
open SWP.Growth (QuasiBound)
variable {a b c d e f h k l m n p r s t u v B C L M Δ : Nat} {G : FinGroup n} {T : FinGroup m}
  {H : Fin n → Prop} {A : Action G r} {S : Fin 2 → Fin n} {π : Fin n → Fin m}
open SWP.Pure (Alternating)
open SWP.SimpleQuotients (Epi)
variable {F : Action G d} {J : Action T d} {δ : Nat → Nat}

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_le)
open SWP.ControlGate (branches)
open SWP.CosetReader (max_le)

theorem larger (big : 2 ≤ k) : period k < order (k+1) := by
  have e : 2*period k < period (k+1) := by
    rw [period,Nat.mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ (Nat.lt_of_succ_le big)) (period_pos k)
  rw [← order_factorial (Nat.le_trans big (Nat.le_succ k))] at e
  exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt e (Nat.mul_le_mul_left 2 le))

theorem degree (big : 2 ≤ k) (size : order d ≤ period k) : d ≤ k := by
  apply Nat.le_of_not_gt
  intro gt
  have a := Extract.period_mono (show k+1 ≤ d from gt)
  have c : 2 ≤ d := Nat.le_trans big (Nat.le_of_lt gt)
  rw [← order_factorial (Nat.le_trans big (Nat.le_succ k)),← order_factorial c] at a
  have le := Nat.le_of_mul_le_mul_left a (by decide : 0 < 2)
  exact Nat.not_lt_of_le (Nat.le_trans le size) (larger big)

theorem section_size (ep : Onto G H T π) : m ≤ n := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun y x => H x ∧ π x = y) ep.surj
  have le := Section.card_inj (H:=Whole) (B:=Whole) f (fun _ _ => trivial)
    (fun x y _ _ e => (h x).2.symm.trans ((congrArg π e).trans (h y).2))
  rw [card_full (P:=Whole) (fun _ => trivial),card_full (P:=Whole) (fun _ => trivial)] at le
  exact le

end

/-! ## Diameter is independent of the numbering of the alternating group -/

theorem identify (a : Alternating F) (b : Alternating J) :
    ∃ π, Epi G T π ∧ ∀ x y, π x = π y → x = y := by
  obtain ⟨π,e⟩ := CosetWords.finite_selection (fun g h => ∀ i, J.act h i = F.act g i)
    (fun g => b.full _ (a.even g))
  refine ⟨π,⟨?_,?_⟩,?_⟩
  · intro x y
    apply b.faithful
    intro i
    rw [e,J.mul,F.mul,e,e]
  · intro y
    obtain ⟨x,p⟩ := a.full _ (b.even y)
    exact ⟨x,b.faithful _ _ (fun i => (e x i).trans (p i))⟩
  intro x y p
  exact a.faithful _ _ (fun i => by rw [← e,p,e])

theorem transfer (ep : Epi G T π) (inj : ∀ x y, π x = π y → x = y) : diam G ≤ diam T := by
  apply (CosetWords.diam_spec G _).mpr
  intro k S gen x
  have other : CosetWords.SignedGenerates T (fun i => π (S i)) := by
    intro y
    obtain ⟨z,rfl⟩ := ep.onto y
    obtain ⟨w,rfl⟩ := gen z
    exact ⟨w,TempLabels.map_eval ep S w⟩
  obtain ⟨w,h,e⟩ := (CosetWords.diam_spec T _).mp (Nat.le_refl _) _ other (π x)
  exact ⟨w,h,inj _ _ ((TempLabels.map_eval ep S w).symm.trans e)⟩

theorem le_of_actions (a : Alternating F) (b : Alternating J) : diam G ≤ diam T := by
  obtain ⟨_,ep,inj⟩ := identify a b
  exact transfer ep inj

theorem same (a : Alternating F) (b : Alternating J) : diam G = diam T :=
  Nat.le_antisymm (le_of_actions a b) (le_of_actions b a)

def Value (d v : Nat) := ∀ {n : Nat} {G : FinGroup n} (F : Action G d),
  Alternating F → diam G = v

theorem value (big : 2 ≤ d) : ∃ v, Value d v := by
  obtain ⟨T,F,a⟩ := Gain.alternating big
  exact ⟨diam T,fun _ b => same b a⟩

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_le)
open SWP.ControlGate (branches)

/-! ## The finite alternating diameter table and its empty maximum -/

def Diameters (k : Nat) (δ : Nat → Nat) :=
  ∀ d, 10 ≤ d → d ≤ k → Value d (δ d)

theorem diameters (k : Nat) : ∃ δ, Diameters k δ := by
  have haveValue (i : Fin (k+1)) : ∃ v, 10 ≤ i.val → Value i.val v := by
    by_cases h : 10 ≤ i.val
    · obtain ⟨v,a⟩ := value (Nat.le_trans (by decide : 2 ≤ 10) h)
      exact ⟨v,fun _ => a⟩
    exact ⟨0,fun h₀ => (h h₀).elim⟩
  obtain ⟨f,p⟩ := CosetWords.finite_selection
    (fun (i : Fin (k+1)) v => 10 ≤ i.val → Value i.val v) haveValue
  refine ⟨fun d => if h : d ≤ k then f ⟨d,Nat.lt_succ_of_le h⟩ else 0,?_⟩
  intro d a h
  dsimp only
  rw [dite_eq_left h]
  exact p ⟨d,Nat.lt_succ_of_le h⟩ a

def peak (δ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if 10 ≤ k+1 then max (peak δ k) (δ (k+1)) else 0

theorem empty (δ : Nat → Nat) (small : k < 10) : peak δ k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [peak,ite_eq_right (Nat.not_le_of_lt small)]

theorem entry (δ : Nat → Nat) (low : 10 ≤ d) (le : d ≤ k) : δ d ≤ peak δ k := by
  induction le with
  | refl =>
    cases d with
    | zero => exact (Nat.not_succ_le_zero 9 low).elim
    | succ d => rw [peak,ite_eq_left low];exact (branches _ _).2
  | step h ih =>
    rw [peak,ite_eq_left (Nat.le_trans low (Nat.le.step h))]
    exact Nat.le_trans ih (branches _ _).1

theorem least (all : ∀ d, 10 ≤ d → d ≤ k → δ d ≤ L) : peak δ k ≤ L := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [peak]
    by_cases a : 10 ≤ k+1
    · rw [ite_eq_left a]
      exact max_le (ih (fun d h le => all d h (Nat.le.step le))) (all _ a (Nat.le_refl _))
    rw [ite_eq_right a]
    exact Nat.zero_le _

/-! ## Every eligible alternating factor lies inside the stated diameter range -/

def cap (δ : Nat → Nat) (k : Nat) := max 2 (peak δ k)

def limit (δ : Nat → Nat) (k : Nat) := peak (fun d => ceilLog (δ d)) k

theorem cap_big (δ k) : 2 ≤ cap δ k := (branches _ _).1

theorem cap_pos (δ k) : 0 < cap δ k := Nat.lt_of_lt_of_le (by decide : 0 < 2) (cap_big _ _)

theorem cap_log (δ k) : ceilLog (cap δ k) ≤ 1 + limit δ k := by
  apply ceilLog_le.mpr
  apply max_le
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 1 _)
  apply least
  intro d a b
  apply ceilLog_le.mp
  exact Nat.le_trans (entry (fun j => ceilLog (δ j)) a b) (Nat.le_add_left _ _)

theorem alternate_degree (big : 2 ≤ k) (le : r ≤ k) (faith : Faithful A Whole)
    (ep : Onto G H T π) (low : 10 ≤ d) (alt : Alternating J) : d ≤ k := by
  apply degree big
  rw [← PowerHit.count (Nat.le_trans (by decide : 2 ≤ 10) low) alt]
  exact Nat.le_trans (section_size ep) (Nat.le_trans (Primitive.faith_order faith)
    (Extract.period_mono le))

theorem dominates (big : 2 ≤ k) (table : Diameters k δ)
    (le : r ≤ k) (faith : Faithful A Whole)
    (ep : Onto G H T π) (low : 10 ≤ d) (alt : Alternating J) : diam T ≤ cap δ k := by
  have h := alternate_degree big le faith ep low alt
  rw [table d low h J alt]
  exact Nat.le_trans (entry δ low h) (branches _ _).2

def Majorant (G : FinGroup n) (S : Fin 2 → Fin n) (k Δ : Nat) :=
  2 ≤ Δ ∧ ∀ {m r} {T : FinGroup m} (F : Action T r) (π : Fin n → Fin m),
    Transition G S (atDegree k) T F π →
    ∀ {H l d} {D : FinGroup l} {ρ} {J : Action D d}, Subnormal.Chain T Whole H →
      Onto T H D ρ → 10 ≤ d → Alternating J → diam D ≤ Δ

theorem majorant (big : 2 ≤ k) (table : Diameters k δ) (G : FinGroup n) (S : Fin 2 → Fin n) :
    Majorant G S k (cap δ k) := by
  refine ⟨cap_big _ _,?_⟩
  intro m r T F π p H l d D ρ J _ ep low alt
  obtain ⟨t,h,_⟩ := p.table
  exact dominates big table (Nat.le_of_eq h.1) p.faithful ep low alt

end

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_le)
open SWP.ControlGate (branches)
open SWP.CosetReader (max_le)

/-! ## One choice of the root length for all binary permutation tables -/

/-- The finite inputs left by the orbit reduction. One absolute constant
controls the seed length, for any valid upper bound on section diameters. -/
def Prepared (k r C : Nat) : Prop :=
  ∀ {n} {G : FinGroup n} {S}, Jointly G S (atDegree k) →
    ∀ Δ, Majorant G S k Δ → Reduce.Supply G S (atDegree k) k (bound C r Δ)

theorem Prepared.roots (p : Prepared k r C) (big : 2 ≤ k) (table : Diameters k δ) :
    Roots (atDegree k) k (bound C r (cap δ k)) :=
  fun joint => p joint _ (majorant big table _ _)

theorem pair (big : 2 ≤ k) (degree : k ≤ 2^r) (table : Diameters k δ)
    (input : Series.ProductInput) (p : Prepared k r C) :
    ∃ u v : Word, SIdentity k u v ∧ SWP.Balanced u v ∧ u.length = v.length ∧
      u.length ≤ bound (90+C) r (cap δ k) :=
  Reduce.all_tables big degree (cap_pos δ k) input (p.roots big table)

theorem shortest (big : 2 ≤ k) (degree : k ≤ 2^r) (table : Diameters k δ)
    (input : Series.ProductInput) (p : Prepared k r C) :
    1 ≤ hS k ∧ hS k ≤ bound (90+C) r (cap δ k) := by
  obtain ⟨u,v,h,_,eq,le⟩ := pair big degree table input p
  exact ⟨hS_pos k,Nat.le_trans ((hS_spec k).2 u v h eq) le⟩

/-! ## The base two bound for the least common identity length -/

theorem log_bound (le : L ≤ bound c r Δ) (price : ceilLog Δ ≤ M) :
    ceilLog L ≤ c*(r*r+M) := by
  apply ceilLog_le.mpr
  apply Nat.le_trans le
  apply Nat.le_trans (Nat.mul_le_mul_left (QuasiBound c r)
    (Nat.pow_le_pow_left (ceilLog_le.mp price) c))
  unfold QuasiBound
  rw [← Nat.pow_mul,Nat.mul_comm M c,← Nat.pow_add,Nat.mul_add]

theorem absorb (pos : 1 ≤ r) (c m) :
    c*(r*r+(1+m)) ≤ (2*c)*(r*r+m) := by
  have le : 1 ≤ r*r := Nat.mul_le_mul pos pos
  have a := Nat.add_le_add_right le m
  rw [Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_two,← Nat.mul_add]
  exact Nat.mul_le_mul_left c (Nat.add_le_add (Nat.le_add_right _ m) a)

theorem explicit_log (big : 2 ≤ k) (degree : k ≤ 2^r) (table : Diameters k δ)
    (input : Series.ProductInput) (p : Prepared k r C) :
    ceilLog (hS k) ≤ (90+C)*(r*r+(1+limit δ k)) :=
  log_bound (shortest big degree table input p).2 (cap_log δ k)

theorem rounded (big : 2 ≤ k) (degree : k ≤ 2^r) (table : Diameters k δ)
    (input : Series.ProductInput) (p : Prepared k r C) :
    ceilLog (hS k) ≤ (2*(90+C))*(r*r+limit δ k) :=
  Nat.le_trans (explicit_log big degree table input p)
    (absorb (Nat.le_trans (DyadicCalendar.ceilLog_positive big) (ceilLog_le.mpr degree)) _ _)

end

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_le)
open SWP.ControlGate (branches)

/-! ## Characterize the maximum without choosing a numbering of the groups -/

def Upper (k L : Nat) : Prop :=
  ∀ {n d} {T : FinGroup n} (A : Action T d), 10 ≤ d → d ≤ k →
    Alternating A → ceilLog (diam T) ≤ L

theorem minimal (table : Diameters k δ) (h : Upper k L) : limit δ k ≤ L := by
  apply least
  intro d a b
  obtain ⟨T,F,alt⟩ := Gain.alternating (Nat.le_trans (by decide : 2 ≤ 10) a)
  rw [← table d a b F alt]
  exact h F a b alt

theorem attained (δ : Nat → Nat) (low : 10 ≤ k) :
    ∃ d, 10 ≤ d ∧ d ≤ k ∧ peak δ k = δ d := by
  induction k with
  | zero => exact (Nat.not_succ_le_zero 9 low).elim
  | succ k ih =>
    rw [peak,ite_eq_left low]
    by_cases h : peak δ k ≤ δ (k+1)
    · exact ⟨_,low,Nat.le_refl _,Nat.le_antisymm (max_le h (Nat.le_refl _))
        (branches _ _).2⟩
    have s : 10 ≤ k := by
      apply Nat.le_of_not_gt
      intro g
      exact h (by rw [empty _ g];exact Nat.zero_le _)
    obtain ⟨d,a,b,c⟩ := ih s
    have le := Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact ⟨d,a,Nat.le.step b,(Nat.le_antisymm (max_le (Nat.le_refl _) le)
      (branches _ _).1).trans c⟩

end

section
open SWP.DyadicCalendar (ceilLog ceilLog_spec ceilLog_le)
open SWP.ControlGate (branches)
open SWP.CosetReader (max_le)

/-! ## The diameter term in the dyadic formulation of Corollary 2.6 -/

theorem via_upper (big : 2 ≤ k) (degree : k ≤ 2^r) (hi : Upper k L)
    (input : Series.ProductInput) (p : Prepared k r C) :
    ceilLog (hS k) ≤ (2*(90+C))*(r*r+L) := by
  obtain ⟨δ,table⟩ := diameters k
  exact Nat.le_trans (rounded big degree table input p)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (minimal table hi) _))

def Uniform (C : Nat) : Prop := ∀ k, 2 ≤ k → Prepared k (ceilLog k) C

end

end SWP.AllTables
