import SWP.S06FactorActions.Dictionaries.LocalActionsList

/-! # One scale for the alternating diameter parameter and all second-family orders -/

namespace SWP.LocalActions
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Support (Action)
open SWP.CosetWords (SignedGenerates diam)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r K D u h j t q s e w R p : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin 2 → Fin n} {H : Fin n → Prop} {F : Action G b} {σ : Fin n → Fin b → Fin m → Fin m}
  {y : Fin n} {z : Fin m}
set_option exponentiation.threshold 1000
open SWP.AltInvert (Dictionary Small val)
variable {ord : Fin s → Nat} {V : ∀ i, FinGroup (ord i)} {W : Dictionary 2 r}

section
open SWP.OrbitBudget (Fee Different)
open SWP.ModelBounds (AltFamily ListInput)
open SWP.Degree (DegreeInput OrderInput)
variable {C E Δ : Nat} {Ξ : Degree.Family} {Alt : AltFamily}

def price (K Δ : Nat) := ceilLog K * ceilLog K + ceilLog (Δ+1)

def exponent (h f u E C : Nat) :=
  h + (u+1+(u+1)+f) + (ModelBounds.coefficient E C u * 2) + 1

theorem scale (big : 2 ≤ K) (Δ : Nat) : K ≤ 2^price K Δ := by
  have h := Nat.le_mul_of_pos_right (ceilLog K) (DyadicCalendar.ceilLog_positive big)
  exact Nat.le_trans (ceilLog_spec _).1 (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans h (Nat.le_add_right _ _)))

theorem delta (K h Δ : Nat) : Δ ≤ (2^price K Δ)^(h+1) := by
  apply Nat.le_trans (Nat.le_succ _)
  apply Nat.le_trans (ceilLog_spec _).1
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem order (z : Fee) (fit : z.degree ≤ K) : z.model.size ≤ 2^(K^2) :=
  Nat.le_trans (ModelBounds.order_bound z)
    (Nat.le_trans (ModelBounds.factorial_mono fit) (OrbitAction.factorial K))

theorem diameter (names : ListInput Ξ Alt f E) (degree : DegreeInput Ξ u)
    (orders : OrderInput Ξ C) (z : Fee) (fit : z.degree ≤ K)
    (alt : ∀ d, 10 ≤ d → Alt z.model d → diam z.model.group ≤ Δ) (h : Nat) :
    diam z.model.group ≤ (2^price K Δ)^(exponent h f u E C) := by
  by_cases low : diam z.model.group ≤ Δ
  · exact Nat.le_trans low (delta _ _ _)
  have family : ModelBounds.Second Alt z.model := fun d big ha => low (alt d big ha)
  have size := Successive.order_price z (ModelBounds.second_order names degree orders family)
  have len : diam z.model.group ≤ z.model.size-1 :=
    (CosetWords.diam_spec _ _).mpr (fun _ g => Powers.cayley_short g)
  apply Nat.le_trans (Nat.le_trans len (Nat.sub_le _ _))
  apply Nat.le_trans size
  have lg := (ceilLog_spec z.degree).2 _ (Nat.le_trans fit (ceilLog_spec K).1)
  rw [← Nat.pow_mul,Nat.mul_comm (price K Δ)]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
      (Nat.le_trans (Nat.mul_le_mul lg lg) (Nat.le_add_right _ _)))

end

section
open SWP.OrbitPull (Node)
variable {A : FinGroup a} {P : FinGroup p} {ψ : Fin n → Fin a} {θ : Fin n → Fin p}
  {o : Node G H A ψ P θ} {Y : Fin l → Fin o.d}

/-! ## Pass the binary list to the enlarged alphabet and discharge the basic sampling cases -/

theorem Works.alternating [DecidablePred H] (w : Works K R V W) (ok : Scene K S o)
    (model : Gate.Modelled V o.T) {U : Action o.T d} (big : 10 ≤ d) (fit : d ≤ K)
    (alt : Pure.Alternating U) (list : Cycles.Listing U Y) (price : K^10 ≤ R) :
    Triples.Raw o.F o.σ (val G S W) o.T Y :=
  w _ _ _ _ G H A ψ P θ S o Y ok model (LocalActions.alternating big fit alt list price)

theorem Works.enlarged [DecidablePred H] (w : Works K R V W) (ok : Scene K S o)
    (model : Gate.Modelled V o.T) {U : Action o.T d} (big : 10 ≤ d) (fit : d ≤ K)
    (alt : Pure.Alternating U) (list : Cycles.Listing U Y) (price : K^10 ≤ R)
    {X : Fin c → Fin n} (gen : SignedGenerates G X) {D : Dictionary c r}
    (eq : ∀ i, val G X D i = val G S W i) : Successive.Raw D X o d := by
  refine ⟨big,gen,l,U,Y,alt,list,?_⟩
  intro i j y
  obtain ⟨t,p⟩ := w.alternating ok model big fit alt list price i j y
  refine ⟨t,?_⟩
  rw [eq]
  exact p

end

section
open SWP.OrbitBudget (Fee Different)
open SWP.ModelBounds (AltFamily ListInput)
open SWP.Degree (DegreeInput OrderInput)
variable {C E Δ : Nat} {Ξ : Degree.Family} {Alt : AltFamily}

/-! ## Lemma 6.23. A polynomial list for all local actions -/

theorem explicit (names : ListInput Ξ Alt f E) (degree : DegreeInput Ξ u)
    (orders : OrderInput Ξ C) (big : 2 ≤ K) (Z : Fin s → Fee)
    (fit : ∀ i, (Z i).degree ≤ K)
    (distinct : ∀ i j, i ≠ j → Different (Z i).model (Z j).model)
    (alt : ∀ i d, 10 ≤ d → Alt (Z i).model d → diam (Z i).model.group ≤ Δ) (h : Nat) :
    let e := exponent h f u E C
    ∃ r, r ≤ K^(countPower e) ∧ ∃ W : Dictionary 2 r,
      (∀ i, 0 < (W i).length) ∧ Small W (2^(wordPower e*price K Δ)) ∧
        Works K (K^h) (fun i => (Z i).model.group) W := by
  let e := exponent h f u E C
  have pk := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have pr := Nat.pow_pos (n:=h) pk
  have le : h ≤ e := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have le' : u+1+(u+1)+f ≤ e := Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have small := Nat.pow_le_pow_right pk le
  have few := Nat.le_trans (ModelBounds.models names degree big Z fit distinct)
    (Nat.pow_le_pow_right pk le')
  obtain ⟨W,non,len,works⟩ := dictionary (fun i => order _ (fit i))
    (fun i => diameter names degree orders (Z i) (fit i) (alt i) h) pk pr
  have q := scale big Δ
  have time := word_bound (Nat.le_trans big q) q
    (Nat.le_trans small (Nat.pow_le_pow_left q _)) (Nat.le_refl _)
  rw [← Nat.pow_mul 2 (price K Δ) (wordPower e),Nat.mul_comm (price K Δ) (wordPower e)] at time
  exact ⟨_,count_bound big small few,W,non,fun i => Nat.le_trans (len i) time,works⟩

/-- The model diameter parameter and the sampling exponent are separated.
The same W works for every action of a represented type and every probe list
with a suitable sampling power. No minimum over an empty family is needed. -/
theorem local_actions (names : ∃ f E, ListInput Ξ Alt f E) (degree : ∃ u, DegreeInput Ξ u)
    (orders : ∃ C, OrderInput Ξ C) (h : Nat) :
    ∃ c d, ∀ K Δ s, 2 ≤ K → ∀ Z : Fin s → Fee,
      (∀ i, (Z i).degree ≤ K) →
      (∀ i j, i ≠ j → Different (Z i).model (Z j).model) →
      (∀ i t, 10 ≤ t → Alt (Z i).model t → diam (Z i).model.group ≤ Δ) →
      ∃ r, r ≤ K^c ∧ ∃ W : Dictionary 2 r,
        (∀ i, 0 < (W i).length) ∧
        Small W (2^(d*(ceilLog K*ceilLog K+ceilLog (Δ+1)))) ∧
        Works K (K^h) (fun i => (Z i).model.group) W := by
  obtain ⟨f,E,na⟩ := names
  obtain ⟨u,deg⟩ := degree
  obtain ⟨C,ord⟩ := orders
  exact ⟨countPower (exponent h f u E C),wordPower (exponent h f u E C),
    fun _ _ _ big Z fit dist alt => explicit na deg ord big Z fit dist alt h⟩

end

end SWP.LocalActions
