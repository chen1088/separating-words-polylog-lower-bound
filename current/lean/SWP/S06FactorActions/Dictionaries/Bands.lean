import SWP.S06FactorActions.Dictionaries.BandsUnits

/-! # Balancing all fields in one band at a common length -/

namespace SWP.Bands
open SWP.PositiveWalk SWP.Counting
open SWP.WordMerge (Candidate Succeeds)
open SWP.Inverse (Inputs)
open SWP.Gate (Modelled)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {a b c d e f h k j l n p q r s t u v w E K L : Nat} {G : FinGroup n} {S : Fin a → Fin n}
  {ord : Fin b → Nat} {M : ∀ i, FinGroup (ord i)}
variable {Φ : Fields}
set_option exponentiation.threshold 1000

theorem bits_ge (L) (pt : 0 < t) : L ≤ bits L t :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ pt)

def bandRate := fee+fee+fee+1
def bandCost (L : Nat) := bandRate*((L+L)*L)

theorem balance (pos : 0 < v) (scale : v*t = L) :
    fee*bits L t*(v+v+1) + bits L t ≤ bandCost L := by
  have e : bits L t * v = (L+L)*L := by
    rw [bits,Nat.mul_assoc,Nat.mul_comm t v,scale]
  have le := Nat.le_trans (Nat.le_mul_of_pos_right (bits L t) pos) (Nat.le_of_eq e)
  have f : fee * bits L t * v = fee * ((L+L)*L) := by rw [Nat.mul_assoc,e]
  rw [Nat.mul_succ,Nat.mul_add,f,bandCost,bandRate,Nat.add_mul (fee+fee+fee) 1,
    Nat.add_mul (fee+fee) fee,Nat.add_mul fee fee,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) le

theorem band_price (pos : 0 < v) (scale : v*t = L) (h : u ≤ 2^(fee*bits L t)) :
    u^(v+v+1)*2^bits L t ≤ 2^bandCost L := by
  have b := Nat.mul_le_mul_right (2^bits L t) (Nat.pow_le_pow_left h (v+v+1))
  rw [← Nat.pow_mul,← Nat.pow_add] at b
  exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (balance pos scale))

theorem Source.band (src : Source a L M) (live : 0 < a) (Φ : Fields)
    (pos : 0 < v) (pt : 0 < t) (scale : v*t = L) :
    Solved (Target a M (Band Φ L v)) (bandCost L) := by
  have small (n) (p : Band Φ L v n) : n ≤ 2^bits L t := by
    obtain ⟨q,lo,_,f⟩ := p
    exact order (Φ:=Φ) pos scale ⟨q,lo,f⟩
  obtain ⟨C,s,h⟩ := src.prepare live (bits_ge L pt) small
  obtain ⟨xs,fit,short,hit⟩ := candidates Φ a pos scale
  obtain ⟨u,e⟩ := Inverse.split_pos (show 0 < 2^bits L t from Nat.pow_pos (by decide))
  rw [← e] at short
  obtain ⟨z,le,common⟩ := Inverse.finish h.good h.short (Nat.le_of_eq fit) short
    (fun n G S x => hit n G S x.2)
  rw [e] at le
  exact ⟨z,Nat.le_trans le (band_price pos scale h.cost),common⟩

/-! ## Summing the costs of the merges in decreasing order of field size -/

def chainCost (L t : Nat) := fee*bits L t + (fee*bits L t + bandCost L)

theorem chain_step (L t : Nat) :
    chainCost L t = fee*bits L (t*2) + bandCost L := by
  rw [chainCost,bits,bits,← Nat.mul_assoc (L+L) t 2,← Nat.mul_assoc fee _ 2,
    Nat.mul_two,Nat.add_assoc]

theorem chain_ge (L t) : bandCost L ≤ chainCost L t :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem Source.across (src : Source a L M) (live : 0 < a) (Φ : Fields)
    (j : Nat) (pos : 0 < v) (scale : v*2^j = L) :
    Solved (Target a M (Above Φ L v)) (chainCost L (2^j)) := by
  induction j generalizing v with
  | zero =>
    have low : v = L := (Nat.mul_one v).symm.trans scale
    have narrow := src.band live Φ pos (by decide : 0 < 2^0) scale
    apply (narrow.weaken (chain_ge _ _)).restrict
    rintro n G S ⟨h,q,lo,fit⟩
    refine ⟨h,q,lo,?_,fit⟩
    apply Nat.lt_of_le_of_lt fit.small
    rw [← low,Nat.pow_add]
    have big := src.big (k:=v) (Nat.le_of_eq low.symm)
    exact Nat.lt_of_lt_of_le (by
      have e := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2)
        (show 0 < 2^v from Nat.pow_pos (by decide))
      rw [Nat.mul_one] at e
      exact e) (Nat.mul_le_mul_left _ big)
  | succ j ih =>
    rw [Nat.pow_succ] at scale ⊢
    have new : (v+v)*2^j = L := by
      rw [Nat.add_mul,← Nat.mul_two,Nat.mul_assoc]
      exact scale
    have p : 0 < 2^j*2 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have right := ih (Nat.add_pos_left pos _) new
    have left := (src.band live Φ pos p scale).weaken (chain_ge L (2^j))
    obtain ⟨C,s,h⟩ := src.prepare live (bits_ge L p)
      (fun _ => order (Φ:=Φ) pos scale)
    have u := h.join left right
    rw [chain_step] at u
    apply u
    rintro n G S ⟨g,q,lo,fit⟩
    rcases Nat.lt_or_ge q (2^(v+v)) with lt|ge
    · exact Or.inl ⟨g,q,lo,lt,fit⟩
    exact Or.inr ⟨g,q,ge,fit⟩

/-! ## Joining the polynomial-order family to all dyadic bands -/

def Family (Φ : Fields) (L n : Nat) := n ≤ 2^L ∨ Above Φ L 1 n

def rate := fee*2 + (Inverse.orderScale 1 + (fee*2+(fee*2+bandRate*2)))

theorem top_price (L : Nat) :
    fee*bits L L + (Inverse.orderScale 1*(L*L) + chainCost L L) = rate*(L*L) := by
  have twice : (L+L)*L = 2*(L*L) := by rw [Nat.add_mul,Nat.two_mul]
  rw [chainCost,bits,bandCost,twice,rate,Nat.add_mul (fee*2),
    Nat.add_mul (Inverse.orderScale 1),Nat.add_mul (fee*2) (_+_),
    Nat.add_mul (fee*2) (bandRate*2),Nat.mul_assoc fee 2,Nat.mul_assoc bandRate 2]

theorem Source.top (src : Source a L M) (Φ : Fields) (dyadic : L = 2^j) :
    Solved (Target a M (Family Φ L)) (rate*(L*L)) := by
  by_cases live : 0 < a
  · have large := bits_ge L src.pos
    have e : 1*2^j = L := (Nat.one_mul _).trans dyadic.symm
    have right := src.across live Φ j (Nat.succ_pos 0) e
    rw [← dyadic] at right
    have cap (n) (p : Family Φ L n) : n ≤ 2^bits L L := by
      rcases p with le|ab
      · exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) large)
      exact order (Nat.succ_pos 0) (Nat.one_mul L) ab
    obtain ⟨C,s,h⟩ := src.prepare live large cap
    rw [← top_price]
    apply h.join (src.bottom.weaken (Nat.le_add_right _ _))
      (right.weaken (Nat.le_add_left _ _))
    rintro n G S ⟨p,q⟩
    exact q.elim (fun l => Or.inl ⟨p,l⟩) (fun r => Or.inr ⟨p,r⟩)
  exact ⟨0,Nat.pow_pos (by decide),fun _ => [],fun _ => rfl,fun _ _ _ _ i =>
    (live (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim⟩

/-! ## The numerical model inputs and the common length after rounding -/

def Eligible (Φ : Fields) (K h : Nat) (G : FinGroup n) :=
  n ≤ K^h ∨ ∃ q d, 2 ≤ q ∧ 0 < d ∧ q^d ≤ K^h ∧
    ∃ R, Φ q = some R ∧ @SectionOf n (Fin q) R G d

def Allowed (a : Nat) (M : ∀ i, FinGroup (ord i)) : Inputs a :=
  fun n G S => (∀ i, S i = G.one) ∨ Inverse.Order a M n G S

def height (K h : Nat) := 2^(ceilLog ((h+1)*ceilLog K))
def scale (h : Nat) := rate*((2*(h+1))*(2*(h+1)))

theorem height_pos (K h : Nat) : 0 < height K h := Nat.pow_pos (by decide)

theorem covers (K h : Nat) : K^h ≤ 2^height K h := by
  have u := Nat.pow_le_pow_left (ceilLog_spec K).1 h
  rw [← Nat.pow_mul,Nat.mul_comm (ceilLog K)] at u
  exact Nat.le_trans u (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ h)) (ceilLog_spec _).1))

theorem height_bound (big : 2 ≤ K) (h) :
    rate*(height K h * height K h) ≤ scale h * (ceilLog K * ceilLog K) := by
  have u := DyadicCalendar.ceilLog_upper (Nat.mul_pos (Nat.succ_pos h) (DyadicCalendar.ceilLog_positive big))
  rw [← Nat.mul_assoc] at u
  rw [scale,Nat.mul_assoc rate,Label.swap (2*(h+1)) (2*(h+1))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul u u)

theorem Eligible.price (e : Eligible Φ K h G) : Family Φ (height K h) n := by
  rcases e with small|⟨q,d,big,pos,fit,R,name,sub⟩
  · exact Or.inl (Nat.le_trans small (covers _ _))
  exact Or.inr ⟨q,big,d,pos,Nat.le_trans fit (covers _ _),R,name,G,sub⟩

theorem classify (each : ∀ i, Eligible Φ K h (M i)) (model : Modelled M G) :
    Family Φ (height K h) n := by
  obtain ⟨i,π,ep,inj⟩ := model
  have e := Nat.le_antisymm (SimultaneousLinear.count π inj)
    (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt) (quotient ep))
  rw [e]
  exact (each i).price

theorem trivial_eval (e : ∀ i, S i = G.one) (w : PositiveWord a) :
    evalPositive G S w = G.one := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalPositive,e,ih,G.one_mul]

theorem include_trivial (h : Solved (Inverse.Order a M) k) : Solved (Allowed a M) k := by
  obtain ⟨v,u,P,len,good⟩ := h
  refine ⟨v,u,P,len,?_⟩
  intro n G S p i
  rcases p with silent|gen
  · rw [trivial_eval silent,silent,← G.mul_one (G.inv G.one),G.inv_mul]
  exact good n G S gen i

theorem uniform (big : 2 ≤ K) (letters : a ≤ K^h) (few : b ≤ K^h)
    (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)) (two : ∀ i, Readout.Two (M i))
    (ore : ∀ i, Mixed.Ore (M i)) (each : ∀ i, Eligible Φ K h (M i)) :
    Inverse.Uniform (Allowed a M) (scale h) (ceilLog K) := by
  have src : Source a (height K h) M := ⟨height_pos _ _,Nat.le_trans letters (covers _ _),
    Nat.le_trans few (covers _ _),simple,two,ore⟩
  have h := (src.top Φ rfl).weaken (height_bound big _)
  exact include_trivial (h.restrict (fun _ _ _ p => ⟨p,classify each p.1⟩))

section
open SWP.OrbitBudget (Fee Different)
open SWP.ModelBounds (ListInput Second AltFamily)
open SWP.Degree (DegreeInput OrderInput)
variable {F : Degree.Family} {Alt : AltFamily}

/-! ## Passing from absolute rank and the defining field to the matrix field -/

/-- The classical part of the classification input, using one numbered field
for each field size. It permits the unitary field of size q². -/
def ClassicalModels (F : Degree.Family) (Φ : Fields) :=
  ∀ n (G : FinGroup n) r q, F G r q → 9 ≤ r →
    ∃ p d, 2 ≤ p ∧ p ≤ q^2 ∧ 0 < d ∧ d ≤ 3*r ∧
    ∃ R, Φ p = some R ∧ @SectionOf n (Fin p) R G d

def modelExp (E u c : Nat) := ceilLog (E + period 9) + (u*(c*8)+u*6)

theorem matrix_size (big : 2 ≤ q) (field : p ≤ q^2) (dim : d ≤ 3*r) (le : q^r ≤ K^u) :
    p^d ≤ K^(u*6) := by
  have pos : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have h := Nat.le_trans (Nat.pow_le_pow_left field d)
    (Nat.pow_le_pow_right (Nat.pow_pos pos) dim)
  rw [← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm (2*3) r,
    Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_left le 6)
    (Nat.le_of_eq (Nat.pow_mul _ _ _).symm))

theorem small_rank (big : 2 ≤ K) (le : q^r ≤ K^u) (fit : r ≤ 8)
    (h : n ≤ q^(c*r^2)) : n ≤ K^(u*(c*8)) := by
  rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm (c*r) r,Nat.pow_mul] at h
  have b := Nat.le_trans h (Nat.pow_le_pow_left le (c*r))
  rw [← Nat.pow_mul] at b
  exact Nat.le_trans b (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit)))

theorem Eligible.weaken (h : Eligible Φ K u G) (pos : 0 < K) (le : u ≤ w) :
    Eligible Φ K w G := by
  rcases h with small|⟨q,d,big,p,fit,e⟩
  · exact Or.inl (Nat.le_trans small (Nat.pow_le_pow_right pos le))
  exact Or.inr ⟨q,d,big,p,Nat.le_trans fit (Nat.pow_le_pow_right pos le),e⟩

theorem eligible (names : ListInput F Alt f E) (degree : DegreeInput F u)
    (orders : OrderInput F c) (linear : ClassicalModels F Φ) (big : 2 ≤ K)
    (z : Fee) (fit : z.degree ≤ K) (family : Second Alt z.model) :
    Eligible Φ K (modelExp E u c) z.model.group := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  rcases ModelBounds.second_cases names z.model family with small|⟨r,q,_,pq,lie⟩
  · apply Or.inl
    exact Nat.le_trans small (Nat.le_trans (ceilLog_spec _).1
      (Nat.le_trans (Nat.pow_le_pow_left big _) (Nat.pow_le_pow_right pos (Nat.le_add_right _ _))))
  have le := Nat.le_trans (degree.2 lie _ (ModelBounds.faithful z)) (Nat.pow_le_pow_left fit _)
  rcases Nat.lt_or_ge r 9 with short|hi
  · exact Or.inl (Nat.le_trans (small_rank big le (Nat.le_of_lt_succ short) (orders lie))
      (Nat.pow_le_pow_right pos (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))))
  obtain ⟨p,d,large,f,pd,dim,h⟩ := linear _ _ _ _ lie hi
  exact Or.inr ⟨p,d,large,pd,Nat.le_trans (matrix_size pq f dim le)
    (Nat.pow_le_pow_right pos (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))),h⟩

/-! ## Proposition 6.29, simultaneous inverses in the second family -/

def exponent (h f E u c : Nat) := h + (u+1+(u+1)+f) + modelExp E u c

theorem models (names : ListInput F Alt f E) (degree : DegreeInput F u)
    (orders : OrderInput F c) (linear : ClassicalModels F Φ) (big : 2 ≤ K)
    (letters : a ≤ K^h) (Z : Fin b → Fee) (fit : ∀ i, (Z i).degree ≤ K)
    (distinct : ∀ i j, i ≠ j → Different (Z i).model (Z j).model)
    (family : ∀ i, Second Alt (Z i).model) (two : ∀ i, Readout.Two (Z i).model.group)
    (ore : ∀ i, Mixed.Ore (Z i).model.group) :
    Inverse.Uniform (Allowed a (fun i => (Z i).model.group))
      (scale (exponent h f E u c)) (ceilLog K) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have many := ModelBounds.models names degree big Z fit distinct
  have width : h ≤ exponent h f E u c :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have few : u+1+(u+1)+f ≤ exponent h f E u c :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  exact uniform big (Nat.le_trans letters (Nat.pow_le_pow_right pos width))
    (Nat.le_trans many (Nat.pow_le_pow_right pos few)) (fun i => (Z i).model.simple) two ore
    (fun i => (eligible names degree orders linear big _ (fit i) (family i)).weaken pos
      (Nat.le_add_left _ _))

/-- The coefficient is fixed before K, the alphabet and the choice of
representatives. All generating and trivial assignments use exactly
the same length for every letter. -/
theorem inversion (names : ∃ f E, ListInput F Alt f E) (degree : ∃ u, DegreeInput F u)
    (orders : ∃ c, OrderInput F c) (linear : ClassicalModels F Φ)
    (two : ∀ z : Schedule.Model, Readout.Two z.group)
    (ore : ∀ z : Schedule.Model, Mixed.Ore z.group) (h : Nat) :
    ∃ C, ∀ K a b, 2 ≤ K → a ≤ K^h → ∀ Z : Fin b → Fee, (∀ i, (Z i).degree ≤ K) →
      (∀ i j, i ≠ j → Different (Z i).model (Z j).model) →
      (∀ i, Second Alt (Z i).model) →
      ∃ u, u+1 ≤ 2^(C*(ceilLog K * ceilLog K)) ∧
      ∃ P : Candidate a, (∀ i, (P i).length = u) ∧
        ∀ n (G : FinGroup n) S, Allowed a (fun i => (Z i).model.group) n G S →
          Succeeds G S P := by
  obtain ⟨f,E,na⟩ := names
  obtain ⟨u,deg⟩ := degree
  obtain ⟨c,ord⟩ := orders
  refine ⟨scale (exponent h f E u c),?_⟩
  intro K a b big letters Z fit distinct family
  obtain ⟨l,cost,P,len,ok⟩ := models na deg ord linear big letters Z fit distinct family
    (fun i => two _) (fun i => ore _)
  refine ⟨l,cost,P,len,?_⟩
  intro n G S allowed i
  rw [ok n G S allowed i,G.mul_inv]

end

end SWP.Bands
