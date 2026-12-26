import SWP.S06FactorActions.Dictionaries.AltLoops
import SWP.S06FactorActions.Models.ModelBounds
import SWP.S03GroupWords.Classical.SimultaneousLinear
import SWP.S06FactorActions.Orbits.RepeatedValues

/-! # Killing point orders with a common multiple of their odd parts -/

namespace SWP.Successive
open SWP.PositiveWalk SWP.Section
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small)
open SWP.AltLoops (Preserves reading product)
open SWP.Affine (gp gp_add gp_mul gp_one gp_mem)
open SWP.SimultaneousLinear (Multiple)
open SWP.OrbitPull (Node)

section
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j k t q s e w L M R C B : Nat} {G : FinGroup n}
  {T : FinGroup m} {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b}
  {A : Action T d} {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {I J : Dictionary a a}
set_option exponentiation.threshold 1000
open SWP.Valuation (vp vp_size vp_exact pow_divides)
open SWP.Periods (dvd_mul_left)

theorem epi_power (ep : SimpleQuotients.Epi G T ψ) (x e) :
    ψ (gp G x e) = gp T (ψ x) e := by
  induction e with
  | zero => exact ep.one
  | succ e ih => rw [gp,ep.map_mul,ih]; rfl

theorem hom_power {π : Fin n → Fin m} (sub : FiniteSubgroup G H)
    (hom : Hom G H T π) (hx : H x) (e) : π (gp G x e) = gp T (π x) e := by
  induction e with
  | zero => exact hom.one sub
  | succ e ih => rw [gp,hom _ _ (gp_mem sub hx e) hx,ih]; rfl

theorem cycle_dvd {i : Fin b} {p : Fin (b+1)} (c : Clique.Round F x i p)
    (fix : F.act (gp G x e) i = i) : p.val ∣ e := by
  obtain ⟨u,v,eq,lt⟩ := Affine.remainder c.pos e
  have h : Clique.visit F x i e = i := fix
  rw [eq,c.repeat] at h
  have z := c.unique _ _ lt c.pos (h.trans (F.one _).symm)
  rw [z,Nat.add_zero] at eq
  exact ⟨_,eq⟩

/-- A witness may be the exact point order. Any annihilating
exponent whose odd part divides M suffices. -/
def OddPart (P : FinGroup f) (z : Fin f) (M : Nat) :=
  ∃ e, 0 < e ∧ gp P z e = P.one ∧ ∃ u, e = 2^(vp 2 e)*u ∧ u ∣ M

theorem point_divides (pos : 0 < e) (dv : j ∣ e) (fit : j ≤ 2^L)
    (eq : e = 2^(vp 2 e)*u) (mult : u ∣ M) : j ∣ 2^L*M := by
  have pj := Periods.dvd_positive pos dv
  obtain ⟨v,f,_⟩ := vp_exact (by decide : 1 < 2) pj
  have le := Outer.exp_cancel (Nat.le_trans (vp_size (by decide : 1 < 2) pj) fit)
  have odd := Nat.dvd_trans (Segment.odd_factor pos dv eq f) mult
  have two := dvd_mul_left (pow_divides 2 le) v
  rw [Nat.mul_comm v (2^_),← f,Nat.mul_comm v] at two
  exact Nat.dvd_trans two (dvd_mul_left odd _)

def point (L M : Nat) := 2^(L+L)*M

theorem points (p : Node G H T ψ P θ) (fit : p.b ≤ K*K) (bits : K ≤ 2^L)
    (odd : OddPart P (θ x) M) : θ (gp G x (point L M)) = P.one := by
  obtain ⟨e,pos,eq,u,h,dv⟩ := odd
  apply (p.fixed _).mpr
  intro i
  obtain ⟨q,c⟩ := Clique.period p.F x i
  rw [← epi_power p.point] at eq
  have div := cycle_dvd c ((p.fixed _).mp eq i)
  have le : q.val ≤ 2^(L+L) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt_succ q.isLt) (Nat.le_trans fit (Nat.mul_le_mul bits bits))
  exact Segment.repeat_fix (A:=p.F) (g:=x) c.close (point_divides pos div le h dv)

theorem small_power (F : Action G b) (faith : Counting.Faithful F CosetWords.Whole)
    (fit : b ≤ L) (mult : Multiple L c) (x) : gp G x c = G.one := by
  apply faith _ trivial
  intro i
  obtain ⟨q,z⟩ := Clique.period F x i
  exact Segment.repeat_fix (A:=F) (g:=x) z.close
    (mult.2 _ z.pos (Nat.le_trans (Nat.le_of_lt_succ q.isLt) fit))

end

section
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j k t q s e w L M R C B : Nat} {G : FinGroup n}
  {T : FinGroup m} {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b}
  {A : Action T d} {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

/-! ## A short return to the inner automorphisms on every fixed point -/

theorem stays (p : Node G H T ψ P θ) (fixed : θ x = P.one) (j) :
    θ (gp G x j) = P.one := by
  rw [epi_power p.point,fixed,Mixed.gp_unit]

def Inner (p : Node G H T ψ P θ) (x : Fin n) (i : Fin p.b) :=
  ∃ z, ∀ t, p.σ x i t = conjugate p.T z t

theorem collision (p : Node G H T ψ P θ) (fixed : θ x = P.one) (i : Fin p.b)
    {u v : Nat} (lt : u < v) (le : v ≤ t) {f : Fin p.d → Fin p.d} {z w}
    (a : ∀ y, p.σ (gp G x u) i y = conjugate p.T z (f y))
    (b : ∀ y, p.σ (gp G x v) i y = conjugate p.T w (f y)) :
    ∃ e, 0 < e ∧ e ≤ t ∧ Inner p (gp G x e) i := by
  obtain ⟨l,h⟩ := gap lt
  have e : l+1+u = v := by rw [Nat.add_comm (l+1),Nat.add_comm l,← Nat.add_assoc]; exact h
  have small := Nat.le_trans (Nat.le_add_right (l+1) u) (Nat.le_trans (Nat.le_of_eq e) le)
  refine ⟨l+1,Nat.succ_pos _,small,p.T.mul w (p.T.inv z),?_⟩
  intro y
  obtain ⟨s,rfl⟩ := (p.wreath.auto (gp G x u) i).onto y
  have eq := b s
  rw [← e,gp_add,p.wreath.mul,(p.fixed _).mp (stays p fixed u)] at eq
  rw [eq,a,conjugate_mul,← conjugate_mul p.T (p.T.inv z),p.T.inv_mul,conjugate_one]

theorem outer_period (p : Node G H T ψ P θ) (fixed : θ x = P.one) (i : Fin p.b)
    {R : Fin t → Fin p.d → Fin p.d} (cover : Outer.Covers p.T R) :
    ∃ e, 0 < e ∧ e ≤ t ∧ Inner p (gp G x e) i := by
  let name := fun (j : Fin (t+1)) (k : Fin t) =>
    ∃ z, ∀ y, p.σ (gp G x j.val) i y = conjugate p.T z (R k y)
  obtain ⟨g,h⟩ := CosetWords.finite_selection name
    (fun j => cover _ (p.wreath.auto (gp G x j.val) i))
  rcases Parameters.duplicate g with no|⟨u,v,ne,e⟩
  · exact False.elim (Nat.not_succ_le_self _ no)
  obtain ⟨z,a⟩ := h u
  obtain ⟨w,b⟩ := h v
  rw [e] at a
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h) : u.val ≠ v.val) with lt|gt
  · exact collision p fixed i lt (Nat.le_of_lt_succ v.isLt) a b
  exact collision p fixed i gt (Nat.le_of_lt_succ u.isLt) b a

theorem amplify (p : Node G H T ψ P θ) (fixed : θ x = P.one) {i}
    (inner : Inner p (gp G x e) i) (dv : e ∣ c) : Inner p (gp G x c) i := by
  obtain ⟨j,rfl⟩ := dv
  obtain ⟨z,h⟩ := inner
  refine ⟨gp p.T z j,?_⟩
  induction j with
  | zero =>
    intro y
    rw [Nat.mul_zero,gp,gp,p.wreath.one,conjugate_one]
  | succ j ih =>
    intro y
    rw [Nat.mul_succ,gp_add,p.wreath.mul,(p.fixed _).mp (stays p fixed e),ih,h,← conjugate_mul]
    rfl

/-! ## Passing from the point kernel to the product of the simple factors -/

theorem to_product [DecidablePred H] (p : Node G H T ψ P θ) (fixed : θ x = P.one)
    (deg : Degree p.T d) (le : d ≤ 2^L) (input : Outer.OuterDegreeInput p.T)
    (mult : Multiple (L*3) c) : product ψ H (gp G x c) := by
  obtain ⟨t,bound,r,cover⟩ := input p.coord.simple d deg
  have small : t ≤ L*3 := by
    apply Outer.exp_cancel
    rw [Nat.pow_mul]
    exact Nat.le_trans bound (Nat.pow_le_pow_left le _)
  have all (i) : Inner p (gp G x c) i := by
    obtain ⟨e,pos,fit,inner⟩ := outer_period p fixed i cover
    exact amplify p fixed inner (mult.2 e pos (Nat.le_trans fit small))
  obtain ⟨u,h⟩ := CosetWords.finite_selection (fun i z => ∀ y, p.σ (gp G x c) i y =
    conjugate p.T z y) all
  obtain ⟨y,hy,eq⟩ := p.coord.joint u
  refine ⟨y,hy,(p.identify (stays p fixed c) hy ?_).symm⟩
  intro i z
  rw [eq,h]

theorem product_power (p : Node G H T ψ P θ) (hx : product ψ H x) (e) :
    product ψ H (gp G x e) :=
  gp_mem (AltLoops.normal p.action (Triples.normal p.coord)).1 hx e

theorem annihilate (p : Node G H T ψ P θ) (hx : product ψ H x)
    (kill : ∀ z, gp p.T z e = p.T.one) : ψ (gp G x e) = T.one := by
  obtain ⟨y,hy,eq⟩ := hx
  rw [epi_power p.action,← eq,← epi_power p.action]
  apply (p.kernel _).mpr
  intro i z hz
  have sub := p.coord.normal.group
  have hom : Hom G H p.T (p.π i) := (p.coord.onto i).mul
  rw [hom.conj sub (gp_mem sub hy e) hz,hom_power sub hom hy,kill,conjugate_one]

theorem unlisted (p : Node G H T ψ P θ) (hx : product ψ H x) (deg : Degree p.T d)
    (small : d ≤ L) (mult : Multiple (L*3) c) : ψ (gp G x c) = T.one := by
  obtain ⟨k,min,faith⟩ := Degree.least_faithful p.coord.simple.2
    (Coord.nonidentity p.coord.simple)
  obtain ⟨A,h⟩ := faith.1
  have fit := Nat.le_trans (min.minimum.2 _ deg) small
  exact annihilate p hx (small_power A h
    (Nat.le_trans fit (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))) mult)

theorem listed (p : Node G H T ψ P θ) (hx : product ψ H x) (div : p.d ∣ e) :
    ψ (gp G x e) = T.one := by
  apply annihilate p hx
  obtain ⟨j,rfl⟩ := div
  intro z
  rw [gp_mul,Mixed.period,Mixed.gp_unit]

/-! ## Positive words for raising any error to one prescribed power -/

def raise (e : Nat) (I : Dictionary a a) : Dictionary a a :=
  fun i => I i ++ WordMerge.copies (Loops.err I i) (e-1)

def error (G : FinGroup n) (S : Fin a → Fin n) (I : Dictionary a a) (i) :=
  G.mul (S i) (evalPositive G S (I i))

theorem value (G : FinGroup n) (S : Fin a → Fin n) (I : Dictionary a a)
    (pos : 0 < e) (i) : error G S (raise e I) i = gp G (error G S I i) e := by
  cases e with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ j =>
    change G.mul (S i) (evalPositive G S (I i ++ WordMerge.copies (Loops.err I i) j)) =
      gp G (error G S I i) (j+1)
    rw [word_eval_append,Inverse.copies_eval,← G.mul_assoc,Nat.add_comm j 1,gp_add,gp_one]
    rfl

theorem length (I : Dictionary a a) (pos : 0 < e) (i) :
    ((raise e I) i).length + 1 = e*((I i).length+1) := by
  cases e with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ j =>
    change (I i ++ WordMerge.copies (Loops.err I i) j).length + 1 = _
    rw [List.length_append,WordMerge.copies_length,Nat.add_right_comm,
      Nat.succ_mul,Nat.add_comm]
    rfl

def Short (I : Dictionary a a) (u : Nat) := ∀ i, (I i).length + 1 ≤ 2^u

theorem Short.small (len : Short I u) : Small I (2^u) :=
  fun i => Nat.le_trans (Nat.le_succ _) (len i)

theorem raised (pos : 0 < e) (price : e ≤ 2^v) (len : Short I u) :
    Short (raise e I) (u+v) := by
  intro i
  rw [length I pos,Nat.mul_comm e,Nat.pow_add]
  exact Nat.mul_le_mul (len i) price

theorem preserves (pos : 0 < e) (I : Dictionary a a) : Preserves I (raise e I) := by
  intro n G S N sub err i
  change N (error G S (raise e I) i)
  rw [value G S I pos]
  exact gp_mem sub.1 (err i) e

theorem trans {B : Dictionary a a} (a : Preserves I J) (b : Preserves J B) :
    Preserves I B := fun n G S N h err => b n G S N h (a n G S N h err)

theorem refl (I : Dictionary a a) : Preserves I I := fun _ _ _ _ _ e => e

theorem project (ep : SimpleQuotients.Epi G T ψ) (S : Fin a → Fin n) (I : Dictionary a a) (i) :
    ψ (error G S I i) = error T (reading ψ S) I i := by
  rw [error,ep.map_mul,AltLoops.evaluate ep]; rfl

end

section
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j k t q s e w L M R C B : Nat} {G : FinGroup n}
  {T : FinGroup m} {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b}
  {A : Action T d} {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

/-! ## A common power for the point, outer and small-degree actions -/

def base (L M c : Nat) := point L M * c * c

def clock (h : Nat) := 2+h+4*3+4*3

structure Timing (L M c h : Nat) : Prop where
  mult : Multiple (L*3) c
  pos : 0 < base L M c
  price : base L M c ≤ 2^(clock h * L)

theorem timing (pm : 0 < M) (size : M ≤ 2^(h*L)) :
    ∃ c, Timing L M c h := by
  obtain ⟨c,mult,le⟩ := SimultaneousLinear.common (L*3)
  have pos : 0 < point L M := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  refine ⟨c,mult,Nat.mul_pos (Nat.mul_pos pos mult.1) mult.1,?_⟩
  have total := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_refl (2^(L+L))) size) le) le
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at total
  rw [clock,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.two_mul,Nat.mul_assoc,
    Nat.mul_comm 3 L]
  exact total

structure Ready (K M d : Nat) (S : Fin a → Fin n) (I : Dictionary a a)
    (p : Node G H T ψ P θ) : Prop where
  fit : p.b ≤ K*K
  degree : Degree p.T d
  bound : d ≤ K
  input : Outer.OuterDegreeInput p.T
  odd : ∀ i, OddPart P (θ (error G S I i)) M

variable {p : Node G H T ψ P θ}

theorem Ready.reduced [DecidablePred H] (ok : Ready K M d S I p) (bits : K ≤ 2^L)
    (time : Timing L M c h) (i) :
    product ψ H (gp G (error G S I i) (point L M * c)) := by
  rw [gp_mul]
  exact to_product p (points p ok.fit bits (ok.odd i)) ok.degree
    (Nat.le_trans ok.bound bits) ok.input time.mult

theorem Ready.errors [DecidablePred H] (ok : Ready K M d S I p) (bits : K ≤ 2^L)
    (time : Timing L M c h) : Loops.Errors G S (product ψ H) (raise (base L M c) I) := by
  intro i
  change product ψ H (error G S (raise _ I) i)
  rw [value G S I time.pos,base,gp_mul]
  exact product_power p (ok.reduced bits time i) _

theorem Ready.killed [DecidablePred H] (ok : Ready K M d S I p) (bits : K ≤ 2^L)
    (time : Timing L M c h) (tiny : d ≤ L) :
    Succeeds T (reading ψ S) (raise (base L M c) I) := by
  intro i
  change error T (reading ψ S) (raise _ I) i = T.one
  rw [← project p.action,value G S I time.pos,base,gp_mul]
  exact unlisted p (ok.reduced bits time i) ok.degree tiny time.mult

end

section
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j k t q s e w L M R C B : Nat} {G : FinGroup n}
  {T : FinGroup m} {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b}
  {A : Action T d} {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {I J : Dictionary a a}
set_option exponentiation.threshold 1000
open SWP.Gate (Bound)

/-! ## Exponential price of the alternating correction in the enlarged alphabet -/

def horizon (h : Nat) := 1+(h+1)+5+12
def weight (h : Nat) := 3+horizon h+1+1
def factor (h : Nat) := AltInvert.scale 18 (AltLoops.degree h)

theorem local_cost (big : 2 ≤ K) (letters : a ≤ K^h) :
    5*1 + Transport.horizon a (K*K) + 1 ≤ K^(weight h) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl 1⟩
  have two : Bound K 1 2 := Bound.num big (by decide)
  have five : Bound K 3 (5*1) := Bound.num big (by decide)
  have x : Bound K h a := ⟨letters⟩
  have d := (Naming.unit_bound K).prod (Naming.unit_bound K)
  have z := (two.prod d).prod (two.prod d)
  have cost := ((two.prod (x.plus one big)).prod ((d.exp 2).plus one big)).prod (z.prod z)
  exact ((five.plus cost big).plus one big).le

def loopCost (h L j : Nat) := (weight h+2)*L + factor h*(L*j)

theorem bump {a b : Nat} (p : a ≤ 2^u) (q : b ≤ 2^u) : a+b ≤ 2^(u+1) := by
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_le_add p q

theorem scale_le (bits : K ≤ 2^L) (w : Nat) : K^w ≤ 2^(w*L) := by
  rw [Nat.mul_comm w L,Nat.pow_mul]
  exact Nat.pow_le_pow_left bits w

theorem loop_bound (big : 2 ≤ K) (bits : K ≤ 2^L) (letters : a ≤ K^h)
    (small : ceilLog Q ≤ j) (u) :
    AltLoops.charge K Q h a 1 (2^u) + 1 ≤ 2^(u + loopCost h L j) := by
  have pos : 0 < L := Nat.lt_of_not_ge (fun h => by
    rw [Nat.eq_zero_of_le_zero h] at bits
    exact Nat.not_le_of_gt (by decide : 1 < 2) (Nat.le_trans big bits))
  have v : 2^u+1 ≤ 2^(u+1) := bump (Nat.le_refl _) (Nat.pow_pos (by decide))
  let j' := factor h * (L*j)
  have i : AltLoops.limit K Q h ≤ 2^j' := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ((ceilLog_spec _).2 _ bits) small))
  have w := Nat.le_trans (local_cost big letters) (scale_le bits (weight h))
  have h₁ := Nat.mul_le_mul i (Nat.mul_le_mul w v)
  rw [← Nat.pow_add,← Nat.pow_add] at h₁
  have h₂ := Nat.le_trans v (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_add_left _ (weight h*L)) (Nat.le_add_left _ j')))
  rw [AltLoops.charge,Nat.add_right_comm]
  apply Nat.le_trans (bump h₂ h₁)
  apply Nat.pow_le_pow_right (by decide)
  rw [loopCost,Nat.add_mul,Nat.two_mul,Nat.add_comm (weight h*L+(L+L)),
    ← Nat.add_assoc j',Nat.add_assoc (j'+_),Nat.add_assoc u,
    Nat.add_comm (j'+_) (u+_),Nat.add_assoc u,Nat.add_comm (1+1),Nat.add_assoc j']
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add pos pos) _) _) _

end

section
open SWP.OrbitBudget (Fee)
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j k t q s e w L M R C B : Nat} {G : FinGroup n}
  {T : FinGroup m} {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b}
  {A : Action T d} {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

/-! ## The price of a list of models and the product of its orders -/

def price : List Fee → Nat
  | [] => 0
  | v::V => ceilLog v.degree + price V

def orders : List Fee → Nat
  | [] => 1
  | v::V => v.model.size * orders V

def Included (V : List Fee) (d m : Nat) := ∃ v ∈ V, d = v.degree ∧ m = v.model.size

def Priced (C : Nat) (V : List Fee) :=
  ∀ v ∈ V, v.model.size ≤ v.degree^(C * DyadicCalendar.cap v.degree)

variable {V : List Fee} {z : Fee}

theorem price_mem (mem : z ∈ V) : ceilLog z.degree ≤ price V := by
  induction V with
  | nil => cases mem
  | cons x V ih =>
    rw [price]
    cases mem with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem order_mem (mem : z ∈ V) : z.model.size ∣ orders V := by
  induction V with
  | nil => cases mem
  | cons x V ih =>
    rw [orders]
    cases mem with
    | head => exact Nat.dvd_mul_right _ _
    | tail _ h => exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem orders_pos (V : List Fee) : 0 < orders V := by
  induction V with
  | nil => exact Nat.succ_pos _
  | cons x V ih =>
    exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) x.model.group.one.isLt) ih

theorem square (x y : Nat) : x*x+y*y ≤ (x+y)*(x+y) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left x (Nat.le_add_right _ _))
    (Nat.mul_le_mul_left y (Nat.le_add_left _ _))

def secondCost (C j : Nat) := C*2*(j*j)

theorem order_price (z : Fee) (h : z.model.size ≤ z.degree^(C * DyadicCalendar.cap z.degree)) :
    z.model.size ≤ 2^(secondCost C (ceilLog z.degree)) := by
  apply Nat.le_trans h
  apply Nat.le_trans (scale_le (ceilLog_spec _).1 _)
  apply Nat.pow_le_pow_right (by decide)
  rw [secondCost,← Nat.mul_assoc,Nat.mul_assoc C 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (DyadicCalendar.cap_le z.minimum.1.1))

theorem orders_bound (p : Priced C V) : orders V ≤ 2^(secondCost C (price V)) := by
  induction V with
  | nil => exact Nat.pow_pos (by decide)
  | cons x V ih =>
    have h := Nat.mul_le_mul (order_price x (p _ (.head _))) (ih (fun v m => p v (.tail _ m)))
    rw [← Nat.pow_add,secondCost,secondCost,← Nat.mul_add] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (square _ _)))

theorem ceiling (K j : Nat) :
    ∃ Q, Q ≤ K ∧ ceilLog Q ≤ j ∧ ∀ d, d ≤ K → ceilLog d ≤ j → d ≤ Q := by
  rcases Nat.le_total K (2^j) with le|ge
  · exact ⟨K,Nat.le_refl _,(ceilLog_spec _).2 _ le,fun _ h _ => h⟩
  exact ⟨_,ge,(ceilLog_spec _).2 _ (Nat.le_refl _),fun d _ h =>
    Nat.le_trans (ceilLog_spec d).1 (Nat.pow_le_pow_right (by decide) h)⟩

end

end SWP.Successive
