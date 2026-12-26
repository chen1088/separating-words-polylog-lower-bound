import SWP.S07OrbitRouting.Tags.EarlierInversion
import SWP.S07OrbitRouting.Readers.EdgeRead
import SWP.S06FactorActions.Schedules.OrbitSeries

/-! # Iterated commutators of normal subgroups -/

namespace SWP.OrderAttr
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Derived derived_group derived_mem derived_sub comm_map)
open SWP.OrbitTests (Soluble Radical)
open SWP.Compression (Closure)
open SWP.OrbitSeries (Tower Direct)
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (comm)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h i j k l m n q r s t u v w B K L M N : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {A : Action G d} {H J D F U : Fin n → Prop}
  {π : Fin n → Fin m} {x y z : Fin n}

def series (G : FinGroup n) (D : Fin n → Prop) : Nat → Fin n → Prop
  | 0 => D
  | k+1 => Derived G (series G D k)

theorem group (h : FiniteSubgroup G D) (k : Nat) : FiniteSubgroup G (series G D k) := by
  cases k
  · exact h
  exact derived_group _ _

theorem normal (p : NormalIn G H D) : NormalIn G H (Derived G D) := by
  refine ⟨derived_group _ _,fun x h => p.sub _ (derived_sub p.group _ h),?_⟩
  intro g hg x hx
  have law : Hom G D G (conjugate G g) := fun _ _ _ _ => conjugate_product _ _ _ _
  exact Schedule.derived_into p.group law (p.stable g hg) hx

theorem characteristic (p : NormalIn G H D) (k : Nat) : NormalIn G H (series G D k) := by
  induction k with
  | zero => exact p
  | succ k ih => exact normal ih

theorem descends (p : FiniteSubgroup G D) (le : i ≤ j) :
    ∀ z, series G D j z → series G D i z := by
  induction le with
  | refl => exact fun _ h => h
  | @step j _ ih => exact fun _ h => ih _ (derived_sub (group p j) _ h)

theorem add (G : FinGroup n) (D : Fin n → Prop) (i j) :
    series G D (i+j) = series G (series G D i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,series,ih]
    rfl

theorem series_le (p : ∀ z, D z → J z) (k) : ∀ z, series G D k z → series G J k z := by
  induction k with
  | zero => exact p
  | succ k ih =>
    intro z a U b all
    exact a U b (fun x y hx hy => all _ _ (ih x hx) (ih y hy))

def Trivial (G : FinGroup n) (D : Fin n → Prop) := ∀ z, D z → z = G.one

theorem trivial_soluble (p : FiniteSubgroup G D) (zero : Trivial G (series G D k)) :
    Soluble G D := by
  induction k generalizing D with
  | zero =>
    have one : FiniteSubgroup G (fun z => z = G.one) := by
      apply Restriction.monoid (U:=fun z => z = G.one) rfl
      rintro _ _ rfl rfl
      exact G.one_mul _
    refine .next one ?_ (fun _ _ h g => zero _ (OrbitTests.bracket p h g)) .bottom
    rintro _ rfl
    exact p.1
  | succ k ih =>
    rw [Nat.add_comm,add] at zero
    exact .next (derived_group _ _) (derived_sub p)
      (fun _ _ h g => derived_mem h g) (ih (derived_group _ _) zero)

/-! ## A soluble normal subgroup crosses every homogeneous section in one derived step -/

theorem impossible (h : FiniteSubgroup G H) (ep : Onto G H T π)
    (simple : Powers.Simple T) (neq : comm T (π x) (π y) ≠ T.one)
    (sol : Soluble G D) (p : NormalIn G H J) (inc : ∀ z, J z → D z)
    (full : ∀ t, ∃ z, J z ∧ π z = t) : False := by
  induction sol generalizing J with
  | bottom =>
    have eq (z) : z = T.one := by
      obtain ⟨a,u,rfl⟩ := full z
      rw [show a = G.one from inc a u,(show Hom G H T π from ep.mul).one h]
    exact neq (eq _)
  | @next U V sub _ ab rest ih =>
    have next := normal p
    apply ih next (fun z hz => hz _ sub (fun _ _ hx hy => ab _ _ (inc _ hx) (inc _ hy)))
    apply simple _ (next.image h ep)
    obtain ⟨a,u,e⟩ := full (π x)
    obtain ⟨b,v,f⟩ := full (π y)
    refine ⟨_,⟨comm G a b,derived_mem u v,rfl⟩,?_⟩
    rw [comm_map h (show Hom G H T π from ep.mul) (p.sub _ u) (p.sub _ v),e,f]
    exact neq

theorem soluble_at (h : FiniteSubgroup G H) (ep : Onto G H T π)
    (simple : Powers.Simple T) (sol : Soluble G D) (p : NormalIn G H J)
    (inc : ∀ z, J z → D z) (hx : J x) (hy : J y) : π (comm G x y) = T.one := by
  have e := comm_map h (show Hom G H T π from ep.mul) (p.sub _ hx) (p.sub _ hy)
  by_cases eq : π (comm G x y) = T.one
  · exact eq
  have all := simple _ (p.image h ep) ⟨_,⟨_,OrbitTests.bracket p.group hx hy,rfl⟩,eq⟩
  exact (impossible h ep simple (fun u => eq (e.trans u)) sol p inc all).elim

theorem layer {ρ : Fin b → Fin n → Fin m} (direct : Direct G H F T ρ)
    (h : FiniteSubgroup G H) (simple : Powers.Simple T) (sol : Soluble G D)
    (p : NormalIn G H J) (inc : ∀ z, J z → D z) : ∀ z, Derived G J z → F z := by
  intro z hz
  apply hz F (direct.normal h).group
  intro x y hx hy
  exact (direct.ker _).mpr ⟨p.sub _ (OrbitTests.bracket p.group hx hy),
    fun i => soluble_at h (direct.onto i) simple sol p inc hx hy⟩

/-! ## Counting derived steps in the tower of the full point group -/

theorem descend (normalD : NormalIn G Whole D) (sol : Soluble G D)
    (p : Tower G H F s) (h : FiniteSubgroup G H) :
    ∃ r, 2^r ≤ s ∧ ∀ i, (∀ z, series G D i z → H z) →
      ∀ z, series G D (i+r) z → F z := by
  induction p with
  | same eq => exact ⟨0,Nat.le_refl _,fun _ sub x hx => (eq x).mpr (sub x hx)⟩
  | @layer H K m b d T ρ simple _ min a =>
    refine ⟨1,(Nat.le_trans (by decide : 2^1 ≤ 2) min.1.1),?_⟩
    intro i sub
    have step := characteristic normalD i
    have j : NormalIn G H (series G D i) :=
      ⟨step.group,sub,fun g _ => step.stable g trivial⟩
    exact layer a h simple sol j (descends normalD.group (Nat.zero_le i))
  | join up _ left right =>
    obtain ⟨a,u,p⟩ := left h
    obtain ⟨b,v,q⟩ := right ((up.chain h).group h)
    refine ⟨a+b,?_,?_⟩
    · rw [Nat.pow_add]
      exact Nat.mul_le_mul u v
    intro i sub
    rw [← Nat.add_assoc]
    exact q _ (p i sub)

theorem steps (p : Tower G Whole (fun z => z = G.one) s) (fit : s ≤ 2^k)
    (norm : NormalIn G Whole D) : Soluble G D ↔ Trivial G (series G D k) := by
  refine ⟨fun sol => ?_,trivial_soluble norm.group⟩
  obtain ⟨r,pow,done⟩ := descend norm sol p (whole_subgroup _)
  have le : r ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have twice := Nat.pow_le_pow_right (show 0 < 2 from by decide) lt
    rw [Nat.pow_succ,Nat.mul_two] at twice
    exact (Nat.not_lt_of_ge (Nat.le_trans twice (Nat.le_trans pow fit)))
      (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  have e := done 0 (fun _ _ => trivial)
  rw [Nat.zero_add] at e
  exact fun z hz => e z (descends norm.group le z hz)

def rounds (k : Nat) := ceilLog (k^10)

theorem rounds_bound (k) : rounds k ≤ 10*ceilLog k := by
  apply (DyadicCalendar.ceilLog_spec _).2
  have le := Nat.pow_le_pow_left (DyadicCalendar.ceilLog_spec k).1 10
  rw [← Nat.pow_mul,Nat.mul_comm] at le
  exact le

structure Point (A : Action G d) (k : Nat) : Prop where
  tr : Blocks.Transitive A
  faithful : Faithful A Whole
  pos : 0 < d
  few : d ≤ k^2

theorem bounded (input : Series.ProductInput) (p : Point A k) (norm : NormalIn G Whole D) :
    Soluble G D ↔ Trivial G (series G D (rounds k)) := by
  obtain ⟨s,le,a⟩ := OrbitSeries.series input p.tr p.faithful p.pos
  have e := Nat.pow_le_pow_left p.few 5
  rw [← Nat.pow_mul] at e
  exact steps a (Nat.le_trans (Nat.le_trans le e) (DyadicCalendar.ceilLog_spec (k^10)).1) norm

/-! ## The bounded test for membership in the soluble radical -/

theorem generated_normal (G : FinGroup n) (R : Fin f → Fin n) :
    NormalIn G Whole (Closure G R) :=
  ⟨Compression.closure_subgroup _ _,fun _ _ => trivial,fun g _ => Compression.stable g⟩

theorem contains (G : FinGroup n) (R : Fin f → Fin n) (i) : Closure G R (R i) := by
  have e := Compression.conjugates G R i G.one
  rwa [conjugate_one] at e

def hull (G : FinGroup n) (x : Fin n) := Closure G (fun _ : Fin 1 => x)

theorem in_hull (G : FinGroup n) (x) : hull G x x :=
  contains G (fun _ : Fin 1 => x) ⟨0,by decide⟩

theorem hull_normal (G : FinGroup n) (x) : NormalIn G Whole (hull G x) :=
  generated_normal _ _

theorem hull_le (norm : NormalIn G Whole D) (hx : D x) : ∀ y, hull G x y → D y :=
  fun _ hy => hy D norm.group (fun _ g => norm.stable g trivial _ hx)

theorem radical_test (input : Series.ProductInput) (point : Point A k) (x) :
    Radical G x ↔ Trivial G (series G (hull G x) (rounds k)) := by
  constructor
  · rintro ⟨D,norm,sol,hx⟩
    exact fun y hy => (bounded input point norm).mp sol _ (series_le (hull_le norm hx) _ y hy)
  exact fun p => ⟨_,hull_normal G x,(bounded input point (hull_normal G x)).mpr p,in_hull G x⟩

section
open SimultaneousLinear (pack unpack comm_left comm_right)
open Powers (Span word_in in_span)

/-! ## Pairwise commutators normally generate the derived subgroup -/

def Generates (G : FinGroup n) (D : Fin n → Prop) (R : Fin f → Fin n) :=
  ∀ z, Span G R z ↔ D z

variable {R : Fin f → Fin n}

theorem Generates.sub (gen : Generates G D R) (h : FiniteSubgroup G J) (all : ∀ i, J (R i)) :
    ∀ z, D z → J z := by
  intro z hz
  obtain ⟨w,rfl⟩ := (gen z).mpr hz
  exact word_in h all w

theorem Generates.mem (gen : Generates G D R) (i) : D (R i) :=
  (gen _).mp (in_span _ _ _)

theorem extend_comm (gen : Generates G D R) (norm : NormalIn G Whole J)
    (rel : ∀ i j, J (comm G (R i) (R j))) (hx : D x) (hy : D y) : J (comm G x y) := by
  have row (y) : FiniteSubgroup G (fun x => J (comm G x y)) := by
    apply Restriction.monoid
    · rw [Mixed.left_zero]
      exact norm.group.1
    intro a b ha hb
    rw [comm_left]
    exact norm.group.2.1 _ _ (norm.stable _ trivial _ hb) ha
  have col (x) : FiniteSubgroup G (fun y => J (comm G x y)) := by
    apply Restriction.monoid
    · rw [Mixed.right_zero]
      exact norm.group.1
    intro a b ha hb
    rw [comm_right]
    exact norm.group.2.1 _ _ ha (norm.stable _ trivial _ hb)
  exact gen.sub (row y) (fun i => gen.sub (col (R i)) (rel i) y hy) x hx

def comms (G : FinGroup n) (R : Fin f → Fin n) (I : MatrixReader.Index f) (j) :=
  comm G (R (I.row j)) (R (I.col j))

theorem comms_full (I : MatrixReader.Index f) (norm : NormalIn G Whole D)
    (gen : Generates G D R) (z) : Closure G (comms G R I) z ↔ Derived G D z := by
  let J := Closure G (comms G R I)
  have N := normal norm
  constructor
  · exact fun h => h _ N.group (fun i g =>
      N.stable g trivial _ (derived_mem (gen.mem (I.row i)) (gen.mem (I.col i))))
  have rel (i j) : J (comm G (R i) (R j)) := by
    have e := contains G (comms G R I) (pack i j)
    have p := unpack (I.recover (pack i j))
    unfold comms at e
    rw [p.1,p.2] at e
    exact e
  have normalJ := generated_normal G (comms G R I)
  exact fun h => h _ normalJ.group (fun _ _ => extend_comm gen normalJ rel)

end

section

/-! ## Uniform compression of the normal closures and derived subgroups -/

set_option genInjectivity false in
structure Model (b k : Nat) where
  n : Nat
  G : FinGroup n
  S : Fin b → Fin n
  d : Nat
  A : Action G d
  point : Point A k
  gen : EdgeRead.Generated G S
  bound : n ≤ 2^(2*k^2)

variable (X : Model b k)

def Model.val (w) := evalWord X.G X.S w
def Model.eval (R : Fin f → SignedWord b) : Compression.Evaluation b f (2*k^2) :=
  ⟨X.n,X.G,X.S,fun j => X.val (R j),X.gen,X.bound⟩

def Model.spans (L : Fin l → SignedWord b) (U : Fin X.n → Prop) :=
  Generates X.G U (fun i => X.val (L i))

def width (k B : Nat) := 8*k^2*(2*k^2+1)*(1+B)
def overhead (k c : Nat) := 2*k^(c+26)

theorem cap (size : N ≤ 2^B) (lt : 2^t < 2*N) : t ≤ B := by
  apply Nat.le_of_not_gt
  intro p
  have le := Nat.pow_le_pow_right (show 0 < 2 from by decide) p
  rw [Nat.pow_succ,Nat.mul_comm] at le
  exact Nat.not_le_of_lt lt (Nat.le_trans (Nat.mul_le_mul_left _ size) le)

structure Bounds (b k c N B : Nat) : Prop where
  big : 2 ≤ k
  alphabet : b ≤ k^c
  pos : 0 < N
  size : N ≤ 2^B

variable {F₀ : Fin N → Model b k}

theorem compress (p : Bounds b k c N B) (F₀ : Fin N → Model b k) (R : Fin f → SignedWord b)
    (cost : ∀ i, (R i).length ≤ t) :
    ∃ l, l ≤ width k B ∧ ∃ L : Fin l → SignedWord b,
      (∀ j, (L j).length ≤ overhead k c+f*t) ∧
      ∀ i, (F₀ i).spans L (Closure (F₀ i).G (fun j => (F₀ i).val (R j))) := by
  obtain ⟨r,_,small,l,e,L,len,all⟩ :=
    Compression.words p.big p.alphabet p.pos (fun i => (F₀ i).eval R) R (fun _ _ => rfl)
  refine ⟨l,?_,L,fun j => Nat.le_trans (len j) (Nat.add_le_add_left
    (Probability.sumFin_const_le cost) _),fun i => all i⟩
  rw [e,width]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (cap p.size small) _)

def brackets (R : Fin f → SignedWord b) (I : MatrixReader.Index f) (j) :=
  LevelNames.bracket (R (I.row j)) (R (I.col j))

theorem bracket_cost {R : Fin f → SignedWord b} (I : MatrixReader.Index f)
    (cost : ∀ i, (R i).length ≤ t) (j) : (brackets R I j).length ≤ 4*t := by
  rw [brackets,LevelNames.bracket,List.length_append,EdgeRead.cost,CosetWords.inverse_length]
  have eq : 4*t = t+t+t+t := by
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.one_mul]
  rw [eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cost _) (cost _)) (cost _)) (cost _)

theorem next {U : Fin X.n → Prop} {R : Fin f → SignedWord b} (I : MatrixReader.Index f)
    (norm : NormalIn X.G Whole U) (gen : X.spans R U) (z) :
    Closure X.G (fun j => X.val (brackets R I j)) z ↔ Derived X.G U z := by
  have e (j) : X.val (brackets R I j) = comms X.G (fun i => X.val (R i)) I j :=
    LevelNames.bracket_eval _ _ _ _
  refine Iff.trans ?_ (comms_full I norm gen z)
  constructor
  · exact fun h J p q => h J p (fun j g => by dsimp only; rw [e]; exact q j g)
  exact fun h J p q => h J p (fun j g => by rw [← e]; exact q j g)

end

section
variable {F₀ : Fin N → Model b k} {w₀ : SignedWord b}

/-! ## A single short signed schedule for all derived steps -/

def factor (k c B : Nat) := overhead k c+1 + width k B * width k B * 4
def limit (k c B i t : Nat) := factor k c B ^ (i+1) * (1+t)

theorem fac (k c B) : overhead k c+1 ≤ factor k c B := Nat.le_add_right _ _
theorem fac_pos (k c B) : 0 < factor k c B := Nat.lt_of_lt_of_le (Nat.succ_pos _) (fac k c B)
theorem limit_pos (k c B i t) : 0 < limit k c B i t :=
  Nat.mul_pos (Nat.pow_pos (fac_pos k c B))
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right _ _))

theorem start_limit (k c B t) : overhead k c+1*t ≤ limit k c B 0 t := by
  rw [limit,Nat.pow_one,Nat.mul_add,Nat.mul_one]
  have e := fac k c B
  exact Nat.add_le_add (Nat.le_trans (Nat.le_succ _) e)
    (Nat.mul_le_mul_right _ (fac_pos k c B))

theorem step_limit (le : f ≤ width k B) (i t : Nat) :
    overhead k c+f*f*(4*limit k c B i t) ≤ limit k c B (i+1) t := by
  have eq : limit k c B (i+1) t = factor k c B * limit k c B i t := by
    rw [limit,Nat.pow_succ,Nat.mul_comm (factor k c B ^ (i+1)),Nat.mul_assoc]
    rfl
  rw [eq,show factor k c B = overhead k c+1 + width k B * width k B * 4 from rfl,
    Nat.add_mul,Nat.mul_assoc (width k B * width k B)]
  exact Nat.add_le_add
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (limit_pos k c B i t)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le))

def Model.step (X : Model b k) (w : SignedWord b) (i) :=
  series X.G (hull X.G (X.val w)) i

theorem schedule (p : Bounds b k c N B) (F₀ : Fin N → Model b k) (len : w₀.length ≤ t) (i) :
    ∃ f, f ≤ width k B ∧ ∃ R : Fin f → SignedWord b,
      (∀ j, (R j).length ≤ limit k c B i t) ∧ ∀ u, (F₀ u).spans R ((F₀ u).step w₀ i) := by
  induction i with
  | zero =>
    obtain ⟨f,le,R,cost,gen⟩ := compress p F₀ (fun _ : Fin 1 => w₀) (fun _ => len)
    exact ⟨f,le,R,fun i => Nat.le_trans (cost i) (start_limit _ _ _ _),gen⟩
  | succ i ih =>
    obtain ⟨f,le,R,cost,gen⟩ := ih
    obtain ⟨I⟩ := MatrixReader.numbered f
    obtain ⟨l,small,L,len,all⟩ := compress p F₀ (brackets R I) (bracket_cost I cost)
    refine ⟨l,small,L,fun j => Nat.le_trans (len j) (step_limit le i t),?_⟩
    intro u z
    exact (all u z).trans (next _ I (characteristic (hull_normal _ _) i) (gen u) z)

end

section
open Affine (gp)
open Earlier (Order)

/-! ## An exact test of odd divisibility using polynomially many repetitions -/

theorem odd_cancel (odd : ¬2 ∣ u) (dv : u ∣ 2^L*M) : u ∣ M := by
  obtain ⟨a,e⟩ := dv
  have prime : Periods.Prime 2 := Periods.isPrime_iff.mp (by decide)
  obtain ⟨b,f⟩ := prime.power_cancel odd (k:=L) (y:=a) ⟨M,e.symm⟩
  apply Periods.dvd_cancel_left (a:=2^L) (Nat.pow_pos (by decide))
  exact ⟨b,by rw [e,f,← Nat.mul_assoc,Nat.mul_comm u]⟩

theorem unit (G : FinGroup n) : FiniteSubgroup G (fun z => z = G.one) := by
  apply Restriction.monoid (U:=fun z => z = G.one) rfl
  rintro _ _ rfl rfl
  exact G.one_mul _

theorem return_odd (ord : Order G x u) (ret : gp G x (2^L*M) = G.one) : u ∣ M := by
  obtain ⟨e,p,h,first,eq⟩ := ord
  obtain ⟨v,f,odd⟩ := Valuation.vp_exact (show 1 < 2 from by decide) p
  have ev : 2^(Valuation.vp 2 e)*u = 2^(Valuation.vp 2 e)*v := eq.symm.trans f
  have pos := Nat.pow_pos (n:=Valuation.vp 2 e) (show 0 < 2 from by decide)
  have same := Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq ev) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq ev.symm) pos)
  subst v
  have dv := Affine.return_dvd (x:=x) (unit G) p h first ret
  exact odd_cancel odd (Nat.dvd_trans ⟨_,eq.trans (Nat.mul_comm _ _)⟩ dv)

theorem odd_return (faith : Faithful A Whole) (size : d ≤ 2^L)
    (ord : Order G x u) (dv : u ∣ M) : gp G x (2^L*M) = G.one := by
  obtain ⟨e,p,h,_,eq⟩ := ord
  apply faith _ trivial
  intro i
  obtain ⟨r,c⟩ := Clique.period A x i
  have div := Successive.cycle_dvd c (e:=e) (by rw [h,A.one])
  have fit := Nat.le_trans (Nat.le_of_lt_succ r.isLt) size
  exact Segment.repeat_fix (A:=A) (g:=x) c.close (Successive.point_divides p div fit eq dv)

def reset (k M : Nat) := 2^(ceilLog (k^2))*M

theorem odd_iff (point : Point A k) (ord : Order G x u) :
    gp G x (reset k M) = G.one ↔ u ∣ M :=
  ⟨return_odd ord,odd_return point.faithful
    (Nat.le_trans point.few (DyadicCalendar.ceilLog_spec _).1) ord⟩

end

end SWP.OrderAttr
