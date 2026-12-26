import SWP.S07OrbitRouting.Relations.CellProof
import SWP.S07OrbitRouting.Readers.RecordRead
import SWP.S07OrbitRouting.Routing.TwoLeaves

/-! # A nontrivial action of a simple abelian group is free at a moved point -/

namespace SWP.ThirdBound
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Derived derived_group derived_mem derived_sub comm_map)
open SWP.OrbitSeries (Tower Direct)
open SWP.Pairing (SolubleOver)
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (comm)
variable {a b c d e f h i j k l m n q r s t u v w B Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {A : Action G d} {H J D F U : Fin n → Prop} {π : Fin n → Fin m} {x y z : Fin n}
  {ρ : Fin b → Fin n → Fin m}
open SWP.OrderAttr (series hull Point)
open SWP.Affine (gp gp_one gp_mul gp_add gp_mem)
open SWP.Earlier (Lcm)

theorem cyclic_bound (simple : Powers.Simple T) (ab : Powers.Abelian T)
    (min : Series.Minimum T d) : m ≤ d := by
  obtain ⟨a,g,x,move⟩ := min.1.2
  have sub := stabilizer a (whole_subgroup T) x
  have normal : SimpleQuotients.Normal T (Stab a Whole x) := by
    apply SimpleQuotients.normal_of_closed _ _ sub
    intro z y h
    have eq : conjugate T z y = y := by
      rw [conjugate,ab z y,T.mul_assoc,T.mul_inv,T.mul_one]
    rw [eq]
    exact h
  have atZero : coreCard (Stab a Whole x) = 1 := by
    apply card_single T.one
    intro y
    constructor
    · intro hy
      by_cases h : y = T.one
      · exact h
      exact (move (simple _ normal ⟨y,hy,h⟩ g).2).elim
    rintro rfl
    exact sub.1
  have eq := orbit_stabilizer a (whole_subgroup T) x
  rw [card_full (P:=Whole) (n:=m) (fun _ => trivial),atZero,Nat.one_mul] at eq
  exact Nat.le_trans (Nat.le_of_eq eq) (coreCard_le_n _)

theorem map_gp (h : FiniteSubgroup G H) (p : Hom G H T π) (hx : H x) (k : Nat) :
    π (gp G x k) = gp T (π x) k := by
  induction k with
  | zero => exact p.one h
  | succ k ih => rw [gp,gp,p _ _ (gp_mem h hx k) hx,ih]

theorem cyclic (direct : Direct G H F T ρ) (h : FiniteSubgroup G H) (hx : H x) :
    F (gp G x m) :=
  (direct.ker _).mpr ⟨gp_mem h hx _,fun i =>
    (map_gp h (direct.proj i) hx _).trans (Mixed.period T _)⟩

/-! ## Recovering a full tuple from active coordinates of a normal image -/

def Image (ρ : Fin b → Fin n → Fin m) (J : Fin n → Prop) (z : Fin b → Fin m) :=
  ∃ x, J x ∧ ∀ i, ρ i x = z i

theorem product (a : Direct G H F T ρ) (h : FiniteSubgroup G H) (p : NormalIn G H J) :
    SimpleQuotients.ProductNormal (fun _ : Fin b => T) (Image ρ J) := by
  constructor
  · exact ⟨_,p.group.1,fun i => (a.proj i).one h⟩
  · rintro u v ⟨x,hx,e⟩ ⟨y,hy,f⟩
    refine ⟨_,p.group.2.1 x y hx hy,?_⟩
    intro i
    change ρ i _ = T.mul (u i) (v i)
    rw [a.proj i _ _ (p.sub _ hx) (p.sub _ hy),e,f]
  · rintro u ⟨x,hx,e⟩
    refine ⟨_,p.group.2.2 _ hx,?_⟩
    intro i
    change ρ i _ = T.inv (u i)
    rw [(a.proj i).inv h (p.sub _ hx),e]
  rintro g u ⟨x,hx,e⟩
  obtain ⟨z,hz,f⟩ := a.joint g
  refine ⟨_,p.stable z hz _ hx,?_⟩
  intro i
  change ρ i _ = conjugate T (g i) (u i)
  rw [(a.proj i).conj h hz (p.sub _ hx),e,f]

theorem persist (h : FiniteSubgroup G H) (ep : Onto G H T π)
    (hs : SimpleQuotients.NonabelianSimple T) (p : NormalIn G H J)
    (active : ∃ x, J x ∧ π x ≠ T.one) (r) : ∃ x, series G J r x ∧ π x ≠ T.one := by
  induction r with
  | zero => exact active
  | succ r ih =>
    obtain ⟨a,b,ne⟩ := hs.1
    obtain ⟨x,hx,e⟩ := ih
    have n := OrderAttr.characteristic p r
    have onto := hs.2 _ (n.image h ep) ⟨_,⟨_,hx,rfl⟩,e⟩
    obtain ⟨y,hy,f⟩ := onto a
    obtain ⟨z,hz,g⟩ := onto b
    refine ⟨comm G y z,derived_mem hy hz,?_⟩
    rw [comm_map h (show Hom G H T π from ep.mul) (n.sub _ hy) (n.sub _ hz),f,g]
    exact fun eq => ne ((SimpleQuotients.comm_one _ _ _).mp eq)

theorem recover (a : Direct G H F T ρ) (h : FiniteSubgroup G H)
    (hs : SimpleQuotients.NonabelianSimple T) (p : NormalIn G H J) (hx : J x) (r) :
    ∃ y, series G J r y ∧ ∀ i, ρ i y = ρ i x := by
  have n := product a h (OrderAttr.characteristic p r)
  obtain ⟨_,⟨y,mem,read⟩,e⟩ := (SimpleQuotients.residualrounds (fun _ => hs) n (fun i => ρ i x)).mpr
    (fun i ne => by
      obtain ⟨z,k,nz⟩ := persist h (a.onto i) hs p ⟨_,hx,ne⟩ r
      exact ⟨fun j => ρ j z,⟨_,k,fun _ => rfl⟩,nz⟩)
  exact ⟨_,mem,fun i => (read i).trans (e i)⟩

/-! ## Powering modulo a normal subgroup -/

def Cong (G : FinGroup n) (U : Fin n → Prop) (x y : Fin n) :=
  ∃ z, U z ∧ x = G.mul z y

theorem Cong.refl (h : FiniteSubgroup G U) (x) : Cong G U x x :=
  ⟨_,h.1,(G.one_mul _).symm⟩

theorem Cong.trans (p : Cong G U x y) (q : Cong G U y z) (h : FiniteSubgroup G U) :
    Cong G U x z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨_,h.2.1 a b ha hb,(G.mul_assoc _ _ _).symm⟩

theorem Cong.power (p : Cong G U x y) (h : NormalIn G Whole U) (k) :
    Cong G U (gp G x k) (gp G y k) := by
  induction k with
  | zero => exact Cong.refl h.group _
  | succ k ih =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,rfl⟩ := p
    refine ⟨_,h.group.2.1 _ _ ha (h.stable (gp G y k) trivial _ hb),?_⟩
    rw [gp,gp,e,conjugate]
    repeat rw [G.mul_assoc]
    rw [← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]

theorem cut (p : NormalIn G Whole D) (h : FiniteSubgroup G H) :
    NormalIn G H (fun x => H x ∧ D x) := by
  refine ⟨⟨⟨h.1,p.group.1⟩,?_,?_⟩,fun _ a => a.1,?_⟩
  · exact fun _ _ hx hy => ⟨h.2.1 _ _ hx.1 hy.1,p.group.2.1 _ _ hx.2 hy.2⟩
  · exact fun _ hx => ⟨h.2.2 _ hx.1,p.group.2.2 _ hx.2⟩
  exact fun g hg _ hx => ⟨(normal_self h).stable _ hg _ hx.1,p.stable g trivial _ hx.2⟩

theorem perfect (a : Direct G H F T ρ) (h : FiniteSubgroup G H)
    (hs : SimpleQuotients.NonabelianSimple T) (p : NormalIn G Whole D) (hx : H x) (dx : D x) (r) :
    ∃ y, F y ∧ D y ∧ Cong G (series G D r) x y := by
  have c := cut p h
  obtain ⟨z,hz,e⟩ := recover a h hs c (x:=x) ⟨hx,dx⟩ r
  have sub := OrderAttr.descends c.group (Nat.zero_le r) _ hz
  have mem : H z ∧ D z := sub
  refine ⟨G.mul (G.inv z) x,(a.ker _).mpr ⟨h.2.1 _ _ (h.2.2 _ mem.1) hx,?_⟩,
    p.group.2.1 _ _ (p.group.2.2 _ mem.2) dx,
    z,OrderAttr.series_le (fun _ a => a.2) r z hz,?_⟩
  · intro i
    rw [a.proj i _ _ (h.2.2 _ mem.1) hx,(a.proj i).inv h mem.1,e,T.inv_mul]
  rw [← G.mul_assoc,G.mul_inv,G.one_mul]

/-! ## One bounded exponent for every induced soluble section of the tower -/

def Advances (G : FinGroup n) (H F : Fin n → Prop) (u : Nat) :=
  ∀ (D : Fin n → Prop), NormalIn G Whole D → ∀ r x, H x → D x →
    ∃ y, F y ∧ D y ∧ Cong G (series G D r) (gp G x u) y

theorem advance (t : Tower G H F s) (h : FiniteSubgroup G H) :
    ∃ u, 0 < u ∧ u ≤ s ∧ Advances G H F u := by
  induction t with
  | same eq =>
    refine ⟨1,Nat.zero_lt_one,Nat.le_refl _,?_⟩
    intro D p r x hx dx
    rw [gp_one]
    exact ⟨_,(eq x).mpr hx,dx,Cong.refl (OrderAttr.group p.group _) _⟩
  | @layer H F m b d T ρ simple live min a =>
    rcases Powers.noncommuting_or_abelian T with non | ab
    · refine ⟨1,Nat.zero_lt_one,Nat.le_trans (by decide : 1 ≤ 2) min.1.1,?_⟩
      intro D p r x hx dx
      rw [gp_one]
      exact perfect a h ⟨non,simple⟩ p hx dx r
    refine ⟨m,Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt,cyclic_bound simple ab min,?_⟩
    intro D p r x hx dx
    exact ⟨_,cyclic a h hx,gp_mem p.group dx m,Cong.refl (OrderAttr.group p.group _) _⟩
  | join up _ left right =>
    obtain ⟨u,pu,lu,a⟩ := left h
    obtain ⟨v,pv,lv,b⟩ := right ((up.chain h).group h)
    refine ⟨u*v,Nat.mul_pos pu pv,Nat.mul_le_mul lu lv,?_⟩
    intro D p r x hx dx
    obtain ⟨y,hy,dy,e⟩ := a D p r x hx dx
    obtain ⟨z,hz,dz,f⟩ := b D p r y hy dy
    have norm := OrderAttr.characteristic p r
    rw [gp_mul]
    exact ⟨_,hz,dz,(e.power norm v).trans f norm.group⟩

def Uniform (G : FinGroup n) (u : Nat) :=
  ∀ (D : Fin n → Prop), NormalIn G Whole D → ∀ r x, D x → series G D r (gp G x u)

theorem uniform (input : Series.ProductInput) (point : Point A k) :
    ∃ u, 0 < u ∧ u ≤ d^5 ∧ Uniform G u := by
  obtain ⟨s,le,t⟩ := OrbitSeries.series input point.tr point.faithful point.pos
  obtain ⟨u,pos,fit,h⟩ := advance t (whole_subgroup G)
  refine ⟨u,pos,Nat.le_trans fit le,?_⟩
  intro D p r x dx
  obtain ⟨y,e,_,z,hz,f⟩ := h D p r x trivial dx
  change y = G.one at e
  rw [f,e,G.mul_one]
  exact hz

/-! ## Finite stabilization of derived subgroups of a normal closure -/

@[instance_reducible] def seriesDec (G : FinGroup n) (D : Fin n → Prop) [DecidablePred D] :
    ∀ r, DecidablePred (series G D r)
  | 0 => inferInstanceAs (DecidablePred D)
  | r+1 => @Schedule.derivedDec _ G _ (seriesDec G D r)

theorem deep (fix : ∀ z, D z → Derived G D z)
    (r) : ∀ z, D z → series G D r z := by
  induction r with
  | zero => exact fun _ hx => hx
  | succ r ih =>
    rw [Nat.add_comm,OrderAttr.add]
    exact fun z hz => OrderAttr.series_le fix r z (ih z hz)

theorem stable [DecidablePred D] (h : FiniteSubgroup G D) (fuel : Nat)
    (size : coreCard D ≤ fuel) (r) : ∀ z, series G D fuel z → series G D r z := by
  induction fuel generalizing D with
  | zero => exact (Nat.not_le_of_gt (card_pos h.1) size).elim
  | succ k ih =>
    rcases casesOf (fun z => D z ∧ ¬Derived G D z) with ⟨x,hx,no⟩ | all
    · have fit := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (card_lt (derived_sub h) hx no) size)
      rw [Nat.add_comm,OrderAttr.add]
      intro z hz
      have later := ih (derived_group G D) fit z hz
      exact OrderAttr.series_le (derived_sub h) r z later
    have fix (x) (hx : D x) : Derived G D x := by
      by_cases a : Derived G D x
      · exact a
      exact (all x ⟨hx,a⟩).elim
    exact fun z hz => deep fix r z (OrderAttr.descends h (Nat.zero_le _) z hz)

def Kernel (G : FinGroup n) (x : Fin n) := series G (hull G x) n

instance kernelDec (G : FinGroup n) (x) : DecidablePred (Kernel G x) := by
  letI : DecidablePred (hull G x) := CellProof.closureDec G (fun _ : Fin 1 => x)
  exact seriesDec G (hull G x) n

theorem kernel_group (G : FinGroup n) (x) : FiniteSubgroup G (Kernel G x) :=
  OrderAttr.group (OrderAttr.hull_normal _ _).group _

theorem kernel_le (p : NormalIn G Whole D) (hx : D x) (r) :
    ∀ z, Kernel G x z → series G D r z := by
  let _ : DecidablePred (hull G x) := CellProof.closureDec G (fun _ : Fin 1 => x)
  intro z h
  exact OrderAttr.series_le (OrderAttr.hull_le p hx) r z
    (stable (OrderAttr.hull_normal _ _).group n (coreCard_le_n _) r z h)

/-! ## Constructing the least exponent from simultaneous subgroup returns -/

def Returns (G : FinGroup n) (U : Fin n → Fin n → Prop) (u : Nat) :=
  ∀ x, U x (gp G x u)

instance returnsDec (G : FinGroup n) (U : Fin n → Fin n → Prop)
    [d : ∀ x, DecidablePred (U x)] (u) : Decidable (Returns G U u) := by
  unfold Returns
  exact inferInstanceAs (Decidable (∀ x, U x (gp G x u)))

structure Least (P : Nat → Prop) (u : Nat) : Prop where
  pos : 0 < u
  holds : P u
  least : ∀ v, P v → u ∣ v

theorem first {U : Fin n → Fin n → Prop} [∀ x, DecidablePred (U x)]
    (p : ∀ x, FiniteSubgroup G (U x)) : ∃ u, Least (Returns G U) u := by
  have init : Returns G U n := by
    intro x
    rw [Mixed.period]
    exact (p x).1
  obtain ⟨u,⟨pu,w⟩,min⟩ := Affine.least (fun j => 0 < j ∧ Returns G U j)
    (i:=n) ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt,init⟩
  refine ⟨u,pu,w,?_⟩
  intro v ret
  obtain ⟨a,b,e,lt⟩ := Affine.remainder pu v
  rcases Nat.eq_zero_or_pos b with eq | pos
  · exact ⟨a,by rw [e,eq,Nat.add_zero]⟩
  apply False.elim
  apply Nat.not_lt_of_ge (min b ⟨pos,?_⟩) lt
  intro x
  have inside := ret x
  rw [e,gp_add,gp_mul] at inside
  exact (mul_mem (p x) (gp_mem (p x) (w x) a) _).mp inside

theorem Least.congr {P Q : Nat → Prop} (h : Least P u) (e : ∀ k, P k ↔ Q k) :
    Least Q u := ⟨h.pos,(e u).mp h.holds,fun v p => h.least v ((e v).mpr p)⟩

theorem least_uniform (G : FinGroup n) : ∃ u, Least (Uniform G) u := by
  obtain ⟨u,h⟩ := first (kernel_group G)
  refine ⟨u,h.congr ?_⟩
  intro k
  constructor
  · exact fun d _ p r x hx => kernel_le p hx r _ (d x)
  exact fun a x => a _ (OrderAttr.hull_normal G x) n x (OrderAttr.in_hull G x)

/-! ## Equivalence with the soluble normal sections in the definition of c(P) -/

def PowersInto (G : FinGroup n) (D U : Fin n → Prop) (v : Nat) :=
  ∀ x, D x → U (gp G x v)

structure SectionOf (G : FinGroup n) (D U : Fin n → Prop) : Prop where
  top : NormalIn G Whole D
  bottom : NormalIn G Whole U
  inside : ∀ x, U x → D x
  soluble : SolubleOver G U D

def Every (G : FinGroup n) (v : Nat) :=
  ∀ D U, SectionOf G D U → PowersInto G D U v

def Exponents (G : FinGroup n) (v : Nat) :=
  ∃ D U, SectionOf G D U ∧ Least (PowersInto G D U) v

theorem reach (s : SolubleOver G U D) : ∃ i, ∀ x, series G D i x → U x := by
  induction s with
  | bottom => exact ⟨0,fun _ h => h⟩
  | next sub _ ab _ ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨1+i,?_⟩
    rw [OrderAttr.add]
    exact fun x hx => h x (OrderAttr.series_le
      (fun z (hz : Derived G _ z) => hz _ sub ab) i _ hx)

theorem chain (h : FiniteSubgroup G D) (r) : SolubleOver G (series G D r) D := by
  induction r generalizing D with
  | zero => exact .bottom
  | succ r ih =>
    rw [Nat.add_comm,OrderAttr.add]
    exact .next (derived_group _ _) (derived_sub h)
      (fun _ _ a b => derived_mem a b) (ih (derived_group _ _))

theorem section_of (p : NormalIn G Whole D) (r) : SectionOf G D (series G D r) :=
  ⟨p,OrderAttr.characteristic p r,OrderAttr.descends p.group (Nat.zero_le r),chain p.group r⟩

theorem section_iff (G : FinGroup n) (v) : Uniform G v ↔ Every G v := by
  constructor
  · intro h D U a x hx
    obtain ⟨r,p⟩ := reach a.soluble
    exact p _ (h D a.top r x hx)
  exact fun p D h r => p D _ (section_of h r)

theorem least_section [DecidablePred D] [DecidablePred U] (p : FiniteSubgroup G U) :
    ∃ v, Least (PowersInto G D U) v := by
  let B (x y : Fin n) := D x → U y
  let _ : ∀ x, DecidablePred (B x) := fun x y => inferInstanceAs (Decidable (D x → U y))
  have sub (x) : FiniteSubgroup G (B x) :=
    ⟨fun _ => p.1,fun _ _ hx hy d => p.2.1 _ _ (hx d) (hy d),fun _ hx d => p.2.2 _ (hx d)⟩
  exact first sub

theorem Least.lcm (h : Least (Uniform G) u) : Lcm (Exponents G) u := by
  refine ⟨h.pos,?_,?_⟩
  · rintro v ⟨D,U,p,w⟩
    exact w.least _ ((section_iff G u).mp h.holds D U p)
  intro v multiple
  apply h.least
  intro D p r x hx
  let _ : DecidablePred (hull G x) := CellProof.closureDec G (fun _ : Fin 1 => x)
  obtain ⟨e,l⟩ := least_section (D:=hull G x) (kernel_group G x)
  obtain ⟨t,rfl⟩ := multiple e ⟨_,_,section_of (OrderAttr.hull_normal G x) n,l⟩
  rw [gp_mul]
  exact kernel_le p hx r _ (gp_mem (kernel_group G x) (l.holds x (OrderAttr.in_hull _ _)) _)

theorem lcm_iff (G : FinGroup n) (u) : Lcm (Exponents G) u ↔ Least (Uniform G) u := by
  constructor
  · intro h
    obtain ⟨v,p⟩ := least_uniform G
    rw [h.unique p.lcm]
    exact p
  exact Least.lcm

end SWP.ThirdBound
