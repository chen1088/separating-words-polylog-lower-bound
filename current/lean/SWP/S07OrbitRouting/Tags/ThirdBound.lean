import SWP.S07OrbitRouting.Tags.ThirdBoundPower

/-! # Every radical in a quotient gives a divisor of the same exponent -/

namespace SWP.ThirdBound
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.OrbitTests (Radical)
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h i j k l m n q r s t u v w C K L N : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {D : Fin n → Prop} {π : Fin n → Fin m} {x y z : Fin n}
open SWP.OrderAttr (series Point)
open SWP.Affine (gp)
open SWP.SimpleQuotients (Epi)
open SWP.Earlier (Attribute Order Lcm)

section

def Common (G : FinGroup n) (c : Nat) := Lcm (Exponents G) c

theorem common (G : FinGroup n) : ∃ c, Common G c := by
  obtain ⟨c,p⟩ := least_uniform G
  exact ⟨c,p.lcm⟩

theorem Common.returns (p : Common G c) : Uniform G c :=
  ((lcm_iff G c).mp p).holds

theorem Common.degree (p : Common G c) (input : Series.ProductInput) (point : Point A k) :
    c ≤ d^5 := by
  obtain ⟨u,pos,le,w⟩ := uniform input point
  exact Nat.le_trans (Nat.le_of_dvd pos (((lcm_iff G c).mp p).least _ w)) le

theorem power_bound (few : d ≤ k^2) : d^5 ≤ k^10 := by
  have e := Nat.pow_le_pow_left few 5
  rw [← Nat.pow_mul] at e
  exact e

theorem transfer (ep : Epi G T π) {B₀ : Fin m → Prop} (h : FiniteSubgroup G D)
    (p : ∀ x, D x → B₀ (π x)) (r) : ∀ x, series G D r x → series T B₀ r (π x) := by
  induction r with
  | zero => exact p
  | succ r ih =>
    intro x hx
    exact Schedule.derived_into (OrderAttr.group h r)
      (fun a b _ _ => ep.map_mul a b) ih hx

theorem Common.kill (p : Common G c) (h : Radical G x) : gp G x c = G.one := by
  obtain ⟨D,n,s,hx⟩ := h
  obtain ⟨i,u⟩ := reach s
  exact u _ (p.returns D n i x hx)

theorem Common.quotient {z : Fin m} (p : Common G c) (ep : Epi G T π)
    (h : Radical T z) : gp T z c = T.one := by
  obtain ⟨x,rfl⟩ := ep.onto z
  obtain ⟨D,n,s,hx⟩ := h
  obtain ⟨i,u⟩ := reach s
  have normal := OrbitTests.inverse_image ep n
  have r := p.returns _ normal i x hx
  have h := u _ (transfer ep (B₀:=D) normal.group (fun _ a => a) i _ r)
  rw [← map_gp (whole_subgroup G) (show Hom G Whole T π from fun a b _ _ =>
    ep.map_mul a b) (show Whole x from trivial) c]
  exact h

theorem divides (h : Order G x u) (ret : gp G x c = G.one) : u ∣ c :=
  OrderAttr.return_odd (L:=0) h (by rw [Nat.pow_zero,Nat.one_mul]; exact ret)

variable {φ : PositiveWord b → Fin n} {ψ : PositiveWord b → Fin m} {xs : List (PositiveWord b)}

theorem Common.local_attr (p : Common G c) (h : Attribute G φ xs u) : u ∣ c := by
  apply h.least
  rintro v ⟨w,_,rad,ord⟩
  exact divides ord (p.kill rad)

theorem Common.push_attr (p : Common G c) (ep : Epi G T π)
    (h : Attribute T ψ xs u) : u ∣ c := by
  apply h.least
  rintro v ⟨w,_,rad,ord⟩
  exact divides ord (p.quotient ep rad)

end

section
open Earlier (Tags Prior Catalogue)
open Schedule (Step)
open ExtraCalls (Keys Weights Parent)
open AltInvert (Dictionary)
variable {steps : List Step} {O : Fin r → Earlier.Orbit G steps} {D₀ E₀ F₀ : Fin r → Nat}
  {xs : List (PositiveWord b)} {o : Fin r} {Z : Keys O q} {f₁ f₂ d₁ d₂ : Fin q → Nat}
  {I : Dictionary b b}

/-! ## Both order quantities divide the exponent of one point group -/

theorem point_quotient (o : Earlier.Orbit G steps) : ∃ f, Epi o.A o.P f := by
  have onto : Onto G Whole o.P o.θ :=
    ⟨fun x y _ _ => o.node.point.map_mul x y,fun z => (Schedule.whole o.node.point).onto z trivial⟩
  obtain ⟨q,e,_⟩ := (Schedule.whole o.node.action).descend onto
    (fun _ _ hx => o.node.point_kernel hx)
  refine ⟨q,fun _ _ => e.mul _ _ trivial trivial,?_⟩
  intro z
  obtain ⟨x,_,eq⟩ := e.surj z
  exact ⟨x,eq⟩

theorem quotient_of_prior (sch : Projective.Schreier) {x : Fin r} (h : Prior O x o) :
    ∃ f, Epi (O o).P (O x).P f := by
  obtain ⟨_,_,pr,att⟩ := h
  obtain ⟨f,ep,_,_⟩ := OrbitPull.factors (O o).node sch pr att
  obtain ⟨g,e⟩ := point_quotient (O x)
  refine ⟨fun a => g (f a),?_,?_⟩
  · intro a b
    rw [ep.map_mul,e.map_mul]
  intro z
  obtain ⟨u,rfl⟩ := e.onto z
  obtain ⟨v,rfl⟩ := ep.onto u
  exact ⟨v,rfl⟩

theorem Common.type_order (p : Common (O o).P c) (sch : Projective.Schreier)
    (tags : Tags L S O xs D₀ E₀ F₀) : F₀ o ∣ c ∧ E₀ o ∣ c := by
  refine ⟨p.local_attr (tags.attr o),?_⟩
  apply (tags.second o).least
  rintro _ ⟨x,pr,rfl⟩
  obtain ⟨_,ep⟩ := quotient_of_prior sch pr
  exact p.push_attr ep (tags.attr x)

theorem bound (input : Series.ProductInput) (sch : Projective.Schreier)
    (tags : Tags L S O xs D₀ E₀ F₀) (pt : RecordRead.Point (O o) k) :
    ∃ c l, Common (O o).P c ∧ Lcm (fun i => i = F₀ o ∨ i = E₀ o) l ∧
      l ∣ c ∧ c ≤ pt.d^5 ∧ pt.d^5 ≤ k^10 := by
  obtain ⟨c,h⟩ := common (O o).P
  obtain ⟨a,b⟩ := h.type_order sch tags
  obtain ⟨l,pos,p,q,min⟩ := Earlier.pair (tags.attr o).pos (tags.second o).pos
  refine ⟨c,l,h,⟨pos,?_,?_⟩,min c a b,h.degree input pt.small,power_bound pt.small.few⟩
  · rintro _ (rfl | rfl)
    · exact p
    exact q
  exact fun u mul => min _ (mul _ (.inl rfl)) (mul _ (.inr rfl))

theorem caps (input : Series.ProductInput) (sch : Projective.Schreier)
    (tags : Tags L S O xs D₀ E₀ F₀) (pt : RecordRead.Point (O o) k) :
    F₀ o ≤ k^10 ∧ E₀ o ≤ k^10 := by
  obtain ⟨c,h⟩ := common (O o).P
  have le := Nat.le_trans (h.degree input pt.small) (power_bound pt.small.few)
  obtain ⟨a,b⟩ := h.type_order sch tags
  exact ⟨Nat.le_trans (Nat.le_of_dvd h.pos a) le,Nat.le_trans (Nat.le_of_dvd h.pos b) le⟩

theorem data (input : Series.ProductInput) (sch : Projective.Schreier)
    (tags : Tags L S O xs D₀ E₀ F₀) (pt : ∀ x, RecordRead.Point (O x) k)
    (first : Weights Z (fun x => (O x).label L) D₀ f₁ d₁)
    (second : Weights Z F₀ E₀ f₂ d₂)
    (labels : ∀ x, ¬2 ∣ (O x).ell) (types : ∀ x, D₀ x ≤ K) :
    TwoLeaves.Data Z S L K (k^10) xs D₀ E₀ F₀ f₁ f₂ d₁ d₂ :=
  ⟨tags,first,second,labels,types,fun x => (caps input sch tags (pt x)).2⟩

end

section
open Earlier (Tags Prior Catalogue)
open Schedule (Step)
open ExtraCalls (Keys Weights Parent)
open AltInvert (Dictionary)
variable {steps : List Step} {O : Fin r → Earlier.Orbit G steps} {D₀ E₀ F₀ : Fin r → Nat}
  {xs : List (PositiveWord b)} {o : Fin r} {Z : Keys O q} {f₁ f₂ d₁ d₂ : Fin q → Nat}
  {I : Dictionary b b}
open TwoLeaves (Runs Visit Indexed)
open SWP.Periods (PeriodTree)
open Earlier (Slot Family Setup Plan)
open Successive (Row)
variable {P₁ P₂ : Fin N → Nat} {W : Dictionary b a} {ss : List Slot} {rs : Fin N → List (Row b)}
  {bs : Fin N → Dictionary b b} {A₀ A₁ A₂ : Fin q → Prop} {tr₀ tr₁ : Periods.Tree}
  {tags₃ : Fin N → Fin r → Nat}

/-! ## The unfiltered third tag divides the same exponent at every surviving orbit -/

theorem third (sch : Projective.Schreier) (cat : Catalogue O)
    (gen : EdgeRead.Generated G S) (pt : RecordRead.Point (O o) k)
    (h : Common (O o).P c) (fix : ∀ x, Prior O x o → (O x).good S I)
    (p : RecordRead.Third (pt.model gen) I u) : u ∣ c := by
  apply p.least
  rintro v ⟨i,_,ord⟩
  change Order (O o).P (evalPositive (O o).P (fun j => (O o).θ (S j)) (Loops.err I i)) v at ord
  rw [pt.positive gen] at ord
  exact divides ord (h.kill (Earlier.radical sch cat fix i))

theorem third_caps (input : Series.ProductInput) (sch : Projective.Schreier) (cat : Catalogue O)
    (gen : EdgeRead.Generated G S) (pt : RecordRead.Point (O o) k)
    (fix : ∀ x, Prior O x o → (O x).good S I)
    (p : RecordRead.Third (pt.model gen) I u) :
    ∃ c, Common (O o).P c ∧ u ∣ c ∧ c ≤ k^10 ∧ u ≤ k^10 := by
  obtain ⟨c,h⟩ := common (O o).P
  have dv := third sch cat gen pt h fix p
  have le := Nat.le_trans (h.degree input pt.small) (power_bound pt.small.few)
  exact ⟨c,h,dv,le,Nat.le_trans (Nat.le_of_dvd h.pos dv) le⟩

theorem tags_exist (gen : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) k)
    (bs : Fin N → Dictionary b b) :
    ∃ tags₃ : Fin N → Fin r → Nat, ∀ i x,
      RecordRead.Third ((pt x).model gen) (bs i) (tags₃ i x) := by
  apply CosetWords.finite_selection (fun i (t : Fin r → Nat) => ∀ x,
    RecordRead.Third ((pt x).model gen) (bs i) (t x))
  intro i
  exact CosetWords.finite_selection (fun x => RecordRead.Third ((pt x).model gen) (bs i))
    (fun x => RecordRead.third_exists _ _)

theorem resident {i : Fin N} (input : Series.ProductInput) (sch : Projective.Schreier) (cat : Catalogue O)
    (gen : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) k)
    (read : ∀ i x, RecordRead.Third ((pt x).model gen) (bs i) (tags₃ i x))
    (run : ∀ u, A₂ u → ∀ y, Parent Z u y → D₀ y ∣ P₁ i ∧ E₀ y ∣ P₂ i ∧
      ∀ x, Prior O x y → (O x).good S (bs i)) (u) (hu : A₂ u) (y) (h : Parent Z u y) :
    ∃ c, Common (O y).P c ∧ tags₃ i y ∣ c ∧ c ≤ k^10 ∧ tags₃ i y ≤ k^10 :=
  third_caps input sch cat gen (pt y) (run u hu y h).2.2 (read i y)

/-! ## All third tags at a second-tree leaf on the chosen run, with the failure bit ruled out -/

theorem current (input : Series.ProductInput) (sch : Projective.Schreier)
    (cat : Catalogue O) (gen : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) K)
    (tags : Tags (ceilLog K) S O xs D₀ E₀ F₀)
    (first : Weights Z (fun x => (O x).label (ceilLog K)) D₀ f₁ d₁)
    (second : Weights Z F₀ E₀ f₂ d₂)
    (labels : ∀ x, ¬2 ∣ (O x).ell) (types : ∀ x, D₀ x ≤ L)
    (runs : Runs L (K^10) P₁ P₂) (idx : Indexed Z A₀)
    (t₁ : PeriodTree L steps.length tr₀) (t₂ : PeriodTree (K^10) steps.length tr₁)
    (p : Visit Z d₁ tr₀ A₀ A₁ d) (r : Visit Z d₂ tr₁ A₁ A₂ e)
    (fam : Family K h C s t W ss P₁ P₂ rs bs xs)
    (ready : ∀ x, Setup K (O x)) (plan : Plan (ceilLog K) W S O 0 ss)
    (read : ∀ i x, RecordRead.Third ((pt x).model gen) (bs i) (tags₃ i x)) :
    ∃ i, ∀ u, A₂ u → ∀ y, Parent Z u y → D₀ y ∣ P₁ i ∧ E₀ y ∣ P₂ i ∧
      (∀ x, Prior O x y → (O x).good S (bs i)) ∧
      (∃ c, Common (O y).P c ∧ F₀ y ∣ c ∧ E₀ y ∣ c ∧ tags₃ i y ∣ c ∧ c ≤ K^10) ∧
      (∃ j : Fin (K^10), tags₃ i y = j.val+1 ∧ ∀ z : Fin (K^10), tags₃ i y = z.val+1 → j = z) := by
  have setup := data input sch tags pt first second labels types
  obtain ⟨i,pass⟩ := TwoLeaves.simultaneous setup runs idx t₁ t₂ p r fam sch cat ready plan
  refine ⟨i,?_⟩
  intro u hu y parent
  obtain ⟨a,b,earlier⟩ := pass u hu y parent
  obtain ⟨c,h,dv,le,cap⟩ := resident input sch cat gen pt read pass u hu y parent
  obtain ⟨f,g⟩ := h.type_order sch tags
  exact ⟨a,b,earlier,⟨c,h,f,g,dv,le⟩,
    (RecordRead.one_or_failure (read _ _) _).mpr (Nat.not_lt_of_ge cap)⟩

end

end SWP.ThirdBound
