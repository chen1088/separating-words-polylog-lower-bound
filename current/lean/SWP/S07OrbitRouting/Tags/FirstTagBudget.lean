import SWP.S08OrbitComparisons.Assembly.OrbitPointSize
import SWP.S07OrbitRouting.Tags.TypePrimes

/-! # The scheduled degree budget at a point group

This is a supporting theorem for 7.2, not a completion of 7.2 itself.

Lemma 6.4 is applied directly to the point group's own schedule.  Each
charge carries its actual eligibility and quotient data, so the conclusion
is not an assumption that a subsequently constructed tag has whatever
bound is wanted.  The remaining work for 7.2 is to select distinct
isomorphism classes of these charges and identify their product with the
LCM of the assigned type primes.
-/

namespace SWP.FirstTag

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step term Model)
open SWP.OrbitPull (Eligible Lifted Attached Strict)
open SWP.Earlier (Orbit Prior Catalogue Lcm Induced Tags)
open SWP.OrbitBudget (Charge)
open SWP.CosetWords (Whole)
variable {n m b d r f : Nat} {G : FinGroup n} {P : FinGroup f} {steps : List Step}
  {A : Support.Action P r} {c : Charge}

/-- A charge scheduled at `P` in its own right, including the actual
projection supplied for its model. -/
def Admissible (P : FinGroup f) (steps : List Step) (c : Charge) : Prop :=
  ∃ p, Eligible steps c.level c.fee.model ∧
    Onto P (term P steps c.level) c.fee.model.group p

/-- Every admissible charge is an actual occurrence for 6.4. -/
theorem occurs (h : Admissible P steps c) : OrbitBudget.Occurs P steps c := by
  cases h with
  | intro p hp =>
    cases hp with
    | intro elig onto =>
      cases elig with
      | intro l spec =>
        exact ⟨l, spec.1, spec.2, p, onto⟩

/-- Constructive point-group form of the 6.4 repeated-type budget.
The pairwise-separation condition is the same one used for scheduled
charges. -/
theorem cost (input : Series.ProductInput)
    (tr : Blocks.Transitive A) (faith : Faithful A Whole) (pos : 0 < r)
    {cs : List Charge}
    (valid : ∀ c ∈ cs, Admissible P steps c)
    (rel : cs.Pairwise OrbitBudget.Separate) :
    OrbitBudget.product cs ≤ r^5 :=
  OrbitBudget.cost input tr faith pos (fun c hc => occurs (valid c hc)) rel

end

section
open SWP.Earlier (Lcm)
open SWP.OrbitBudget (Charge)

/-! ## Prime-product estimate for the first tag in Lemma 7.2 -/

/-- The finite set of prime values carried by a selected charge list. -/
def PrimeValues (prime : Charge → Nat) (cs : List Charge) (u : Nat) : Prop :=
  ∃ c, c ∈ cs ∧ u = prime c

private theorem powers_one (xs : List Nat) :
    Periods.powers (fun _ => 1) xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons p ps ih => rw [Periods.powers, ih, Nat.pow_one, List.prod_cons]

private theorem all_prime {prime : Charge → Nat} {cs : List Charge}
    (hp : ∀ c ∈ cs, Periods.Prime (prime c)) : Periods.AllPrime (cs.map prime) := by
  intro p mem
  obtain ⟨c, hc, rfl⟩ := Sweep.mem_map_cases mem
  exact hp c hc

/-- The LCM of the distinct type primes on a selected charge list is
exactly their product. -/
theorem lcm_eq_prime_product {prime : Charge → Nat} {cs : List Charge} {d : Nat}
    (hp : ∀ c ∈ cs, Periods.Prime (prime c))
    (nodup : (cs.map prime).Nodup)
    (lcm : Lcm (PrimeValues prime cs) d) :
    d = (cs.map prime).prod := by
  have ap : Periods.AllPrime (cs.map prime) := all_prime hp
  have pos : 0 < (cs.map prime).prod := by
    rw [← powers_one]
    exact Periods.powers_pos _ ap
  apply Nat.le_antisymm
  · apply Nat.le_of_dvd pos
    apply lcm.least
    intro u hu
    obtain ⟨c, hc, rfl⟩ := hu
    rw [← powers_one]
    have mem : prime c ∈ cs.map prime := Sweep.mem_map_of hc prime
    have dvd := Periods.powers_mem (fun _ => 1) mem
    rwa [Nat.pow_one] at dvd
  · apply Nat.le_of_dvd lcm.pos
    rw [← powers_one]
    apply Periods.powers_divide _ ap nodup
    intro p mem
    rw [Nat.pow_one]
    obtain ⟨c, hc, rfl⟩ := Sweep.mem_map_cases mem
    exact lcm.multiple _ ⟨c, hc, rfl⟩

/-- Prime upper bounds turn the charge-degree budget into a bound on the
product of the selected primes. -/
theorem prime_product_le {prime : Charge → Nat} {cs : List Charge} (C : Nat)
    (upper : ∀ c ∈ cs, prime c ≤ c.fee.degree ^ C) :
    (cs.map prime).prod ≤ (OrbitBudget.product cs) ^ C := by
  induction cs with
  | nil =>
    change 1 ≤ 1 ^ C
    rw [Nat.one_pow]
  | cons c cs ih =>
    change prime c * (cs.map prime).prod ≤
      (c.fee.degree * OrbitBudget.product cs) ^ C
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (upper c (List.Mem.head cs))
      (ih (fun u hu => upper u (List.Mem.tail c hu)))

end

section
open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model term)
open SWP.OrbitPull (Eligible Lifted Attached Strict)
open SWP.Earlier (Orbit Prior Catalogue Lcm Induced Tags)
open SWP.OrbitBudget (Charge Separate)
open SWP.ModelList (Equivalent)
open SWP.CosetWords (Whole)
variable {n b f : Nat} {G : FinGroup n} {steps : List Step} {O : Fin b → Orbit G steps}
  {x y : Fin b} {lab : Nat → Model → Nat}

/-! ## The actual strict-prerequisite charges and first-tag relation

`normalized` replaces an arbitrary `Prior` witness by the catalogue's
canonical labelled model while retaining the strict point lift. `select`
constructively keeps one charge per level/model class, including point-group
occurrence certificates. `first_tag_bound` identifies the resulting prime
relation with `Tags.first` exactly, including prerequisites labelled one.
The global type-prime construction consuming this theorem is in
`FirstTagGlobal.lean`.
-/

/-- The numerical part of a canonical catalogue witness. -/
def Canonical (lab : Nat → Model → Nat) (o : Orbit G steps) (D : Model) : Prop :=
  o.ell = lab o.level D ∧ Eligible steps o.level D ∧
    Series.Minimum D.group o.degree

/-- A labelled model witness for a strict prerequisite, with the point
lift retained explicitly. -/
def Witness (lab : Nat → Model → Nat) (y x : Fin b)
    (O : Fin b → Orbit G steps) : Prop :=
  ∃ D : Model, ∃ p : Fin n → Fin D.size,
    Eligible steps (O x).level D ∧
    Onto G (term G steps (O x).level) D.group p ∧
    Attached G (term G steps (O x).level) D.group p (O x).A (O x).ψ ∧
    Strict G steps (O y).level (O y).A (O y).ψ (O x).level D p ∧
    Canonical lab (O x) D

/-- Replace an arbitrary strict-prerequisite witness by the catalogue's
canonical labelled witness. The point-killing assertion is supplied by the
old witness, so no equality of model representations is assumed. -/
theorem normalized (sch : Projective.Schreier) (v : Catalogue.Valid lab (O x))
    (pr : Prior O x y) : Witness lab y x O := by
  obtain ⟨D₀,p₀,strict₀,attached₀⟩ := pr
  obtain ⟨_,D,p,eligible,onto,attached,label,_,minimum,_⟩ := v
  have lifted₀ := ((OrbitPull.strict_iff (O y).node sch).mp strict₀).2.2
  have lifted : Lifted G steps (O x).level (O y).P (O y).θ D.group p := by
    apply OrbitPull.lift (O y).node.point onto
    intro g hg unit
    apply Catalogue.kills attached hg
    exact attached₀.kill (O y).node.point lifted₀ unit
  exact ⟨D,p,eligible,onto,attached,
    (OrbitPull.strict_iff (O y).node sch).mpr
      ⟨Earlier.strict_lt strict₀,eligible,lifted⟩,label,eligible,minimum⟩

/-- A canonical earlier action occurs in the target point group's schedule. -/
theorem admissible (sch : Projective.Schreier) {D : Model}
    {p : Fin n → Fin D.size} {degree : Nat} {minimum : Series.Minimum D.group degree}
    (strict : Strict G steps (O y).level (O y).A (O y).ψ (O x).level D p)
    (_attached : Attached G (term G steps (O x).level) D.group p (O x).A (O x).ψ)
    (eligible : Eligible steps (O x).level D)
    (_onto : Onto G (term G steps (O x).level) D.group p) :
    Admissible (O y).P steps ⟨(O x).level,D,degree,minimum⟩ := by
  obtain ⟨lift,liftOnto,liftLaw⟩ :=
    ((OrbitPull.strict_iff (O y).node sch).mp strict).2.2
  exact ⟨lift,eligible,liftOnto⟩

/-- The projective on-the-whole-group verifier used to decide isomorphism. -/
private def isoHit (D E : Model) (f : Fin D.size → Fin E.size) : Bool := by
  letI : DecidablePred (@Whole D.size) := fun _ => isTrue trivial
  exact @decide _ (Schedule.ontoDec D.group Whole E.group f)

private theorem isoHit_iff {D E : Model} (f : Fin D.size → Fin E.size) :
    isoHit D E f = true ↔ @Onto D.size E.size D.group Whole E.group f := by
  let _ : DecidablePred (@Whole D.size) := fun _ => isTrue trivial
  unfold isoHit
  exact ⟨@of_decide_eq_true _ (Schedule.ontoDec D.group Whole E.group f),
    @decide_eq_true _ (Schedule.ontoDec D.group Whole E.group f)⟩

/-- A complete finite-table Boolean isomorphism test. -/
def isoBool (D E : Model) : Bool :=
  Periods.anyHit (isoHit D E) (Catalog.vectors (Catalog.points E.size) D.size)

theorem isoBool_iff {D E : Model} : isoBool D E = true ↔ Equivalent D E := by
  constructor
  · intro hit
    obtain ⟨f,_,h⟩ := Periods.hit_iff.mp hit
    have ep := (isoHit_iff f).mp h
    exact ⟨f,fun x y => ep.mul x y trivial trivial,fun z => by
      obtain ⟨x,_,rfl⟩ := ep.surj z
      exact ⟨x,rfl⟩⟩
  · rintro ⟨f,epi⟩
    have ep : @Onto D.size E.size D.group Whole E.group f :=
      ⟨fun x y _ _ => epi.map_mul x y,fun z => by
        obtain ⟨x,rfl⟩ := epi.onto z
        exact ⟨x,trivial,rfl⟩⟩
    obtain ⟨g,mem,eq⟩ := Catalog.vector Catalog.point f
    apply Periods.hit_iff.mpr
    refine ⟨g,mem,(isoHit_iff g).mpr ?_⟩
    constructor
    · intro x y _ _
      rw [eq,eq,eq,ep.mul x y trivial trivial]
    intro z
    obtain ⟨x,_,e⟩ := ep.surj z
    exact ⟨x,trivial,(eq x).trans e⟩

private def equivalentDec (D E : Model) : Decidable (Equivalent D E) := by
  by_cases h : isoBool D E = true
  · exact .isTrue (isoBool_iff.mp h)
  · exact .isFalse (fun e => h (isoBool_iff.mpr e))

/-- Two charges with the same level and model class. -/
def SameType (c u : Charge) : Prop :=
  c.level = u.level ∧ Equivalent c.fee.model u.fee.model

private theorem SameType.refl (c : Charge) : SameType c c :=
  ⟨rfl,Equivalent.refl _⟩

private theorem SameType.separate {c u : Charge} (h : ¬SameType c u) : Separate c u := by
  by_cases level : c.level = u.level
  · exact Or.inr (fun e => h ⟨level,e⟩)
  exact Or.inl level

private def sameDec (c u : Charge) : Decidable (SameType c u) := by
  by_cases level : c.level = u.level
  · cases equivalentDec c.fee.model u.fee.model with
    | isTrue eq => exact .isTrue ⟨level,eq⟩
    | isFalse ne => exact .isFalse (fun h => ne h.2)
  exact .isFalse (fun h => level h.1)

private def someSame (c : Charge) : (cs : List Charge) →
    Decidable (∃ u, u ∈ cs ∧ SameType c u)
  | [] => .isFalse (fun ⟨_,m,_⟩ => nomatch m)
  | u::us =>
    match sameDec c u, someSame c us with
    | .isTrue h, _ => .isTrue ⟨u,List.Mem.head us,h⟩
    | _, .isTrue h => .isTrue (by
        obtain ⟨v,m,t⟩ := h
        exact ⟨v,List.Mem.tail u m,t⟩)
    | .isFalse h, .isFalse no => .isFalse (by
        rintro ⟨v,m,t⟩
        cases m with
        | head => exact h t
        | tail _ m => exact no ⟨v,m,t⟩)

/-- A retained canonical source for a charge. -/
def Source (lab : Nat → Model → Nat) (L : Nat) (y : Fin b)
    (O : Fin b → Orbit G steps) (c : Charge) : Prop :=
  ∃ x, ∃ D, Canonical lab (O x) D ∧ Prior O x y ∧ L < (O x).degree ∧
    c.level = (O x).level ∧ c.fee.model = D ∧
      c.fee.degree = (O x).degree

/-- The old prerequisite's tagged prime is covered by a retained class. -/
def Covers (lab : Nat → Model → Nat) (_y x : Fin b)
    (O : Fin b → Orbit G steps) (c : Charge) : Prop :=
  ∃ D : Model, ∃ h : Canonical lab (O x) D,
    SameType ⟨(O x).level,D,(O x).degree,h.2.2⟩ c

/-- Select one admissible charge per level/model class, retaining every old
labelled prerequisite. -/
theorem select (sch : Projective.Schreier) (cat : Catalogue.Ready lab O)
    (L : Nat) (xs : List (Fin b)) :
    ∃ cs : List Charge,
      (∀ c, c ∈ cs → Source lab L y O c) ∧
      cs.Pairwise Separate ∧
      (∀ c, c ∈ cs → Admissible (O y).P steps c) ∧
      ∀ x, x ∈ xs → Prior O x y → L < (O x).degree →
        ∃ c, c ∈ cs ∧ Covers lab y x O c := by
  induction xs with
  | nil =>
    refine ⟨[],?_,List.Pairwise.nil,?_,?_⟩
    · intro c h
      nomatch h
    · intro c h
      nomatch h
    · intro x h
      nomatch h
  | cons x xs ih =>
    obtain ⟨cs,src,sep,adm,covered⟩ := ih
    by_cases small : (O x).degree ≤ L
    · refine ⟨cs,src,sep,adm,?_⟩
      intro z zm old large
      cases zm with
      | head => exact (Nat.not_lt_of_ge small large).elim
      | tail _ zm => exact covered z zm old large
    rcases cat.cases sch x y with pr | no
    · obtain ⟨D,p,eligible,onto,attached,strict,canon⟩ := normalized sch (cat.valid x) pr
      let c : Charge := ⟨(O x).level,D,(O x).degree,canon.2.2⟩
      cases someSame c cs with
      | isTrue found =>
        obtain ⟨u,mem,same⟩ := found
        refine ⟨cs,src,sep,adm,?_⟩
        intro z zm old large
        cases zm with
        | head => exact ⟨u,mem,D,canon,same⟩
        | tail _ zm => exact covered z zm old large
      | isFalse fresh =>
        refine ⟨c::cs,?_,?_,?_,?_⟩
        · intro u um
          cases um with
          | head =>
            exact ⟨x,D,canon,pr,Nat.lt_of_not_le small,rfl,rfl,rfl⟩
          | tail _ um => exact src u um
        · refine .cons ?_ sep
          intro u um
          exact SameType.separate (fun same => fresh ⟨u,um,same⟩)
        · intro u um
          cases um with
          | head => exact admissible sch strict attached eligible onto
          | tail _ um => exact adm u um
        · intro z zm old large
          cases zm with
          | head =>
            exact ⟨c,List.Mem.head cs,D,canon,SameType.refl c⟩
          | tail _ zm =>
            obtain ⟨v,vm,cov⟩ := covered z zm old large
            exact ⟨v,List.Mem.tail c vm,cov⟩
    · refine ⟨cs,src,sep,adm,?_⟩
      intro z zm old large
      cases zm with
      | head => exact (no old).elim
      | tail _ zm => exact covered z zm old large

/-- A global assignment of type primes for all high-minimum-degree models
eligible in this finite schedule. Equivalent models at one level receive
the same prime, and different scheduled classes receive different primes. -/
def PrimeLabels (lab : Nat → Model → Nat) (steps : List Step)
    (L C : Nat) : Prop :=
  (∀ i D d, Eligible steps i D → Series.Minimum D.group d → L < d →
    Periods.Prime (lab i D) ∧ d ≤ lab i D ∧ lab i D ≤ d^C) ∧
  (∀ i D j E d e, Eligible steps i D → Eligible steps j E →
    Series.Minimum D.group d → Series.Minimum E.group e →
    L < d → L < e →
    (i ≠ j ∨ ¬Equivalent D E) → lab i D ≠ lab j E) ∧
  (∀ i D E, Eligible steps i D → Eligible steps i E → Equivalent D E →
    lab i D = lab i E)

theorem PrimeLabels.same {lab : Nat → Model → Nat} {steps : List Step} {L C : Nat}
    {i j : Nat} {D E : Model} {d e : Nat} (p : PrimeLabels lab steps L C)
    (eligibleD : Eligible steps i D) (eligibleE : Eligible steps j E)
    (_minD : Series.Minimum D.group d) (_minE : Series.Minimum E.group e)
    (_largeD : L < d) (_largeE : L < e) (level : i = j) (eq : Equivalent D E) :
    lab i D = lab j E := by
  subst j
  exact p.2.2 i D E eligibleD eligibleE eq

/-- Bound the actual first-tag LCM, not merely an auxiliary selected LCM. -/
theorem first_tag_bound (sch : Projective.Schreier) (cat : Catalogue.Ready lab O)
    {L C K r : Nat} {S : Fin a → Fin n} {xs : List (PositiveWord a)}
    {D₀ E₀ F₀ : Fin b → Nat} (tag : Tags L S O xs D₀ E₀ F₀)
    (pl : PrimeLabels lab steps L C)
    (input : Series.ProductInput) {A : Support.Action (O y).P r}
    (tr : Blocks.Transitive A) (faith : Faithful A Whole) (pos : 0 < r)
    (fit : r ≤ K * K) : D₀ y ≤ 2^(DyadicCalendar.ceilLog (K^(10*C))) := by
  obtain ⟨cs,src,rel,adm,cov⟩ := select (y:=y) sch cat L (Catalog.points b)
  let prime : Charge → Nat := fun c => lab c.level c.fee.model
  have hp : ∀ c, c ∈ cs → Periods.Prime (prime c) := by
    intro c hc
    obtain ⟨z,D,can,pr,largeZ,level,model,degree⟩ := src c hc
    have bounds := pl.1 _ _ _ can.2.1 can.2.2 largeZ
    unfold prime
    rw [level,model]
    exact bounds.1
  have upper : ∀ c, c ∈ cs → prime c ≤ c.fee.degree^C := by
    intro c hc
    obtain ⟨z,D,can,pr,largeZ,level,model,degree⟩ := src c hc
    have bounds := pl.1 _ _ _ can.2.1 can.2.2 largeZ
    unfold prime
    rw [level,model,degree]
    exact bounds.2.2
  have distinct : ∀ {c u}, c ∈ cs → u ∈ cs → Separate c u →
      prime c ≠ prime u := by
    intro c u hc hu sep
    obtain ⟨z,D,can,pr,largeZ,level,model,degree⟩ := src c hc
    obtain ⟨w,E,can',pr',largeW,level',model',degree'⟩ := src u hu
    unfold prime
    rw [level,model,level',model']
    apply pl.2.1 _ _ _ _ _ _ can.2.1 can'.2.1 can.2.2 can'.2.2
      largeZ largeW
    cases sep with
    | inl ne =>
      exact Or.inl (fun eq => ne (level.trans (eq.trans level'.symm)))
    | inr diff =>
      refine Or.inr (fun eq => ?_)
      have diff' : OrbitBudget.Different D E := by rwa [← model,← model']
      exact diff' eq
  have nodup : (cs.map prime).Nodup :=
    List.pairwise_map.mpr (rel.imp_of_mem distinct)
  have lcm : Lcm (PrimeValues prime cs) (D₀ y) := by
    refine ⟨tag.first y |>.pos,?_,?_⟩
    · intro u hu
      obtain ⟨c,hc,rfl⟩ := hu
      obtain ⟨z,D,can,pr,largeZ,level,model,degree⟩ := src c hc
      have eq : (O z).label L = prime c := by
        unfold Earlier.Orbit.label prime
        rw [ite_eq_right (Nat.not_le_of_lt largeZ),can.1,level,model]
      have induced : Induced O (fun x => (O x).label L) y (prime c) :=
        ⟨z,pr,eq.symm⟩
      exact (tag.first y).multiple (prime c) induced
    · intro k cover
      apply (tag.first y).least
      intro u hu
      obtain ⟨z,pr,eq⟩ := hu
      subst u
      by_cases small : (O z).degree ≤ L
      · change (if (O z).degree ≤ L then 1 else (O z).ell) ∣ k
        rw [ite_eq_left small]
        exact Nat.one_dvd _
      obtain ⟨c,hc,D,can,same⟩ := cov z (Catalog.point z) pr (Nat.lt_of_not_le small)
      obtain ⟨w,E,can',pr',largeW,level,model,degree⟩ := src c hc
      have levelEq : (O z).level = (O w).level := same.1.trans level
      have equiv : Equivalent D E := by rw [← model]; exact same.2
      have eq := pl.same can.2.1 can'.2.1 can.2.2 can'.2.2
        (Nat.lt_of_not_le small) largeW levelEq equiv
      have value : (O z).label L = prime c := by
        unfold Earlier.Orbit.label prime
        rw [ite_eq_right small,can.1,eq,level,model]
      have dvd : prime c ∣ k := cover (prime c) ⟨c,hc,rfl⟩
      change (O z).label L ∣ k
      rwa [value]
  have eq := lcm_eq_prime_product hp nodup lcm
  have product := prime_product_le C upper
  have budget := cost input tr faith pos adm rel
  have power : (OrbitBudget.product cs)^C ≤ (r^5)^C :=
    Nat.pow_le_pow_left budget C
  have hr : D₀ y ≤ r^(5*C) := by
    rw [eq]
    exact Nat.le_trans product (Nat.le_trans power
      (Nat.le_of_eq (Nat.pow_mul r 5 C).symm))
  have lim := hr.trans (Nat.pow_le_pow_left fit (5*C))
  rw [← Nat.pow_two,← Nat.pow_mul,← Nat.mul_assoc] at lim
  exact lim.trans (DyadicCalendar.ceilLog_spec (K^(10*C))).1

end

end SWP.FirstTag
