import SWP.S06FactorActions.Orbits.OrbitTests

/-! # The action and point quotients of a coordinate orbit -/

namespace SWP.OrbitPull
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (term Model Step Maps Derived)
open SWP.OrbitBudget (entry earlier)
open SWP.OrbitAction (Coordinates Wreath Realizes)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi NonabelianSimple comm)
variable {n m b d r k s i j t u v : Nat} {G : FinGroup n} {A : FinGroup m} {P : FinGroup r}
  {D : FinGroup d} {H K : Fin n → Prop} {ψ : Fin n → Fin m} {θ : Fin n → Fin r} {p : Fin n → Fin d}
  {x y z g h : Fin n} {steps : List Step} {l : List Model}

/- A numbered action image and its point image. Both quotient maps
are specified by their actual kernels. -/
set_option genInjectivity false in
structure Node (G : FinGroup n) (H : Fin n → Prop) (A : FinGroup m) (ψ : Fin n → Fin m)
    (P : FinGroup r) (θ : Fin n → Fin r) where
  b : Nat
  d : Nat
  T : FinGroup d
  π : Fin b → Fin n → Fin d
  F : Support.Action G b
  σ : Fin n → Fin b → Fin d → Fin d
  coord : Coordinates G H T π
  wreath : Wreath G T F σ
  law : Realizes G H T π F σ
  action : Epi G A ψ
  point : Epi G P θ
  kernel : ∀ x, ψ x = A.one ↔ ∀ i y, H y → π i (conjugate G x y) = π i y
  fixed : ∀ x, θ x = P.one ↔ ∀ i, F.act x i = i

theorem Node.point_kernel (a : Node G H A ψ P θ) (hx : ψ x = A.one) : θ x = P.one :=
  (a.fixed x).mpr (((OrbitTests.action_kernel a.coord a.wreath a.law x).mp
    ((a.kernel _).mp hx)).1)

theorem Node.inside (a : Node G H A ψ P θ) (hx : H x) (i) : a.F.act x i = i := by
  have send : OrbitAction.Sends G H a.T a.π x i i := by
    intro y hy
    have hom : Hom G H a.T (a.π i) := (a.coord.onto i).mul
    rw [hom.conj a.coord.normal.group hx hy]
    constructor
    · intro eq
      have h := congrArg (conjugate a.T (a.T.inv (a.π i x))) eq
      rw [← conjugate_mul,a.T.inv_mul,conjugate_one,conjugate_identity] at h
      exact h
    intro eq
    rw [eq,conjugate_identity]
  apply OrbitAction.Sends.unique a.coord _ send
  intro y hy
  rw [← a.law _ _ _ hy]
  have unit : a.σ x i a.T.one = a.T.one :=
    (show KernelTests.Hom a.T a.T (a.σ x i) from (a.wreath.auto x i).mul).one
  exact ⟨fun h => (a.wreath.auto x i).inj _ _ (h.trans unit.symm),fun h => (congrArg _ h).trans unit⟩

theorem Node.inner (a : Node G H A ψ P θ) (hx : H x) (i z) :
    a.σ x i z = conjugate a.T (a.π i x) z := by
  obtain ⟨y,hy,rfl⟩ := (a.coord.onto i).surj z
  have hom : Hom G H a.T (a.π i) := (a.coord.onto i).mul
  rw [a.law _ _ _ hy,a.inside hx,hom.conj a.coord.normal.group hx hy]

theorem Node.identify (a : Node G H A ψ P θ) (h : θ x = P.one) (hy : H y)
    (eq : ∀ i z, a.σ x i z = conjugate a.T (a.π i y) z) : ψ x = ψ y := by
  apply (SimpleQuotients.ratio_one _ _ _).mp
  rw [← a.action.inv,← a.action.map_mul]
  apply (a.kernel _).mpr
  intro i z hz
  have mem := (a.coord.conj (G.inv y)).into _ hz
  have e := a.law x i _ mem
  rw [(a.fixed _).mp h,eq,← a.inner hy,a.law _ _ _ mem,a.inside hy,
    ← conjugate_mul,G.mul_inv,conjugate_one,← conjugate_mul] at e
  exact e.symm

section
variable {T : FinGroup t} {π : Fin b → Fin n → Fin t}

/-! ## Constructing the two numbered quotient actions -/

def TrivialAction (G : FinGroup n) (H : Fin n → Prop) (π : Fin b → Fin n → Fin t) (x) :=
  ∀ i y, H y → π i (conjugate G x y) = π i y

instance [DecidablePred H] : DecidablePred (TrivialAction G H π) :=
  fun x => inferInstanceAs (Decidable (∀ i y, H y → π i (conjugate G x y) = π i y))

theorem kernel_normal (a : Coordinates G H T π) : SimpleQuotients.Normal G (TrivialAction G H π) := by
  apply SimpleQuotients.normal_of_closed
  · apply Restriction.monoid
    · intro i y _
      rw [conjugate_one]
    intro x z hx hz i y hy
    rw [conjugate_mul,hx i _ ((a.conj _).into _ hy),hz _ _ hy]
  intro g x hx i y hy
  obtain ⟨j,s⟩ := a.closed (G.inv g) i
  obtain ⟨u,auto,e⟩ := OrbitAction.label a s
  apply auto.inj
  rw [e _ ((a.conj _).into _ hy),e _ hy,← conjugate_mul]
  have eq : G.mul (G.inv g) (conjugate G g x) = G.mul x (G.inv g) := by
    rw [conjugate,← G.mul_assoc,← G.mul_assoc,G.inv_mul,G.one_mul]
  rw [eq,conjugate_mul,hx j _ ((a.conj _).into _ hy)]

end

/-! ## The derived series on a subgroup fixing every point -/

def series (G : FinGroup n) (H : Fin n → Prop) : Nat → Fin n → Prop
  | 0 => H
  | k+1 => Derived G (series G H k)

instance seriesDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] :
    (k : Nat) → DecidablePred (series G H k)
  | 0 => inferInstanceAs (DecidablePred H)
  | k+1 =>
    letI := seriesDec G H k
    Schedule.derivedDec G _

theorem series_group (h : FiniteSubgroup G H) (k) : FiniteSubgroup G (series G H k) := by
  cases k with
  | zero => exact h
  | succ k => exact Schedule.derived_group _ _

theorem series_sub (h : FiniteSubgroup G H) (k x) (hx : series G H k x) : H x := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ih (Schedule.derived_sub (series_group h k) _ hx)

theorem onto_derived [DecidablePred H] (h : FiniteSubgroup G H)
    (hs : NonabelianSimple D) (ep : Onto G H D p) : Onto G (Derived G H) D p := by
  apply (Schedule.derived_normal h).full h ep hs
  obtain ⟨a,b,ne⟩ := hs.1
  obtain ⟨x,hx,rfl⟩ := ep.surj a
  obtain ⟨y,hy,rfl⟩ := ep.surj b
  refine ⟨_,Schedule.derived_mem hx hy,?_⟩
  rw [Schedule.comm_map h (show Hom G H D p from ep.mul) hx hy]
  exact fun e => ne ((SimpleQuotients.comm_one _ _ _).mp e)

theorem onto_series [DecidablePred H] (h : FiniteSubgroup G H)
    (hs : NonabelianSimple D) (ep : Onto G H D p) (k) : Onto G (series G H k) D p := by
  induction k with
  | zero => exact ep
  | succ k ih => exact onto_derived (series_group h _) hs ih

theorem Node.mul (a : Node G H A ψ P θ) (hy : θ y = P.one) (x i z) :
    a.σ (G.mul x y) i z = a.σ x i (a.σ y i z) := by
  rw [a.wreath.mul,(a.fixed _).mp hy]

theorem Node.inv (a : Node G H A ψ P θ) (hx : θ x = P.one) (i) :
    Projective.Inverses (a.σ x i) (a.σ (G.inv x) i) := by
  have h := a.point.ker.1.2.2 _ hx
  exact ⟨fun z => by rw [← a.mul h,G.mul_inv,a.wreath.one],
    fun z => by rw [← a.mul hx,G.inv_mul,a.wreath.one]⟩

theorem Node.derived (a : Node G H A ψ P θ) (h : FiniteSubgroup G K)
    (fix : ∀ x, K x → θ x = P.one) (k i) :
    ∀ x, series G K k x → Projective.Derived a.T k (a.σ x i) := by
  induction k with
  | zero =>
    intro x hx
    exact .start ⟨⟨_,a.inv (fix x hx) i⟩,(a.wreath.auto _ _).mul⟩
  | succ k ih =>
    let R := fun x => K x ∧ Projective.Derived a.T (k+1) (a.σ x i)
    have sub : FiniteSubgroup G R := by
      apply Restriction.monoid
      · exact ⟨h.1,.one (a.wreath.one i)⟩
      intro x y hx hy
      exact ⟨h.2.1 _ _ hx.1 hy.1,.mul hx.2 hy.2 (a.mul (fix y hy.1) x i)⟩
    intro x hx
    change Derived G (series G K k) x at hx
    refine (hx _ sub ?_).2
    intro y z hy hz
    have py := series_sub h k y hy
    have pz := series_sub h k z hz
    refine ⟨OrbitTests.bracket h py pz,.comm (ih y hy) (ih z hz)
      (a.inv (fix _ py) i) (a.inv (fix _ pz) i) ?_⟩
    intro u
    rw [SimpleQuotients.comm,conjugate,a.mul (fix _ (h.2.2 _ pz)),a.mul (fix _ (h.2.2 _ py)),a.mul (fix _ pz)]

/-! ## A.4 kills the remaining outer action on each earlier projection -/

theorem Node.eventually_inner [DecidablePred H] (a : Node G H A ψ P θ)
    (sch : Projective.Schreier) (h : FiniteSubgroup G K) (fix : ∀ x, K x → θ x = P.one) :
    ∃ k, ∀ x, series G K k x → ∃ y, H y ∧ ψ x = ψ y := by
  obtain ⟨k,inside⟩ := sch a.T a.coord.simple
  refine ⟨k,?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := CosetWords.finite_selection (fun i z => ∀ t, a.σ x i t = conjugate a.T z t)
    (fun i => inside _ (a.derived h fix k i x hx))
  obtain ⟨y,hy,eq⟩ := a.coord.joint u
  exact ⟨y,hy,a.identify (fix x (series_sub h k x hx)) hy
    (fun i t => by rw [eq]; exact hu i t)⟩

/-- A nonabelian simple image is unchanged by every derived step.
If it kills the whole inner product, it must already kill the part
of the domain fixing all points. -/
theorem Node.kill [DecidablePred H] [DecidablePred K] (a : Node G H A ψ P θ)
    (sch : Projective.Schreier) (hk : FiniteSubgroup G K) (hs : NonabelianSimple D)
    (ep : Onto G K D p)
    (vanish : ∀ x, K x → ∀ y, H y → ψ x = ψ y → p x = D.one) :
    ∀ x, K x → θ x = P.one → p x = D.one := by
  have hom : Hom G K P θ := fun x y _ _ => a.point.map_mul x y
  have norm := hom.normal hk
  obtain ⟨k,e⟩ := a.eventually_inner sch norm.group (fun _ hy => hy.2)
  intro x hx ex
  by_cases eq : p x = D.one
  · exact eq
  have onto := norm.full hk ep hs ⟨x,⟨hx,ex⟩,eq⟩
  obtain ⟨u,hu,v⟩ := (onto_series norm.group hs onto k).surj (p x)
  obtain ⟨y,hy,w⟩ := e u hu
  exact v.symm.trans (vanish _ (series_sub norm.group k u hu).1 y hy w)

theorem Node.ends (a : Node G (term G steps i) A ψ P θ) :
    ∀ z, term P steps i z → z = P.one := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (Schedule.quotient a.point _ _ _).mpr hz
  exact (a.fixed _).mpr (a.inside hx)

theorem maps (ep : Epi G D p) (steps : List Step) (j) :
    Maps G (term G steps j) D (term D steps j) p :=
  (Schedule.whole ep).along _

theorem kills_next (e : entry steps j = some (.simple l))
    {M : Model} (mem : M ∈ l) {q : Fin m → Fin M.size} (ep : Onto A (term A steps j) M.group q)
    (lt : j < i) {z} (hz : term A steps i z) : q z = M.group.one := by
  have sub := earlier steps (s:=j+1) lt hz
  rw [OrbitTests.step_eq A e] at sub
  exact sub.2 _ mem q ep

/-! ## Equality of the direct pullback lists -/

def Lifted (G : FinGroup n) (steps : List Step) (j : Nat)
    (A : FinGroup m) (ψ : Fin n → Fin m) (D : FinGroup d) (p : Fin n → Fin d) :=
  ∃ q, Onto A (term A steps j) D q ∧ ∀ x, term G steps j x → q (ψ x) = p x

theorem Lifted.onto (a : Lifted G steps j A ψ D p) (ep : Epi G A ψ) :
    Onto G (term G steps j) D p := by
  obtain ⟨q,h,e⟩ := a
  have u := (maps ep steps j).pull h
  constructor
  · intro x y hx hy
    rw [← e _ ((Schedule.term_normal G steps j).group.2.1 _ _ hx hy),← e _ hx,← e _ hy]
    exact u.mul _ _ hx hy
  intro z
  obtain ⟨x,hx,rfl⟩ := u.surj z
  exact ⟨x,hx,(e x hx).symm⟩

theorem Lifted.kill (a : Lifted G steps j A ψ D p) (hx : term G steps j x)
    (eq : ψ x = A.one) : p x = D.one := by
  obtain ⟨q,h,e⟩ := a
  have hom : Hom A (term A steps j) D q := h.mul
  rw [← e _ hx,eq,hom.one (Schedule.term_normal _ _ _).group]

theorem lift (ep : Epi G A ψ) (h : Onto G (term G steps j) D p)
    (ker : ∀ x, term G steps j x → ψ x = A.one → p x = D.one) :
    Lifted G steps j A ψ D p :=
  (maps ep steps j).descend h ker

theorem direct (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier)
    (lt : j < i) (e : entry steps j = some (.simple l)) {M : Model} (mem : M ∈ l)
    {q : Fin n → Fin M.size} :
    Lifted G steps j A ψ M.group q ↔ Lifted G steps j P θ M.group q := by
  constructor
  · intro h
    have ep := h.onto a.action
    apply lift a.point ep
    apply a.kill sch (Schedule.term_normal _ _ _).group M.simple ep
    obtain ⟨p,hp,w⟩ := h
    intro x hx y hy eq
    rw [← w _ hx,eq]
    exact kills_next e mem hp lt ((maps a.action steps i).into _ hy)
  intro h
  exact lift a.action (h.onto a.point) (fun _ hx eq => h.kill hx (a.point_kernel eq))

/-! ## Earlier orbit actions factor through the point image -/

/-- The test on the whole orbit of the coordinate p. Representatives
at a coordinate need only agree on their kernel inside the term. -/
def Attached (G : FinGroup n) (H : Fin n → Prop) (D : FinGroup d) (p : Fin n → Fin d)
    (A : FinGroup m) (ψ : Fin n → Fin m) :=
  Epi G A ψ ∧ ∃ b, ∃ π : Fin b → Fin n → Fin d, Coordinates G H D π ∧
    (∃ i, ∀ x, H x → (π i x = D.one ↔ p x = D.one)) ∧
    ∀ x, ψ x = A.one ↔ ∀ i y, H y → π i (conjugate G x y) = π i y

theorem Node.attached (a : Node G H A ψ P θ) (i) : Attached G H a.T (a.π i) A ψ :=
  ⟨a.action,a.b,a.π,a.coord,⟨i,fun _ _ => Iff.rfl⟩,a.kernel⟩

theorem Attached.kill (a : Attached G (term G steps j) D p A ψ) (ep : Epi G P θ)
    (h : Lifted G steps j P θ D p) (hx : θ x = P.one) : ψ x = A.one := by
  obtain ⟨_,b,π,c,⟨i,e⟩,ker⟩ := a
  have kill : OrbitAction.Kills (term G steps j) P θ D (π i) :=
    fun y hy eq => (e y hy).mpr (h.kill hy eq)
  apply (ker x).mpr
  intro u y hy
  have cy := (c.conj x).into _ hy
  have inv := c.normal.group.2.2 y hy
  have bracket := c.normal.group.2.1 _ _ cy inv
  have eq : θ (comm G x y) = P.one := by
    rw [ep.comm,hx,SimpleQuotients.comm,conjugate_one,P.mul_inv]
  have v := OrbitAction.transport c ep kill u _ bracket eq
  have hom : Hom G (term G steps j) D (π u) := (c.onto u).mul
  rw [hom _ _ cy inv,hom.inv c.normal.group hy] at v
  exact (SimpleQuotients.ratio_one _ _ _).mp v

theorem Attached.factors (a : Attached G (term G steps j) D p A ψ) (ep : Epi G P θ)
    (h : Lifted G steps j P θ D p) :
    ∃ q, Epi P A q ∧ ∀ x, q (θ x) = ψ x := by
  have onto : Onto G Whole A ψ :=
    ⟨fun x y _ _ => a.1.map_mul x y,fun z => (Schedule.whole a.1).onto z trivial⟩
  obtain ⟨q,e,law⟩ := (Schedule.whole ep).descend onto (fun _ _ hx => a.kill ep h hx)
  refine ⟨q,⟨fun _ _ => e.mul _ _ trivial trivial,?_⟩,fun _ => law _ trivial⟩
  intro z
  obtain ⟨x,_,eq⟩ := e.surj z
  exact ⟨x,eq⟩

section

/-! ## Closure of the strict simple prerequisites -/

def Eligible (steps : List Step) (j : Nat) (M : Model) :=
  ∃ l, entry steps j = some (.simple l) ∧ M ∈ l

/-- The direct prerequisites include every earlier simple level.
An auxiliary test allows only a shorter prefix of this same list.
The second constructor allows all earlier levels on a pulled-back
orbit action, including their auxiliary prefixes. -/
inductive Strict (G : FinGroup n) (steps : List Step) (i : Nat)
    (A : FinGroup m) (ψ : Fin n → Fin m) :
    Nat → (M : Model) → (Fin n → Fin M.size) → Prop
  | first {j : Nat} {M : Model} {p : Fin n → Fin M.size} (lt : j < i)
      (member : Eligible steps j M) (pulled : Lifted G steps j A ψ M.group p) :
      Strict G steps i A ψ j M p
  | prior {j u v : Nat} {M N : Model} {p : Fin n → Fin M.size}
      {q : Fin n → Fin N.size} {B : FinGroup v} {f : Fin n → Fin v}
      (parent : Strict G steps i A ψ j M p)
      (orbit : Attached G (term G steps j) M.group p B f)
      (lt : u < j) (member : Eligible steps u N) (pulled : Lifted G steps u B f N.group q) :
      Strict G steps i A ψ u N q

variable {M : Model} {q : Fin n → Fin M.size}

theorem strict_iff (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier) :
    Strict G steps i A ψ j M q ↔
      j < i ∧ Eligible steps j M ∧ Lifted G steps j P θ M.group q := by
  constructor
  · intro e
    induction e with
    | first lt member pulled =>
      obtain ⟨l,h,mem⟩ := member
      exact ⟨lt,⟨l,h,mem⟩,(direct a sch lt h mem).mp pulled⟩
    | prior _ orbit lt member pulled ih =>
      exact ⟨Nat.lt_trans lt ih.1,member,lift a.point (pulled.onto orbit.1)
        (fun _ hx eq => pulled.kill hx (orbit.kill a.point ih.2.2 eq))⟩
  rintro ⟨lt,⟨l,e,mem⟩,h⟩
  exact .first lt ⟨l,e,mem⟩ ((direct a sch lt e mem).mpr h)

theorem factors (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier)
    (prior : Strict G steps i A ψ j M q) {B : FinGroup v} {f : Fin n → Fin v}
    (orbit : Attached G (term G steps j) M.group q B f) :
    ∃ w, Epi P B w ∧ (∀ x, w (θ x) = f x) ∧
      ∀ k, Maps P (term P steps k) B (term B steps k) w := by
  obtain ⟨w,e,eq⟩ := orbit.factors a.point ((strict_iff a sch).mp prior).2.2
  exact ⟨w,e,eq,maps e steps⟩

end

/-! ## Numbering the conjugacy orbit of a single projection -/

theorem represent [DecidablePred H] (norm : NormalIn G Whole H) (hs : NonabelianSimple D)
    (ep : Onto G H D p) :
    ∃ b, ∃ π : Fin b → Fin n → Fin d, Coordinates G H D π ∧
      ∃ i, ∀ x, H x → (π i x = D.one ↔ p x = D.one) := by
  let R := fun g h => ∀ x, H x →
    (p (conjugate G g x) = D.one ↔ p (conjugate G h x) = D.one)
  let _ : DecidableRel R := fun g h => inferInstanceAs (Decidable (∀ x, H x →
    (p (conjugate G g x) = D.one ↔ p (conjugate G h x) = D.one)))
  have rel : Split.Relation R :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ e x hx => (e x hx).symm,
      fun _ _ _ a b x hx => (a x hx).trans (b x hx)⟩
  obtain ⟨b,c,v,e⟩ := Split.classes rel (Series.pos G)
  let π := fun i x => p (conjugate G (v i) x)
  have same (g) : R (v (c g)) g := (e.same _ _).mp (e.hit _)
  refine ⟨b,π,⟨norm,hs,fun i =>
    (Schedule.conjugation (whole_subgroup G) norm (x:=v i) trivial).pull ep,?_,?_,?_⟩,
    c G.one,?_⟩
  · intro i j a
    exact (e.hit i).symm.trans (((e.same _ _).mpr a).trans (e.hit j))
  · intro g i
    let h := G.mul (v i) (G.inv g)
    refine ⟨c h,?_⟩
    intro x hx
    apply Iff.trans (same h _ (norm.stable g trivial _ hx))
    unfold h π
    rw [← conjugate_mul,G.mul_assoc,G.inv_mul,G.mul_one]
  · intro i j
    refine ⟨G.mul (G.inv (v j)) (v i),?_⟩
    intro x _
    unfold π
    rw [← conjugate_mul,← G.mul_assoc,G.mul_inv,G.one_mul]
  intro x hx
  apply Iff.trans (same G.one x hx)
  rw [conjugate_one]

theorem attached [DecidablePred H] (norm : NormalIn G Whole H) (hs : NonabelianSimple D)
    (ep : Onto G H D p) :
    ∃ m, ∃ A : FinGroup m, ∃ ψ, Attached G H D p A ψ := by
  obtain ⟨b,π,c,s⟩ := represent norm hs ep
  obtain ⟨m,A,ψ,a,ker⟩ := Subnormal.quotient (kernel_normal c)
  exact ⟨m,A,ψ,a,b,π,c,s,ker⟩

/-! ## From coordinate pullbacks to whole-orbit tests -/

def Passed (G : FinGroup n) (steps : List Step) (i : Nat) (A : FinGroup m)
    (ψ : Fin n → Fin m) (x) :=
  ∀ {j} {M : Model} {p : Fin n → Fin M.size}, Strict G steps i A ψ j M p →
    ∀ {v} {B : FinGroup v} {f}, Attached G (term G steps j) M.group p B f → f x = B.one

theorem Attached.fixed (a : Attached G H D p A ψ) (hx : ψ x = A.one)
    (h : Onto G H D p) (y) (hy : H y) : p (conjugate G x y) = p y := by
  obtain ⟨_,b,π,c,⟨i,e⟩,ker⟩ := a
  have cy := (c.conj x).into _ hy
  have inv := c.normal.group.2.2 y hy
  have br := c.normal.group.2.1 _ _ cy inv
  have hom : Hom G H D p := h.mul
  have hi : Hom G H D (π i) := (c.onto i).mul
  have eq : π i (comm G x y) = D.one := by
    rw [SimpleQuotients.comm,hi _ _ cy inv,hi.inv c.normal.group hy,(ker x).mp hx i y hy,D.mul_inv]
  have kill := (e _ br).mp eq
  rw [hom _ _ cy inv,hom.inv c.normal.group hy] at kill
  exact (SimpleQuotients.ratio_one _ _ _).mp kill

theorem coordinates (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier)
    (hx : Passed G steps i A ψ x) : OrbitTests.Pullbacks G P θ steps i x := by
  intro j lt l e M mem q ep y hy
  have on := (maps a.point steps j).pull ep
  have h : Strict G steps i A ψ j M (fun x => q (θ x)) :=
    (strict_iff a sch).mpr ⟨lt,⟨l,e,mem⟩,q,ep,fun _ _ => rfl⟩
  obtain ⟨v,B,f,b⟩ := attached (Schedule.term_normal _ _ _) M.simple on
  exact b.fixed (hx h b) on y hy

theorem passed (a : Node G (term G steps i) A ψ P θ) (sch : Projective.Schreier)
    (hx : OrbitTests.Pullbacks G P θ steps i x) : Passed G steps i A ψ x := by
  intro j M p prior v B f orbit
  obtain ⟨lt,⟨l,e,mem⟩,pulled⟩ := (strict_iff a sch).mp prior
  obtain ⟨_,b,π,c,⟨u,h⟩,ker⟩ := orbit
  have kill : OrbitAction.Kills (term G steps j) P θ M.group (π u) :=
    fun y hy eq => (h y hy).mpr (pulled.kill hy eq)
  apply (ker x).mpr
  intro w y hy
  have z := OrbitAction.transport c a.point kill w
  obtain ⟨q,ep,law⟩ := lift a.point (c.onto w) z
  rw [← law _ ((c.conj _).into _ hy),← law _ hy]
  exact hx j lt l e M mem q ep y hy

end SWP.OrbitPull
