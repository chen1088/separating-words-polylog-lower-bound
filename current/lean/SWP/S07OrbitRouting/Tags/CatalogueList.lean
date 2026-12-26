import SWP.S06FactorActions.Reduction.ReducePrice

/-! # A finite test for the strict dependencies of a labelled orbit -/

namespace SWP.Catalogue
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model Candidate term)
open SWP.OrbitPull (Node Eligible Attached)
open SWP.OrbitBudget (entry)
open SWP.Earlier (Orbit Prior)
open SWP.SimpleQuotients (Epi NonabelianSimple)
variable {a b c d e f i j k m n q r s u v B L : Nat} {G : FinGroup n} {T : FinGroup m}
  {H : Fin n → Prop} {g : Fin n} {steps : List Step} {O : Fin b → Orbit G steps} {x y : Fin b}
  {o : Orbit G steps} {D : Model} {p : Fin n → Fin D.size} {lab : Nat → Model → Nat}

def AttachedAt (G : FinGroup n) (steps : List Step) (i : Nat) (D : Model)
    (p : Fin n → Fin D.size) (o : Orbit G steps) :=
  o.level = i ∧ Attached G (term G steps i) D.group p o.A o.ψ

def Valid (lab : Nat → Model → Nat) (o : Orbit G steps) :=
  Series.Minimum o.node.T o.degree ∧
    ∃ D : Model, ∃ p, Eligible steps o.level D ∧
      Onto G (term G steps o.level) D.group p ∧
      Attached G (term G steps o.level) D.group p o.A o.ψ ∧
      o.ell = lab o.level D ∧ o.node.d = D.size ∧ Series.Minimum D.group o.degree ∧
      ∃ f : Fin o.node.d → Fin D.size, Epi o.node.T D.group f

theorem kills {A : FinGroup m} {ψ : Fin n → Fin m}
    (h : Attached G H D.group p A ψ) (hg : H g) (e : ψ g = A.one) :
    p g = D.group.one := by
  obtain ⟨_,b,π,c,⟨i,eq⟩,ker⟩ := h
  apply (eq g hg).mp
  apply Mixed.center D.simple
  intro z
  obtain ⟨y,hy,rfl⟩ := (c.onto i).surj z
  have hom : Hom G H D.group (π i) := (c.onto i).mul
  rw [← hom.conj c.normal.group hg hy]
  exact (ker _).mp e i _ hy

def EarlierTest (o a : Orbit G steps) :=
  o.level < a.level ∧ ∀ g, a.θ g = a.P.one → o.ψ g = o.A.one

theorem prior_iff (sch : Projective.Schreier) (v : Valid lab (O x)) :
    Prior O x y ↔ EarlierTest (O x) (O y) := by
  constructor
  · rintro ⟨D,p,h,a⟩
    obtain ⟨lt,_,lift⟩ := (OrbitPull.strict_iff (O y).node sch).mp h
    exact ⟨lt,fun _ e => a.kill (O y).node.point lift e⟩
  rintro ⟨lt,test⟩
  obtain ⟨_,D,p,eligible,ep,a,_⟩ := v
  refine ⟨D,p,(OrbitPull.strict_iff (O y).node sch).mpr ⟨lt,eligible,?_⟩,a⟩
  exact OrbitPull.lift (O y).node.point ep (fun g hg e => kills a hg (test _ e))

theorem prior_cases (sch : Projective.Schreier) (v : ∀ i, Valid lab (O i)) (x y) :
    Prior O x y ∨ ¬ Prior O x y := by
  have h := prior_iff (y:=y) sch (v x)
  let _ : Decidable (EarlierTest (O x) (O y)) := by unfold EarlierTest; infer_instance
  by_cases p : EarlierTest (O x) (O y)
  · exact .inl (h.mpr p)
  exact .inr (fun a => p (h.mp a))

/-! ## Construct an orbit with the requested projection and least action degree -/

theorem live (simple : NonabelianSimple T) : ∃ z, z ≠ T.one := by
  obtain ⟨a,b,ne⟩ := simple.1
  refine ⟨a,fun h => ne ?_⟩
  rw [h,T.one_mul,T.mul_one]

theorem before {x : Step} (h : entry steps i = some x) : i < steps.length := by
  induction steps generalizing i with
  | nil => cases h
  | cons u l ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih h)

theorem eligible_lt (h : Eligible steps i D) : i < steps.length := by
  obtain ⟨_,e,_⟩ := h
  exact before e

theorem make (lab : Nat → Model → Nat) (h : Eligible steps i D)
    (ep : Onto G (term G steps i) D.group p) :
    ∃ o : Orbit G steps, Valid lab o ∧ AttachedAt G steps i D p o := by
  obtain ⟨d,least⟩ := Degree.least (live D.simple)
  obtain ⟨b,π,a,j,same⟩ := OrbitPull.represent (Schedule.term_normal G steps i) D.simple ep
  obtain ⟨m,A,ψ,act,ker⟩ := Subnormal.quotient (OrbitPull.kernel_normal a)
  obtain ⟨F,σ,w,law,_⟩ := OrbitAction.action a
  obtain ⟨r,θ,_,e⟩ := Split.classes (Split.agreement F) (Series.pos G)
  have fixed : ∀ x, θ x = (Split.table e).one ↔ ∀ j, F.act x j = j := by
    intro x
    refine (e.same x G.one).trans ?_
    exact ⟨fun p i => (p i).trans (F.one _),fun p i => (p i).trans (F.one _).symm⟩
  let node : Node G (term G steps i) A ψ (Split.table e) θ :=
    ⟨b,D.size,D.group,π,F,σ,a,w,law,act,Split.induced_onto e,ker,fixed⟩
  let o : Orbit G steps :=
    ⟨i,Nat.le_of_lt (eligible_lt h),m,r,A,ψ,Split.table e,θ,node,d,lab i D⟩
  have att : Attached G (term G steps i) D.group p A ψ := ⟨act,b,π,a,⟨j,same⟩,ker⟩
  have iso : ∃ f : Fin o.node.d → Fin D.size, Epi o.node.T D.group f :=
    ⟨id,fun _ _ => rfl,fun x => ⟨x,rfl⟩⟩
  have valid : Valid lab o := by
    refine ⟨least.minimum,D,p,h,ep,att,rfl,rfl,?_⟩
    exact ⟨least.minimum,iso⟩
  exact ⟨o,valid,rfl,att⟩

theorem Valid.positive (a : Valid lab o) (pos : ∀ i D, 0 < lab i D) : 0 < o.ell := by
  obtain ⟨_,D,_,_,_,_,e,_⟩ := a
  rw [e]
  exact pos _ _

/-! ## Enumerate only valid projections without choice on function spaces -/

theorem select {X Y : Type} (xs : List X) (P : X → Prop) [DecidablePred P]
    (Q : Y → Prop) (R : X → Y → Prop)
    (each : ∀ x ∈ xs, P x → ∃ y, Q y ∧ R x y) :
    ∃ ys : List Y, ys.length ≤ xs.length ∧ (∀ y ∈ ys, Q y) ∧
      ∀ x ∈ xs, P x → ∃ y ∈ ys, R x y := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨ys,le,good,cov⟩ := ih (fun z hz => each _ (.tail x hz))
    by_cases h : P x
    · obtain ⟨y,q,r⟩ := each x (.head _) h
      refine ⟨y::ys,Nat.succ_le_succ le,?_,?_⟩
      · intro z hz
        cases hz with
        | head => exact q
        | tail _ p => exact good z p
      intro z hz e
      cases hz with
      | head => exact ⟨y,.head _,r⟩
      | tail _ p =>
        obtain ⟨a,mem,w⟩ := cov z p e
        exact ⟨a,.tail _ mem,w⟩
    refine ⟨ys,Nat.le.step le,good,?_⟩
    intro z hz e
    cases hz with
    | head => exact (h e).elim
    | tail _ mem => exact cov z mem e

theorem transport {q : Fin n → Fin D.size} (ep : Onto G H D.group p)
    (eq : ∀ x, q x = p x) : Onto G H D.group q := by
  constructor
  · intro a b ha hb
    rw [eq,eq,eq,ep.mul _ _ ha hb]
  intro z
  obtain ⟨x,h,rfl⟩ := ep.surj z
  exact ⟨x,h,eq x⟩

theorem replace {q : Fin n → Fin D.size} (a : AttachedAt G steps i D q o)
    (eq : ∀ x, q x = p x) : AttachedAt G steps i D p o := by
  obtain ⟨e,epi,b,π,c,⟨j,h⟩,ker⟩ := a
  refine ⟨e,epi,b,π,c,⟨j,?_⟩,ker⟩
  intro x hx
  rw [← eq]
  exact h _ hx

section
open SWP.ExtraCalls (Keys AuxAt Parent Path)
variable {Z : Keys O q} {z w : Fin q} {F : Fin b → Nat}
open SWP.Schedule (rounds)
variable {S : Fin 2 → Fin n} {cases₀ : ∀ d, Table (Fin d) → Prop} {A : Nat → List Model}
  {V : PositiveWord a}

/-! ## One level contains a finite list of attached actions -/

def models (steps : List Step) (i : Nat) :=
  match entry steps i with
  | none => []
  | some .derived => []
  | some (.simple l) => l

theorem member : D ∈ models steps i ↔ Eligible steps i D := by
  constructor
  · unfold models
    cases h : entry steps i with
    | none => intro m; cases m
    | some s =>
      cases s with
      | derived => intro m; cases m
      | simple l => exact fun m => ⟨l,h,m⟩
  rintro ⟨l,h,m⟩
  rw [models,h]
  exact m

def width (n : Nat) (steps : List Step) (i : Nat) :=
  (Schedule.candidates n (models steps i)).length

def CompleteAt (G : FinGroup n) (steps : List Step) (i : Nat) (xs : List (Orbit G steps)) :=
  ∀ (D : Model) (p : Fin n → Fin D.size), Eligible steps i D →
    Onto G (term G steps i) D.group p → ∃ o ∈ xs, AttachedAt G steps i D p o

theorem level (G : FinGroup n) (steps : List Step) (lab : Nat → Model → Nat) (i) :
    ∃ xs : List (Orbit G steps), xs.length ≤ width n steps i ∧
      (∀ o ∈ xs, Valid lab o) ∧ CompleteAt G steps i xs := by
  let P := fun c : Candidate n => Onto G (term G steps i) c.model.group c.proj
  let R := fun (c : Candidate n) o => AttachedAt G steps i c.model c.proj o
  let _ : DecidablePred P := fun c => Schedule.ontoDec _ _ _ _
  obtain ⟨xs,a,b,c⟩ := select (Schedule.candidates n (models steps i)) P
    (Valid lab) R (fun _ mem ep => make lab (member.mp (Schedule.valid mem)) ep)
  refine ⟨xs,a,b,?_⟩
  intro D p h ep
  obtain ⟨q,hq,e⟩ := Schedule.occur (member.mpr h) p
  obtain ⟨o,mem,att⟩ := c _ hq (transport ep e)
  exact ⟨o,mem,replace att e⟩

end

/-! ## Join all simple levels and number the chosen actions -/

def slots (n : Nat) (steps : List Step) : Nat → Nat
  | 0 => 0
  | k+1 => slots n steps k + width n steps k

theorem prefix_list (G : FinGroup n) (steps : List Step) (lab : Nat → Model → Nat) (k : Nat) :
    ∃ xs : List (Orbit G steps), xs.length ≤ slots n steps k ∧
      (∀ o ∈ xs, Valid lab o) ∧ ∀ i, i < k → CompleteAt G steps i xs := by
  induction k with
  | zero =>
    exact ⟨[],Nat.le_refl _,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨xs,a,b,c⟩ := ih
    obtain ⟨ys,e,f,g⟩ := level G steps lab k
    refine ⟨xs ++ ys,?_,?_,?_⟩
    · rw [List.length_append,slots]
      exact Nat.add_le_add a e
    · intro o h
      rcases List.mem_append.mp h with h|h
      · exact b _ h
      exact f _ h
    intro i lt D p h ep
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|u
    · obtain ⟨o,l,w⟩ := g D p h ep
      exact ⟨o,Sampling.mem_append_right _ l,w⟩
    obtain ⟨o,l,w⟩ := c i u D p h ep
    exact ⟨o,Sampling.mem_append_left l _,w⟩

theorem number {X : Type} (xs : List X) :
    ∃ f : Fin xs.length → X, (∀ i, f i ∈ xs) ∧ ∀ x ∈ xs, ∃ i, f i = x := by
  induction xs with
  | nil =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨f,a,b⟩ := ih
    let g : Fin (xs.length+1) → X := fun i => if h : i.val < xs.length then f ⟨i.val,h⟩ else x
    refine ⟨g,?_,?_⟩
    · intro i
      unfold g
      by_cases h : i.val < xs.length
      · rw [dite_eq_left h]
        exact .tail _ (a _)
      rw [dite_eq_right h]
      exact .head _
    intro y m
    cases m with
    | head => exact ⟨⟨_,Nat.lt_succ_self xs.length⟩,dite_eq_right (Nat.lt_irrefl _)⟩
    | tail _ m =>
      obtain ⟨i,rfl⟩ := b _ m
      exact ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,dite_eq_left i.isLt⟩

/-! ## A numbered catalogue covers every eligible test of the schedule -/

structure Ready (lab : Nat → Model → Nat) (O : Fin b → Orbit G steps) : Prop where
  size : b ≤ slots n steps steps.length
  valid : ∀ x, Valid lab (O x)
  covers : Earlier.Catalogue O

theorem enumerate (G : FinGroup n) (steps : List Step) (lab : Nat → Model → Nat) :
    ∃ b, ∃ O : Fin b → Orbit G steps, Ready lab O := by
  obtain ⟨xs,le,good,cov⟩ := prefix_list G steps lab steps.length
  obtain ⟨O,h,all⟩ := number xs
  refine ⟨_,O,le,fun i => good _ (h i),?_⟩
  intro i D p e ep
  obtain ⟨o,m,a⟩ := cov i (eligible_lt e) D p e ep
  obtain ⟨x,rfl⟩ := all o m
  exact ⟨x,a⟩

theorem Ready.cases (c : Ready lab O) (sch : Projective.Schreier) (x y) :
    Prior O x y ∨ ¬Prior O x y := prior_cases sch c.valid x y

theorem Ready.positive (c : Ready lab O) (pos : ∀ i D, 0 < lab i D) (x) :
    0 < (O x).ell := (c.valid x).positive pos

theorem Ready.level (c : Ready lab O) (x) : (O x).level < steps.length := by
  obtain ⟨_,D,_,h,_⟩ := c.valid x
  exact eligible_lt h

theorem Ready.odd (c : Ready lab O) (odd : ∀ i D, ¬2 ∣ lab i D) (x) : ¬2 ∣ (O x).ell := by
  obtain ⟨_,D,_,_,_,_,e,_⟩ := c.valid x
  rw [e]
  exact odd _ _

section
open SWP.ExtraCalls (Keys AuxAt Parent Path)
variable {Z : Keys O q} {z w : Fin q} {F : Fin b → Nat}

/-! ## Separate slots for each simple test and its earlier auxiliary levels -/

def root (Z : Keys O q) (z : Fin q) := ∃ x, Parent Z z x

theorem at_key (Z : Keys O q) (x) : root Z (Z.key x) := ⟨x,.inl rfl⟩

theorem at_aux (Z : Keys O q) (h : AuxAt O x i) : root Z (Z.aux x i) :=
  ⟨x,.inr ⟨i,h,rfl⟩⟩

theorem from_path (p : Path Z z w) : root Z z := by
  induction p with
  | one e =>
    obtain ⟨_,x,_,⟨y,_,rfl⟩|⟨j,m,rfl⟩⟩ := e
    · exact at_key _ _
    exact at_aux _ m
  | step _ _ ih => exact ih

theorem family (Z : Keys O q) : LastTree.Family Z (root Z) := by
  refine ⟨fun _ p => from_path p,fun _ p => p,?_⟩
  intro z
  exact ExtraCalls.either (fun x =>
    TwoLeaves.either_of (Decidable.em _) (TwoLeaves.aux Z z x))

def rank (O : Fin b → Orbit G steps) (x : Fin b) : Fin (steps.length+1) :=
  ⟨(O x).level,Nat.lt_succ_of_le (O x).upto⟩

def lower (O : Fin b → Orbit G steps) (x : Fin b) (i : Nat) : Fin (steps.length+1) :=
  if h : i < (O x).level then
    ⟨i,Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h (O x).upto)⟩
  else rank O x

theorem lower_val (h : AuxAt O x i) : (lower O x i).val = i := by
  rw [lower,dite_eq_left h.1]

end

section
open SWP.ExtraCalls (Keys AuxAt Parent Path)
variable {Z : Keys O q} {z w : Fin q} {F : Fin b → Nat}

/-! ## Choose both sets of weights on the actual keys -/

theorem radical_test (G : FinGroup n) (g : Fin n) :
    OrbitTests.Radical G g ↔ ∀ u, ThirdBound.Kernel G g u → u = G.one := by
  constructor
  · rintro ⟨D,h,s,m⟩
    obtain ⟨i,a⟩ := ThirdBound.reach s
    exact fun u p => a u (ThirdBound.kernel_le h m i u p)
  intro h
  exact ⟨_,OrderAttr.hull_normal G g,
    OrderAttr.trivial_soluble (k:=n) (OrderAttr.hull_normal G g).group h,
    OrderAttr.in_hull G g⟩

theorem radical_cases (G : FinGroup n) (g : Fin n) :
    OrbitTests.Radical G g ∨ ¬OrbitTests.Radical G g := by
  by_cases e : ∀ u, ThirdBound.Kernel G g u → u = G.one
  · exact .inl ((radical_test G g).mpr e)
  exact .inr (fun h => e ((radical_test G g).mp h))

end

section
open SWP.ExtraCalls (Keys AuxAt Parent Path)
variable {Z : Keys O q} {z w : Fin q} {F : Fin b → Nat}
open SWP.Schedule (rounds)
variable {S : Fin 2 → Fin n} {cases₀ : ∀ d, Table (Fin d) → Prop} {A : Nat → List Model}
  {V : PositiveWord a}

/-! ## The kernel is exactly the simultaneous simple test, independently of numbering -/

theorem strict (cat : Earlier.Catalogue O) (h : Reduce.kernel O g) :
    OrbitTests.Strict G steps steps.length g := by
  intro i _ l e D mem p ep
  obtain ⟨x,_,a⟩ := cat i D p ⟨l,e,mem⟩ ep
  exact a.fixed (h x) ep

theorem Valid.pass (v : Valid lab o) (h : OrbitTests.Strict G steps steps.length g) :
    o.ψ g = o.A.one := by
  obtain ⟨_,D,p,eligible,_,a,_⟩ := v
  have lt := eligible_lt eligible
  obtain ⟨l,e,m⟩ := eligible
  obtain ⟨_,b,π,c,_,ker⟩ := a
  exact (ker g).mpr (fun i => h _ lt l e D m _ (c.onto i))

theorem Ready.kernel (a : Ready lab O) (g) :
    Reduce.kernel O g ↔ OrbitTests.Strict G steps steps.length g :=
  ⟨strict a.covers,fun h x => (a.valid x).pass h⟩

def Passes (G : FinGroup n) (steps : List Step) (S : Fin 2 → Fin n) (L : Nat) :=
  ∃ P V : PositiveWord 2, P ≠ V ∧ ExtraCalls.Balanced P V ∧ P.length ≤ L ∧
    OrbitTests.Strict G steps steps.length (ExtraCalls.diff G S P V)

theorem passes (cat : Earlier.Catalogue O) (seed : Reduce.Seed O S L) : Passes G steps S L := by
  obtain ⟨P,V,ne,b,le,h⟩ := seed
  exact ⟨P,V,ne,b,le,strict cat h⟩

theorem Ready.seed (a : Ready lab O) : Reduce.Seed O S L ↔ Passes G steps S L := by
  refine ⟨passes a.covers,?_⟩
  rintro ⟨P,V,ne,b,le,h⟩
  exact ⟨P,V,ne,b,le,(a.kernel _).mpr h⟩

theorem supply_iff :
    Reduce.Supply G S cases₀ k L ↔ ∃ A B, Reduce.Covered G S cases₀ k A B ∧
      Passes G (rounds A B (DyadicCalendar.rounds k)) S L := by
  constructor
  · rintro ⟨A,B,_,O,cover,cat,seed⟩
    exact ⟨A,B,cover,passes cat seed⟩
  rintro ⟨A,B,cover,h⟩
  obtain ⟨b,O,a⟩ := enumerate G (rounds A B (DyadicCalendar.rounds k)) (fun _ _ => 1)
  exact ⟨_,_,_,_,cover,a.covers,a.seed.mpr h⟩

end

end SWP.Catalogue
