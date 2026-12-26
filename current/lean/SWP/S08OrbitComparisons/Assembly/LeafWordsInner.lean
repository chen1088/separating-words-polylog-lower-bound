import SWP.S08OrbitComparisons.Assembly.LeafWordsPack

/-! # Derived levels restore every new auxiliary test by a commutator -/

namespace SWP.LeafWords
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model term term_normal)
open SWP.Earlier (Orbit)
open SWP.OrbitTests (Domain Auxiliary)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (NonabelianSimple comm)
open SWP.ExtraCalls (Keys AuxAt)
open SWP.LastTree (Family Top)
open SWP.ControlGate (Values)
open SWP.Prepare (blank)
variable {a b c d e f h i j k l m n p q r s t u v w B H L M Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {o : Orbit G steps} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {P W : PositiveWord b} {F F₁ F₂ : Values O} {U Z : SignedWord b} {u₀ : Fin r}
open SWP.OrbitBudget (entry earlier)
open SWP.LevelNames (Clean Inside)
variable {ls : List Model}
open SWP.ControlGate (Place)
open SWP.Restore (letter)
open SWP.LevelNames (bracket bracket_short bracket_eval bracket_zero)

section

theorem aux_comm (p : Domain o.A o.ψ steps i x) (q : Domain o.A o.ψ steps i y) :
    Auxiliary o.A o.ψ steps i (comm G x y) := by
  have a : Schedule.Derived o.A (term o.A steps i) (o.ψ (comm G x y)) := by
    rw [o.node.action.comm]
    exact Schedule.derived_mem p q
  exact ⟨Schedule.derived_sub (Schedule.term_normal _ _ _).group _ a,a⟩

theorem shorter (v : Catalogue.Valid lab o) (e : entry steps i = some .derived)
    (h : o.level < i+1) : o.level < i := by
  obtain ⟨_,_,_,⟨_,k,_⟩,_⟩ := v
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with b|b
  · rw [b,e] at k
    cases k
  exact b

theorem Through.current (p : Through J A i F g) (cat : Earlier.Catalogue O)
    (fam : Family J A) (le : j < i+1) (ok : AuxAt O u₀ j) (a : A (J.aux u₀ j)) :
    Domain (O u₀).A (O u₀).ψ steps j g := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with e|l
  · subst j; exact p.domain cat fam ok a
  exact (p.aux _ _ l ok a).1

theorem Through.derived (p : Through J A i F₁ x) (q : Through J A i F₂ y)
    (cat : Catalogue.Ready lab O) (fam : Family J A) (e : entry steps i = some .derived)
    (h : ∀ u, comm (O u).A (F₁ u) (F₂ u) = F u) :
    Through J A (i+1) F (comm G x y) := by
  constructor
  · intro u l a
    have d := shorter (cat.valid u) e l
    rw [(O u).node.action.comm,p.selected _ d a,q.selected _ d a,h]
  · intro u l a no
    have d := shorter (cat.valid u) e l
    rw [(O u).node.action.comm,p.rest _ d a no,q.rest _ d a no,Restore.comm_unit]
  exact fun _ _ l ok a => aux_comm (p.current cat.covers fam l ok a) (q.current cat.covers fam l ok a)

/-- These are the allowed points and conditions, independent of the value
being prescribed. In particular the two new operands use the same condition. -/
abbrev Policy (O : Fin r → Orbit G steps) :=
  ∀ (m) (T : FinGroup m), Place O T → (Fin r → Bool) → Prop

variable {pol : Policy O}

def Allowed (pol : Policy O) (F : Values O) :=
  (∀ x, F x = (O x).A.one) ∨ ∃ m, ∃ T : FinGroup m, ∃ p : Place O T,
    ∃ bit z, pol m T p bit ∧ NonabelianSimple T ∧ ∀ x, F x = letter p z bit x

theorem split (inputs : ModelProbes.SimpleInputs) (h : Allowed pol F) :
    ∃ F₁ F₂, Allowed pol F₁ ∧ Allowed pol F₂ ∧
      ∀ u, comm (O u).A (F₁ u) (F₂ u) = F u := by
  rcases h with off|⟨m,T,p,bit,z,a,simple,eq⟩
  · exact ⟨blank O,blank O,.inl (fun _ => rfl),.inl (fun _ => rfl),
      fun u => (Restore.comm_unit _).trans (off u).symm⟩
  obtain ⟨x,y,e⟩ := (inputs simple).2.2 z
  have w (x) : Allowed pol (letter p x bit) :=
    .inr ⟨_,T,p,bit,x,a,simple,fun _ => rfl⟩
  refine ⟨_,_,w x,w y,?_⟩
  intro u
  rw [eq,← e]
  unfold letter
  by_cases b : bit u = true
  · rw [ite_eq_left b,ite_eq_left b,ite_eq_left b,p.bracket]
  rw [ite_eq_right b,ite_eq_right b,ite_eq_right b,Restore.comm_unit]

def Partial (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (pol : Policy O) (i L : Nat) :=
  ∀ F, Allowed pol F → ∃ U : SignedWord b, U.length ≤ L ∧ LevelNames.Balanced U ∧
    Through J A i F (evalWord G S U)

theorem initial (S : Fin b → Fin n) (J : Keys O q) (A) (pol) (L) :
    Partial S J A pol 0 L :=
  fun _ _ => ⟨[],Nat.zero_le _,LevelNames.Balanced.nil,zero _ _ _ _⟩

theorem derived (p : Partial S J A pol i L)
    (cat : Catalogue.Ready lab O) (fam : Family J A) (inputs : ModelProbes.SimpleInputs)
    (e : entry steps i = some .derived) : Partial S J A pol (i+1) (4*L) := by
  intro F a
  obtain ⟨F₁,F₂,h,k,z⟩ := split inputs a
  obtain ⟨P,l,_,u⟩ := p _ h
  obtain ⟨Q,d,_,v⟩ := p _ k
  have cap := bracket_short (S:=S) (CosetWords.whole_subgroup G)
    (show LevelNames.Short G S Whole L P from ⟨trivial,l⟩)
    (show LevelNames.Short G S Whole L Q from ⟨trivial,d⟩)
  exact ⟨_,cap.2,bracket_zero _ _,by rw [bracket_eval];exact u.derived v cat fam e z⟩

end

/-! ## An element in the current term preserves all earlier tests -/

theorem previous (v : Catalogue.Valid lab o) (l : o.level < i) (h : term G steps i g) :
    o.ψ g = o.A.one := by
  obtain ⟨_,M,_,⟨ms,e,mem⟩,_,att,_⟩ := v
  obtain ⟨_,_,π,c,_,ker⟩ := att
  apply (ker g).mpr
  intro j y hy
  have hom : Hom G (term G steps o.level) M.group (π j) := (c.onto j).mul
  have z := OrbitPull.kills_next e mem (c.onto j) l h
  rw [hom.conj c.normal.group (earlier steps (Nat.le_of_lt l) h) hy,z,conjugate_one]

theorem previous_aux (a : AuxAt O u₀ j) (l : j < i) (h : term G steps i g) :
    Auxiliary (O u₀).A (O u₀).ψ steps j g :=
  (OrbitTests.auxiliary_iff (O u₀).node.action a.2 g).mpr ⟨g,earlier steps l h,rfl⟩

theorem Through.keep (p : Through J A i F x) (cat : Catalogue.Ready lab O)
    (h : term G steps i y) : Through J A i F (G.mul x y) := by
  constructor
  · intro u l a
    rw [(O u).node.action.map_mul,previous (cat.valid u) l h,(O u).A.mul_one,p.selected _ l a]
  · intro u l a no
    rw [(O u).node.action.map_mul,previous (cat.valid u) l h,(O u).A.mul_one,p.rest _ l a no]
  intro u j l ok a
  have n := (OrbitTests.test_normal (O u).node.action steps j).2.2.2.1
  exact n.group.2.1 _ _ (p.aux _ _ l ok a) (previous_aux ok l h)

def Level (J : Keys O q) (A : Fin q → Prop) (i : Nat) (F : Values O) (g : Fin n) :=
  (∀ x, (O x).level = i → Top J A (J.key x) → (O x).ψ g = F x) ∧
  ∀ x, (O x).level = i → A (J.key x) → ¬Top J A (J.key x) → (O x).ψ g = (O x).A.one

theorem Through.next (p : Through J A i F g) (e : entry steps i = some (.simple ls))
    (h : Level J A i F g) : Through J A (i+1) F g := by
  constructor
  · intro x l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
    · exact h.1 _ z
    exact p.selected _ z
  · intro x l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
    · exact h.2 _ z
    exact p.rest _ z
  intro u j l a
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
  · have d := a.2
    rw [z,e] at d
    cases d
  exact p.aux _ _ z a

theorem Level.add (p : Level J A i F y)
    (h : ∀ x, (O x).level = i → A (J.key x) → (O x).ψ g = (O x).A.one) :
    Level J A i F (G.mul g y) := by
  constructor
  · intro x l a
    rw [(O x).node.action.map_mul,h _ l a.2.1,(O x).A.one_mul,p.1 _ l a]
  intro x l a no
  rw [(O x).node.action.map_mul,h _ l a,(O x).A.one_mul,p.2 _ l a no]

section
variable {pol : Policy O} {ord : Fin c → Nat} {models : ∀ j, FinGroup (ord j)}
  {tests : ∀ j, (Fin n → Fin (ord j)) → Prop}

/-! ## Cancel the existing inner action in each covered coordinate -/

theorem same_action (h : o.ψ g = o.ψ z) (a : term G steps o.level y) (j) :
    o.node.π j (conjugate G g y) = o.node.π j (conjugate G z y) := by
  have v : o.ψ (G.mul g (G.inv z)) = o.A.one := by
    rw [o.node.action.map_mul,o.node.action.inv,h,o.A.mul_inv]
  have e := (o.node.kernel _).mp v j _ ((o.node.coord.conj z).into y a)
  rw [← conjugate_mul,G.mul_assoc,G.inv_mul,G.mul_one] at e
  exact e

theorem inner {π : Fin n → Fin m} {f : Fin o.node.d → Fin m}
    (a : term G steps o.level z) (h : o.ψ (evalWord G S U) = o.ψ z)
    (j : Fin o.node.b) (iso : Readout.Iso o.node.T T f)
    (e : ∀ x, term G steps o.level x → π x = f (o.node.π j x)) :
    LevelNames.Inner G S (term G steps o.level) T π U (f (o.node.π j z)) := by
  intro y b
  have hom : Hom G (term G steps o.level) o.node.T (o.node.π j) := (o.node.coord.onto j).mul
  rw [e _ ((o.node.coord.conj _).into _ b),e _ b,same_action h b,
    hom.conj o.node.coord.normal.group a b,iso.1.conj]

def Included (models : ∀ j, FinGroup (ord j))
    (tests : ∀ j, (Fin n → Fin (ord j)) → Prop) (o : Orbit G steps) :=
  ∀ j : Fin o.node.b, ∃ l π f, tests l π ∧ Readout.Iso o.node.T (models l) f ∧
    ∀ x, term G steps o.level x → π x = f (o.node.π j x)

def Covers (J : Keys O q) (A : Fin q → Prop) (i : Nat) (models : ∀ j, FinGroup (ord j))
    (tests : ∀ j, (Fin n → Fin (ord j)) → Prop) :=
  ∀ u, (O u).level = i → A (J.key u) → Included models tests (O u)

theorem cancel (a : term G steps o.level z) (h : o.ψ (evalWord G S U) = o.ψ z)
    (w : Inside G S (term G steps o.level) Z) (cover : Included models tests o)
    (corr : LevelNames.Correction G S (term G steps o.level) models tests U Z) :
    o.ψ (G.mul (evalWord G S U) (evalWord G S Z)) = o.A.one := by
  rw [o.node.action.map_mul,h,← o.node.action.map_mul]
  have p : Prepare.Presents o (fun j => o.node.π j z) (o.ψ z) :=
    ⟨z,a,rfl,fun _ => rfl⟩
  have q : Prepare.Presents o (fun j => o.node.π j (evalWord G S Z)) (o.ψ (evalWord G S Z)) :=
    ⟨_,w,rfl,fun _ => rfl⟩
  rw [o.node.action.map_mul]
  apply (p.mul q).trivial.mpr
  intro j
  obtain ⟨l,π,f,t,iso,e⟩ := cover j
  have r := corr l π t _ (inner a h j iso e)
  rw [e _ w] at r
  apply iso.2
  rw [iso.1.map_mul,iso.1.one,r,(models l).mul_inv]

theorem Through.correct (p : Through J A i F (evalWord G S U)) (cat : Earlier.Catalogue O)
    (fam : Family J A) (cover : Covers J A i models tests)
    (w : Inside G S (term G steps i) Z)
    (corr : LevelNames.Correction G S (term G steps i) models tests U Z) :
    ∀ u, (O u).level = i → A (J.key u) →
      (O u).ψ (G.mul (evalWord G S U) (evalWord G S Z)) = (O u).A.one := by
  intro u e a
  subst i
  obtain ⟨z,h,t⟩ := (p.passed fam a).image cat
  exact cancel h t.symm w (cover _ rfl a) corr

end

section
variable {pol : Policy O} {ord : Fin c → Nat} {models : ∀ j, FinGroup (ord j)}
  {tests : ∀ j, (Fin n → Fin (ord j)) → Prop}
open SWP.Gate (Test Bounded)
open SWP.LevelNames (Holds Short reading inputs)
open SWP.Naming (join orderExp naturalExp)
variable {gate : Test b} {H₀ : Fin n → Prop} {γ : Fin c} {samples : Fin a → SignedWord b}

/-! ## Conditional operand names from the two canonical labellings -/

def GateName (G : FinGroup n) (S : Fin b → Fin n) (models : ∀ j, FinGroup (ord j))
    (tests : ∀ j, (Fin n → Fin (ord j)) → Prop)
    (k : Fin c) (z : Fin (ord k)) (gate : Test b) (U : SignedWord b) :=
  (∀ π, tests k π → Holds G S π gate → π (evalWord G S U) = z) ∧
  (∀ j π, tests j π → ¬Holds G S π gate → π (evalWord G S U) = (models j).one) ∧
  ∀ j, j ≠ k → ∀ π, tests j π → π (evalWord G S U) = (models j).one

def Source (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (models : ∀ j, FinGroup (ord j)) (tests : ∀ j, (Fin n → Fin (ord j)) → Prop)
    (t h L : Nat) :=
  ∀ gate, Bounded t h gate → (∀ z ∈ inputs gate, Inside G S H z) →
    ∀ k z, ∃ p, Short G S H L p ∧ GateName G S models tests k z gate p

theorem cases_gate (G : FinGroup n) (S : Fin b → Fin n) (π : Fin n → Fin m) (gate) :
    Holds G S π gate ∨ ¬Holds G S π gate := by
  induction gate with
  | eq p q => exact Decidable.em (_ = _)
  | neg z ih => exact ih.elim (fun a => .inr (fun h => h a)) Or.inl
  | both p q l r =>
    rcases l with a|a
    · exact r.elim (fun b => .inl ⟨a,b⟩) (fun b => .inr (fun h => b h.2))
    exact .inr (fun h => a h.1)

theorem order_source {C₀ : Readout.Circuit a c Q} (supply : LevelNames.OrderSupply a r C₀ models)
    (sub : FiniteSubgroup G H₀) (list : ∀ i, Short G S H₀ t (samples i))
    (simple : ∀ j, NonabelianSimple (models j))
    (given : ∀ j π, tests j π → Hom G H₀ (models j) π ∧ Readout.Covers (reading G S π samples) ∧
      C₀.Labels models (models j) (reading G S π samples) j id) (h) :
    Source G S H₀ models tests t h (Q^orderExp r*4^h*t) := by
  intro gate height valid k z
  let target (j : Fin c) : Fin (ord j) := if e : j = k then e.symm ▸ z else (models j).one
  obtain ⟨p,short,a⟩ := LevelNames.order supply sub list height valid target
  have match_at (j) (π) (ok : tests j π) :
      (Holds G S π gate → π (evalWord G S p) = target j) ∧
      (¬Holds G S π gate → π (evalWord G S p) = (models j).one) := by
    obtain ⟨hom,cover,labels⟩ := given j π ok
    exact a _ _ π hom (Gate.itself _ j) (simple j) cover j id labels
  refine ⟨p,short,?_,fun j π ok => (match_at j π ok).2,?_⟩
  · intro π ok on
    rw [(match_at k π ok).1 on]
    unfold target
    rw [dite_eq_left rfl]
  intro j ne π ok
  rcases cases_gate G S π gate with on|off
  · rw [(match_at j π ok).1 on]
    unfold target
    rw [dite_eq_right ne]
  exact (match_at j π ok).2 off

theorem natural_source {C₀ : Points.Circuit a Q} (supply : LevelNames.NaturalSupply a r C₀)
    (sub : FiniteSubgroup G H₀) (list : ∀ i, Short G S H₀ t (samples i))
    {deg : Fin c → Nat} (act : ∀ i, Support.Action (models i) (deg i))
    (alt : ∀ i, Pure.Alternating (act i)) (distinct : ∀ i j, deg i = deg j → i = j)
    (given : ∀ j π, tests j π → Hom G H₀ (models j) π ∧ 9 ≤ deg j ∧
      Error.Covers (act j) (reading G S π samples) ∧ C₀.Labels (reading G S π samples) (act j)) (h) :
    Source G S H₀ models tests t h (Q^naturalExp r*4^h*t) := by
  intro gate height valid k z
  obtain ⟨target,adm,atK,other⟩ := LevelNames.at_degree (act k) (alt k) z Q
  obtain ⟨p,short,a⟩ := LevelNames.natural supply sub list height valid target adm
  have at_j (j) (π) (ok : tests j π) :
      (Holds G S π gate → ∀ i, (act j).act (π (evalWord G S p)) i = target (deg j) i) ∧
      (¬Holds G S π gate → π (evalWord G S p) = (models j).one) := by
    obtain ⟨hom,lo,cover,labels⟩ := given j π ok
    exact a _ _ π hom _ _ lo cover labels
  refine ⟨p,short,?_,fun j π ok => (at_j j π ok).2,?_⟩
  · intro π ok on
    exact (alt k).faithful _ _ (fun i => ((at_j k π ok).1 on i).trans (atK i))
  intro j ne π ok
  rcases cases_gate G S π gate with on|off
  · exact (alt j).faithful _ _ (fun i => ((at_j j π ok).1 on i).trans
      ((other _ (fun e => ne (distinct _ _ e)) i).trans ((act j).one i).symm))
  exact (at_j j π ok).2 off

end

section
variable {pol : Policy O} {ord : Fin c → Nat} {models : ∀ j, FinGroup (ord j)}
  {tests : ∀ j, (Fin n → Fin (ord j)) → Prop}
open SWP.Gate (Test Bounded)
open SWP.LevelNames (Holds Short reading inputs)
open SWP.Naming (join orderExp naturalExp)
variable {gate : Test b} {H₀ : Fin n → Prop} {γ : Fin c} {samples : Fin a → SignedWord b}

/-! ## Disjoint alternatives give a clean ordered product of commutators -/

theorem clean_name (src : Source G S H₀ models tests t h L)
    (simple : ∀ i, NonabelianSimple (models i)) (ore : ModelProbes.SimpleInputs)
    (sub : FiniteSubgroup G H₀) (hom : ∀ j π, tests j π → Hom G H₀ (models j) π)
    (height : Bounded t h gate) (valid : ∀ z ∈ inputs gate, Inside G S H₀ z) (γ z) :
    ∃ p, Clean G S H₀ (4*L) p ∧ GateName G S models tests γ z gate p := by
  obtain ⟨x,y,e⟩ := (ore (simple γ)).2.2 z
  obtain ⟨A,a,s⟩ := src gate height valid γ x
  obtain ⟨B,b,t⟩ := src gate height valid γ y
  have w (j) (π) (h : tests j π) := LevelNames.comm_map sub (hom j π h) a.1 b.1
  refine ⟨bracket A B,⟨bracket_short sub a b,bracket_zero _ _⟩,?_,?_,?_⟩
  · intro π h on
    rw [w _ _ h,s.1 π h on,t.1 π h on,e]
  · intro j π h no
    rw [w _ _ h,s.2.1 j π h no,t.2.1 j π h no,Restore.comm_unit]
  intro j ne π h
  rw [w _ _ h,s.2.2 _ ne π h,t.2.2 _ ne π h,Restore.comm_unit]

set_option genInjectivity false in
structure Alternatives (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (ord : Fin c → Nat) (d t h : Nat) where
  index : Fin d → Fin c
  cond : Fin d → Test b
  target : ∀ i, Fin (ord (index i))
  height : ∀ i, Bounded t h (cond i)
  valid : ∀ i, ∀ z ∈ inputs (cond i), Inside G S H z

variable {plan : Alternatives G S H₀ ord d t h}

def Produces (plan : Alternatives G S H₀ ord d t h) (models : ∀ j, FinGroup (ord j))
    (tests : ∀ j, (Fin n → Fin (ord j)) → Prop) (p : SignedWord b) :=
  (∀ k π, tests k π → (∀ i, plan.index i = k → ¬Holds G S π (plan.cond i)) →
      π (evalWord G S p) = (models k).one) ∧
  ∀ i π, tests (plan.index i) π → Holds G S π (plan.cond i) →
    (∀ j, j ≠ i → plan.index j = plan.index i → ¬Holds G S π (plan.cond j)) →
      π (evalWord G S p) = plan.target i

theorem alternatives (src : Source G S H₀ models tests t h L)
    (simple : ∀ i, NonabelianSimple (models i)) (ore : ModelProbes.SimpleInputs)
    (sub : FiniteSubgroup G H₀) (hom : ∀ j π, tests j π → Hom G H₀ (models j) π)
    (plan : Alternatives G S H₀ ord d t h) :
    ∃ p, Clean G S H₀ (d*(4*L)) p ∧ Produces plan models tests p := by
  obtain ⟨W,w⟩ := CosetWords.finite_selection _ (fun i =>
    clean_name src simple ore sub hom (plan.height i) (plan.valid i) (plan.index i) (plan.target i))
  have all (i) := (w i).1
  have off (k) (π) (e : tests k π) (i) (no : plan.index i = k → ¬Holds G S π (plan.cond i)) :
      π (evalWord G S (W i)) = (models k).one := by
    by_cases eq : plan.index i = k
    · exact (w i).2.2.1 k π e (no eq)
    exact (w i).2.2.2 _ (Ne.symm eq) π e
  refine ⟨join d W,LevelNames.clean_join sub all,?_,?_⟩
  · intro k π e no
    exact LevelNames.all_off sub (hom _ _ e) all (fun i => off _ _ e i (no i))
  intro i π e on no
  exact (LevelNames.one_active sub (hom _ _ e) all i (fun j ne => off _ _ e j (no j ne))).trans
    ((w i).2.1 π e on)

end

end SWP.LeafWords
