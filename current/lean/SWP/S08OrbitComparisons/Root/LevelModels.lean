import SWP.AppendixA.Inputs
import SWP.S08OrbitComparisons.Root.LayerNames

/-! # Build both kinds of layer on the actual generator list -/

namespace SWP.RootLevel

section
open SWP.PositiveWalk SWP.Counting
open SWP.RootPairs (Family ListAt)
open SWP.LevelNames (Short)
open SWP.AltInvert (Dictionary)
open SWP.Schedule (Step Model term term_normal)
open SWP.Earlier (Orbit)
open SWP.Support (Action)
open SWP.OrbitBudget (entry)
variable {n b a K Q h L r t : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {A : Family G K} {steps : List Step} {W : Dictionary b a} {O : Fin r → Orbit G steps}
  {lab : Nat → Model → Nat} {ms : List Model}

def Degrees (ms : List Model) (Q : Nat) :=
  ∀ j, ∃ d, Section.Degree (group ms j) d ∧ d ≤ Q

theorem orderLayer [DecidablePred H] (sub : FiniteSubgroup G H)
    (y : ListAt A S H h L) (big : 2 ≤ Q) (count : y.a ≤ Q)
    (src : Readout.Models (group ms) Q) (degree : Degrees ms Q) :
    Nonempty (Layer G S H ms Q L) := by
  have simple (j) := (ms.get j).simple
  obtain ⟨a,Z,few,short,cover⟩ := orderSamples y sub big count src simple
  obtain ⟨C,small,reads,canon,supply⟩ := orderReader src simple big few
  let c : Chart G H ms :=
    ⟨RootTerminal.Tests (G:=G) (S:=S) C (group ms) Z H,
      fun _ _ ok => ok.1,fun j π ep => normalize_order reads canon ep (cover j π ep)⟩
  exact ⟨⟨c,src.few,degree,a,Z,Nat.le_trans few (Nat.pow_le_pow_right src.pos (by decide)),
    short,.order C small src supply (fun _ _ ok => ok.2)⟩⟩

structure Natural (ms : List Model) (Q : Nat) where
  d : Fin ms.length → Nat
  act : ∀ j, Action (group ms j) (d j)
  alt : ∀ j, Pure.Alternating (act j)
  low : ∀ j, 10 ≤ d j
  le : ∀ j, d j ≤ Q
  distinct : ∀ j k, d j = d k → j = k

theorem naturalLayer (cat : Catalogue.Ready lab O)
    (alpha : Successive.Alphabet K h W) (raw : RootAlphabetBound.RawAt K S W O)
    (big : 9 ≤ Q) (le : K^h ≤ Q) (pos : 1 ≤ L) (round : t < DyadicCalendar.rounds K)
    (stage : entry steps (3*t+1) = some (.simple ms))
    (y : ListAt A S (term G steps (3*t+1)) h L)
    (few : ms.length ≤ Q) (degree : Degrees ms Q) (v : Natural ms Q) :
    Nonempty (Layer G S (term G steps (3*t+1)) ms Q L) := by
  obtain ⟨a,Z,count,short,cover⟩ := naturalSamples cat alpha raw (by omega) le pos round y
  obtain ⟨C,small,reads,_,supply⟩ := naturalReader big count
  let H := term G steps (3*t+1)
  let V := NTests C Z G S H ms v.act
  have full (j) (π) (ep : Onto G H (group ms j) π) :
      ∃ k f, Readout.Iso (group ms j) (group ms k) f ∧ V k (fun x => f (π x)) := by
    obtain ⟨B,alt,cov⟩ := cover (ms.get j) ⟨ms,stage,List.get_mem ms j⟩
      (v.d j) (v.low j) ⟨v.act j,v.alt j⟩ π ep
    obtain ⟨f,iso,onto,h⟩ := normalize_natural reads
      (Nat.le_trans (by decide : 9 ≤ 10) (v.low j)) (v.le j) alt (v.alt j) ep cov
    exact ⟨j,f,iso,onto,h⟩
  let c : Chart G H ms := ⟨V,fun _ _ ok => ok.1,full⟩
  have cost := Nat.mul_le_mul_right L (Nat.pow_le_pow_right
    (by omega : 0 < Q) (by decide : 6 ≤ 14))
  exact ⟨⟨c,few,degree,a,Z,count,fun j => ⟨(short j).1,Nat.le_trans (short j).2 cost⟩,
    .natural C small supply v.d v.act v.alt v.low v.le v.distinct (fun _ _ ok => ok.2)⟩⟩

end

section
open SWP.PositiveWalk
open SWP.OrbitBudget (Fee entry)
open SWP.Schedule (Model Step)
open SWP.ModelList (list limit Lists Distinct Equivalent)
open SWP.RootCitations (Parameters Inputs)
open SWP.RootPairs (base)
open SWP.LeafWords (index charge)
open SWP.DyadicCalendar (ceilLog scale)
variable {n t i K h Q : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs xs : List Fee}
  {p : Parameters} {ms : List Model}

/-! ## Uniform model budgets along the dyadic schedule

Each first list has distinct natural degrees. The second list pays for
order at the square of the current scale, even if K is much larger.
-/

theorem same (clean : Distinct xs) {D E : Model} (a : D ∈ list xs K t)
    (b : E ∈ list xs K t) (iso : Equivalent D E) : D = E := by
  obtain ⟨x,u,_,rfl⟩ := (ModelList.listed _ _ _ _).mp a
  obtain ⟨y,v,_,rfl⟩ := (ModelList.listed _ _ _ _).mp b
  exact congrArg Fee.model (clean.unique u v iso)

theorem nodup (clean : Distinct xs) (K t : Nat) : (list xs K t).Nodup := by
  have h := clean.cut_at (limit K t)
  apply List.Nodup.map_on _ (FirstTag.Roster.list_nodup h)
  intro x u y v eq
  exact h.unique u v (by rw [eq]; exact Equivalent.refl _)

theorem natural (ls : Lists G ys zs) (le : limit K t ≤ Q) :
    Nonempty (Natural (list ys K t) Q) := by
  let ms := list ys K t
  have each (j : Fin ms.length) : ∃ d, 10 ≤ d ∧ d ≤ Q ∧ ModelList.Alt (ms.get j) d := by
    obtain ⟨x,u,w,eq⟩ := (ModelList.listed ys K t _).mp (List.get_mem ms j)
    obtain ⟨low,alt⟩ := (ls.first u).2
    exact ⟨_,low,Nat.le_trans w le,eq ▸ alt⟩
  obtain ⟨d,a⟩ := Classical.axiomOfChoice each
  obtain ⟨B,b⟩ := Classical.axiomOfChoice (fun j => (a j).2.2)
  refine ⟨⟨d,B,b,fun j => (a j).1,fun j => (a j).2.1,?_⟩⟩
  intro j k eq
  have alt : ModelList.Alt (ms.get k) (d j) := eq.symm ▸ (a k).2.2
  obtain ⟨C,c⟩ := alt
  obtain ⟨f,iso⟩ := identify (b j) c
  apply (nodup ls.clean.1 K t).get_inj_iff.mp
  exact same ls.clean.1 (List.get_mem ms j) (List.get_mem ms k) ⟨f,iso.1.1⟩

def countPower (p : Parameters) := (p.degree+1)+(p.degree+1)+p.names
def orderPower (p : Parameters) := ModelBounds.coefficient p.exceptions p.order p.degree
def q (p : Parameters) (h : Nat) := 4+h+countPower p+orderPower p
def budget (p : Parameters) (h K i : Nat) := base K i ^ q p h

theorem base_le (p : Parameters) (h K i) : base K i ≤ budget p h K i :=
  Nat.le_pow (by unfold q; omega)

theorem scale_le (eq : index i = t) : limit K (t+1) ≤ base K i := by
  unfold limit base charge
  rw [eq]
  apply Nat.pow_le_pow_right (by decide)
  have pos : 0 < scale K (t+1) := by
    obtain ⟨j,e⟩ := (DyadicCalendar.scale_spec (Nat.succ_pos t) K).1
    rw [e]
    exact Nat.pow_pos (by decide)
  exact Nat.le_trans (Nat.le_pow (by decide : 0 < 2)) (Nat.le_add_left _ _)

theorem room (p : Parameters) (h i : Nat) (big : 2 ≤ K) :
    9 ≤ budget p h K i ∧ K ≤ budget p h K i ∧ K^h ≤ budget p h K i := by
  have ge := RootPairs.base_ge K i
  have two := Nat.le_trans big ge
  have pos : 0 < base K i := Nat.lt_of_lt_of_le (by decide) two
  refine ⟨Nat.le_trans (by decide : 9 ≤ 2^4) (Nat.le_trans (Nat.pow_le_pow_left two _)
    (Nat.pow_le_pow_right pos ?_)),Nat.le_trans ge (base_le p h K i),
    Nat.le_trans (Nat.pow_le_pow_left ge _) (Nat.pow_le_pow_right pos ?_)⟩ <;> unfold q <;> omega

theorem degrees (le : limit K t ≤ Q) : Degrees (list xs K t) Q := by
  intro j
  obtain ⟨x,u,w,eq⟩ := (ModelList.listed xs K t _).mp (List.get_mem _ j)
  unfold group
  rw [← eq]
  exact ⟨_,x.minimum.1,Nat.le_trans w le⟩

theorem few (inp : Inputs p) (clean : Distinct xs) (h : Nat) (eq : index i = t) :
    (list xs K (t+1)).length ≤ budget p h K i := by
  have a := clean.price inp.classification.list inp.classification.degree K (Nat.succ_pos t)
  have b := scale_le (K:=K) eq
  apply Nat.le_trans (Nat.le_trans a (Nat.pow_le_pow_left b _))
  apply Nat.pow_le_pow_right (Nat.pow_pos (by decide))
  unfold q countPower
  omega

theorem order_bound (inp : Inputs p) (ls : Lists G ys zs) (h : Nat) (eq : index i = t)
    (D) (mem : D ∈ list zs K (t+1)) : D.size ≤ budget p h K i := by
  obtain ⟨x,u,le,rfl⟩ := (ModelList.listed _ _ _ _).mp mem
  have ord := ModelBounds.second_order (a:=x) inp.classification.list
    inp.classification.degree inp.classification.order (ls.second u).2
  obtain ⟨j,e⟩ := (DyadicCalendar.scale_spec (Nat.succ_pos t) K).1
  have cap : DyadicCalendar.cap x.degree ≤ scale K (t+1) := by
    rw [e,DyadicCalendar.cap_minimal,← e]
    exact le
  apply Nat.le_trans (Nat.le_trans ord (Nat.pow_le_pow_left le _))
  unfold limit budget base charge
  rw [eq,← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Nat.mul_assoc, Nat.mul_right_comm]
  apply Nat.mul_le_mul
  · exact Nat.le_trans (Nat.mul_le_mul_left _ cap)
      (by rw [Nat.pow_two]; exact Nat.le_add_left _ _)
  unfold q orderPower
  omega

end

section
open SWP.PositiveWalk
open SWP.OrbitBudget (Fee entry)
open SWP.Schedule (Model Step term term_normal)
open SWP.ModelList (list limit Lists plan)
open SWP.RootCitations (Parameters Inputs)
open SWP.RootPairs (Family ListAt base)
open SWP.LeafWords (index index_round)
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.RootSchedule
open SWP.DyadicCalendar (rounds)
variable {n b a r t i K h L : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}
  {p : Parameters} {ms : List Model} {S : Fin b → Fin n} {A : Family G K} {W : Dictionary b a}
  {O : Fin r → Orbit G (plan ys zs K)} {lab : Nat → Model → Nat}

/-! ## A complete relation supply at the prescribed scales

The constructor applies to every short joint list, so it may be used in
the induction which produces those lists. The scale exponent depends on
the fixed mathematical inputs and the alphabet exponent alone.
-/

theorem slot (lt : i < (plan ys zs K).length)
    (stage : entry (plan ys zs K) i = some (.simple ms)) :
    ∃ t, t < rounds K ∧ (i = 3*t+1 ∧ ms = list ys K (t+1) ∨
      i = 3*t+2 ∧ ms = list zs K (t+1)) := by
  rw [ModelList.plan_length] at lt
  let t := i/3
  have l : t+1 ≤ rounds K := by unfold t; omega
  have cuts : i = 3*t ∨ i = 3*t+1 ∨ i = 3*t+2 := by unfold t; omega
  let U := list ys K
  let V := list zs K
  obtain ⟨tail,eq⟩ := rounds_prefix U V l
  change entry (Schedule.rounds U V (rounds K)) i = _ at stage
  rw [eq] at stage
  refine ⟨t,l,?_⟩
  rcases cuts with e|e|e
  · rw [e,entry_prefix (entry_final_derived U V t) tail] at stage
    cases stage
  · rw [e,entry_prefix (entry_final_alt U V t) tail] at stage
    cases stage
    exact .inl ⟨e,rfl⟩
  rw [e,entry_prefix (entry_final_second U V t) tail] at stage
  cases stage
  exact .inr ⟨e,rfl⟩

theorem scheduled (inp : Inputs p) (ls : Lists G ys zs)
    (cat : Catalogue.Ready lab O) (alpha : Successive.Alphabet K h W)
    (raw : RootAlphabetBound.RawAt K S W O)
    (lt : i < (plan ys zs K).length)
    (stage : entry (plan ys zs K) i = some (.simple ms))
    (pos : 1 ≤ L) (y : ListAt A S (term G (plan ys zs K) i) h L) :
    Nonempty (Layer G S (term G (plan ys zs K) i) ms (budget p h K i) L) := by
  obtain ⟨t,bnd,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := slot lt stage
  · have idx := (index_round t).2.1
    obtain ⟨big,_,le⟩ := room p h (3*t+1) alpha.big
    have lim := Nat.le_trans (scale_le (K:=K) idx) (base_le p h K _)
    obtain ⟨v⟩ := natural ls lim
    exact naturalLayer cat alpha raw big le pos bnd stage y (few inp ls.clean.1 _ idx)
      (degrees lim) v
  have idx := (index_round t).2.2
  obtain ⟨big,_,le⟩ := room p h (3*t+2) alpha.big
  have lim := Nat.le_trans (scale_le (K:=K) idx) (base_le p h K _)
  have src : Readout.Models (group (list zs K (t+1))) (budget p h K (3*t+2)) :=
    ⟨by omega,few inp ls.clean.2 _ idx,fun j =>
      order_bound inp ls _ idx _ (List.get_mem _ j),fun j =>
      inp.simple.two _ ((list zs K (t+1)).get j).simple⟩
  exact orderLayer (term_normal _ _ _).group y (by omega) (Nat.le_trans y.size le)
    src (degrees lim)

def exponent (p : Parameters) (h : Nat) := q p h * RootRelations.Context.exponent nameCost

theorem supply (inp : Inputs p) (ls : Lists G ys zs)
    (cat : Catalogue.Ready lab O) (alpha : Successive.Alphabet K h W)
    (raw : RootAlphabetBound.RawAt K S W O) (A : Family G K) :
    RootPairs.Supply A S (plan ys zs K) h (exponent p h) := by
  intro i lt ms stage L pos y
  obtain ⟨z⟩ := scheduled inp ls cat alpha raw lt stage pos y
  obtain ⟨big,ge,le⟩ := room p h i alpha.big
  rw [exponent,Nat.pow_mul]
  exact z.relations (term_normal _ _ _).group (by omega) ge y (Nat.le_trans y.size le)

end

section
open SWP.PositiveWalk
open SWP.OrbitBudget (Fee entry)
open SWP.Schedule (Model Step term term_normal)
open SWP.ModelList (Lists plan)
open SWP.RootCitations (Parameters Inputs Search)
open SWP.RootPairs (Family ListAt base)
open SWP.Reduce (atDegree)
open SWP.RootWords (limit)
variable {n b a r i K h L R : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}
  {p : Parameters} {ms : List Model} {S : Fin b → Fin n} {A : Family G K} {steps : List Step}

/-! ## Joint lists, normalized layers and correction readers for the whole plan -/

/-- The correction exponent is chosen over all model families at once. -/
def ReadingBound (R : Nat) :=
  ∀ Q c (ord : Fin c → Nat) (M : ∀ i, FinGroup (ord i)),
    (∀ i, SimpleQuotients.NonabelianSimple (M i)) → (∀ i, ∃ d, Section.Degree (M i) d ∧ d ≤ Q) →
    LevelNames.Readers M (Q^R)

theorem readingBound (inp : Inputs p) : ∃ R, ReadingBound R :=
  LevelNames.readers inp.classified inp.simple.inputs

theorem ends (ls : Lists G ys zs) (joint : Reduce.Separating G gen K) :
    RecordRead.Ends G (plan ys zs K) := by
  have le : Reduce.Small K (atDegree K) := fun _ _ a => Nat.le_of_eq a.1
  have all := joint.assignments le (ls.covered K gen _)
  intro x
  rw [ModelList.plan_length]
  exact (Termination.termination External.generalized_palfy_wolf all x).mp

def listPower (p : Parameters) (h : Nat) := RootPairs.cap h (exponent p h)

structure Stage (steps : List Step) where
  i : Nat
  lt : i < steps.length
  ms : List Model
  atLevel : entry steps i = some (.simple ms)

theorem Stage.ext {s t : Stage steps} (e : s.i = t.i) : s = t := by
  obtain ⟨i,h,ms,u⟩ := s
  obtain ⟨j,g,ns,v⟩ := t
  change i = j at e
  subst j
  rw [u] at v
  cases v
  rfl

def stage (lt : i < steps.length) (atLevel : entry steps i = some (.simple ms)) :
    Stage steps := ⟨i,lt,ms,atLevel⟩

set_option genInjectivity false in
structure System (p : Parameters) (K h R : Nat) (G : FinGroup n)
    (S : Fin b → Fin n) (steps : List Step) where
  big : 2 ≤ K
  A : Family G K
  lists : ∀ i, i ≤ steps.length → ListAt A S (term G steps i) h (limit K (listPower p h))
  levels : ∀ s : Stage steps,
    Layer G S (term G steps s.i) s.ms (budget p h K s.i) (limit K (listPower p h))
  reader : ReadingBound R
  finish : RecordRead.Ends G steps

theorem system (inp : Inputs p) (read : ReadingBound R) (big : 2 ≤ K)
    (ls : Lists G ys zs) (joint : Reduce.Separating G gen K)
    (x : Search p K G gen ys zs) :
    Nonempty (System p K p.h R G x.lettersAt (plan ys zs K)) := by
  obtain ⟨A⟩ := RootPairs.choices joint
  obtain ⟨a,W,alpha,raw⟩ := x.raw
  have rels := supply inp ls x.catalogue alpha raw A
  have wide : 14 ≤ p.h := Nat.le_trans (by decide : 14 ≤ 80) RootAlphabetBound.room
  have each (i) (le : i ≤ (plan ys zs K).length) := RootPairs.lists x.generated
    big x.letters wide rels (ModelList.plan_length _ _ _) le
  let Y i le := Classical.choice (each i le)
  have pos : 1 ≤ limit K (listPower p p.h) := Nat.pow_pos (by decide)
  have level (s : Stage (plan ys zs K)) := scheduled inp ls x.catalogue alpha raw
    s.lt s.atLevel pos (Y s.i (Nat.le_of_lt s.lt))
  exact ⟨⟨big,A,Y,fun s => Classical.choice (level s),read,ends ls joint⟩⟩

namespace System
variable (u : System p K h R G S steps) (s : Stage steps)

abbrev frame := (u.levels s).chart.frames s.atLevel
abbrev Y := u.lists s.i (Nat.le_of_lt s.lt)

theorem names :
    ((u.levels s).chart.context (term_normal G steps s.i).group S).Names (budget p h K s.i)
      (limit K (listPower p h)) nameCost :=
  (u.levels s).names _ (Nat.lt_of_lt_of_le (by decide) (room p h _ u.big).1)

theorem readers : LevelNames.Readers (u.frame s).group (budget p h K s.i ^ R) :=
  u.reader _ _ _ _ (fun j => (s.ms.get j).simple) (u.levels s).degree

end System

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step term term_normal)
open SWP.RootCitations (Parameters)
open SWP.RootPairs (base)
open SWP.LeafWords (charge index rate)
open SWP.RootWords (limit limit_mono limit_add)
open SWP.RecordRead (Calendar spent)
open SWP.DyadicCalendar (ceilLog scale)
variable {n b i j K h L R t e : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step}

/-! ## A common word budget and the calendar for testing earlier levels -/

theorem limit_pow (K i j) : limit K i ^ j = limit K (i*j) := by
  unfold limit Growth.QuasiBound
  rw [← Nat.pow_mul,Nat.mul_right_comm]

theorem charge_bound (big : 2 ≤ K) (i) :
    charge K i ≤ 5*(ceilLog K*ceilLog K) := by
  have sc := Nat.le_trans (DyadicCalendar.scale_spec (show 0 < i+1 from Nat.succ_pos i) K).2.2 (DyadicCalendar.cap_le big)
  have sq := Nat.mul_le_mul sc sc
  rw [Nat.mul_mul_mul_comm 2 (ceilLog K) 2] at sq
  have lo := Nat.le_mul_of_pos_right (ceilLog K) (DyadicCalendar.ceilLog_positive big)
  unfold charge
  rw [Nat.pow_two]
  omega

def scalePower (p : Parameters) (h : Nat) := 5*q p h
def fixedPower (p : Parameters) (h : Nat) := scalePower p h * nameCost + listPower p h
def correction (p : Parameters) (h R : Nat) := 3*(q p h + q p h*R + 3)*50

theorem budget_le (big : 2 ≤ K) (p : Parameters) (h i : Nat) :
    budget p h K i ≤ limit K (scalePower p h) := by
  rw [scalePower,← limit_pow]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (charge_bound big (index i))) _

theorem budget_pow (big : 2 ≤ K) (p : Parameters) (h i e : Nat) :
    budget p h K i ^ e ≤ limit K (scalePower p h * e) := by
  rw [← limit_pow]
  exact Nat.pow_le_pow_left (budget_le big p h i) _

theorem fixed_le (big : 2 ≤ K) (p : Parameters) (h i : Nat) :
    budget p h K i ^ nameCost * limit K (listPower p h) ≤ limit K (fixedPower p h) := by
  rw [fixedPower,limit_add]
  exact Nat.mul_le_mul_right _ (budget_pow big p h i _)

theorem size_at (p : Parameters) (h K i) :
    budget p h K i = 2^(q p h * charge K (index i)) := by
  rw [budget,base,← Nat.pow_mul,Nat.mul_comm]

theorem reader_at (p : Parameters) (h K i R) :
    budget p h K i ^ R = 2^((q p h*R) * charge K (index i)) := by
  rw [size_at,← Nat.pow_mul,Nat.mul_right_comm]

def price (p : Parameters) (h R K : Nat) := rate K (q p h) (q p h*R)

namespace System

variable (u : System p K h R G S steps) (s : Stage steps)

theorem fixed :
    LevelNames.Named G S (term G steps s.i) (u.frame s).group (u.frame s).valid
      (limit K (fixedPower p h)) :=
  RootRelations.Context.fixed_raise (u.names s).fixed (fixed_le u.big p h s.i)

include u in
theorem calendar (j) (le : limit K (fixedPower p h) ≤ L) :
    Calendar G S steps j L (price p h R K) := by
  refine ⟨fun i _ _ _ => LeafWords.rate_pos u.big _ _ i,?_⟩
  intro i _ lt ms a
  let s := stage lt a
  refine ⟨u.frame s,_,_,le,u.fixed s,u.readers s,?_⟩
  have few := Nat.le_trans (u.levels s).few (Nat.le_of_eq (size_at p h K i))
  have degree := Nat.le_of_eq (reader_at p h K i R)
  exact Nat.le_trans (Nat.le_succ _) (LeafWords.fee few degree
    (LeafWords.charge_pos u.big _))

include u in
theorem spent_le (len : steps.length = 3*DyadicCalendar.rounds K) :
    spent (price p h R K) steps.length ≤ correction p h R * (ceilLog K*ceilLog K) := by
  rw [len]
  exact (LeafWords.rate_costs K (q p h) (q p h*R)).total u.big

end System

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step term)
open SWP.Earlier (Orbit)
open SWP.RootCitations (Parameters Inputs)
open SWP.RootWords (limit limit_mono limit_add)
open SWP.RecordRead (Checks Isolates Prescribe Detects)
variable {n b r K h R d e : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps}

/-! ## Conditional prescriptions and detectors for the normalized layers -/

def operand (p : Parameters) (h e : Nat) := fixedPower p h + e
def conditional (p : Parameters) (h e : Nat) := scalePower p h * nameCost + e + operand p h e
def prescribePower (p : Parameters) (h e : Nat) := scalePower p h + conditional p h e
def detectPower (p : Parameters) (h R e : Nat) := correction p h R + prescribePower p h e

theorem fixed_room (p : Parameters) (h e : Nat) : fixedPower p h ≤ prescribePower p h e := by
  unfold prescribePower conditional operand
  omega

namespace System

variable (u : System p K h R G S steps) (s : Stage steps)

theorem source (depth : 4^d ≤ limit K e) :
    LeafWords.Source G S (term G steps s.i) (u.frame s).group (u.frame s).valid
      (limit K (operand p h e)) d (limit K (conditional p h e)) := by
  have small := Nat.le_trans (fixed_le u.big p h s.i)
    (limit_mono (Nat.le_add_right _ e) K)
  apply RootRelations.Context.source_raise ((u.names s).tests _ small d)
  rw [conditional,limit_add K (_+_) (operand p h e),limit_add K (_*_) e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (budget_pow u.big p h s.i _) depth)

theorem prescribe {F : (u.frame s).Test} (depth : 4^d ≤ limit K e)
    (reads : Checks (u.frame s) S F (limit K (operand p h e)) d) :
    Prescribe (u.frame s) S F (limit K (prescribePower p h e)) := by
  have iso : Isolates (u.frame s) S F (limit K (conditional p h e)) := by
    intro i z
    obtain ⟨B,small,valid,tests⟩ := reads i
    obtain ⟨V,len,ok⟩ := u.source s depth B small valid i z
    exact ⟨V,len,fun π v => ⟨fun h => ok.1 _ v ((tests _ v).mpr h),
      fun no => ok.2.1 _ _ v (fun h => no ((tests _ v).mp h))⟩,ok.2.2⟩
  intro a
  obtain ⟨W,len,ok⟩ := iso.names a
  refine ⟨W,⟨len.1,Nat.le_trans len.2 ?_⟩,ok⟩
  rw [prescribePower,limit_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (u.levels s).few (budget_le u.big p h s.i))

theorem detector (inp : Inputs p) (len : steps.length = 3*DyadicCalendar.rounds K)
    {F : (u.frame s).Test} (depth : 4^d ≤ limit K e)
    (reads : Checks (u.frame s) S F (limit K (operand p h e)) d) :
    ∃ V, LevelNames.Short G S (term G steps s.i) (limit K (detectPower p h R e)) V ∧
      Detects (u.frame s) S F V := by
  have data := u.calendar s.i (limit_mono (fixed_room p h e) K)
  exact RecordRead.word u.finish data
    (fun i => inp.simple.ore _ ((u.frame s).model i).simple)
    s.atLevel (u.prescribe s depth reads) s.lt (Nat.le_refl _) (u.spent_le len)

end System

end

end SWP.RootLevel
