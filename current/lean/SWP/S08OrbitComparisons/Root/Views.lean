import SWP.S08OrbitComparisons.Root.ZoneActions

/-! # Short injective codes for coordinate signatures

For a natural model read only the square indexed by K, even though the
same circuit was built with a larger padding for the naming theorem.
For a small-order model encode elements in binary.
-/

namespace SWP.RootLevel
open SWP.PositiveWalk

section
open SWP.Schedule (Step Model)
open SWP.RootCitations (Parameters)
open SWP.OrbitBudget (Fee)
open SWP.ModelList (Lists plan)
open SWP.Signature (Vec)
open SWP.EdgeRead (Reads matrix matrix_exact)
open SWP.LevelNames (reading)
open SWP.RootWords (limit)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r d e Q a l m : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {gen : Fin 2 → Fin n} {steps : List Step} {ys zs : List Fee} {T : FinGroup m}
  {u : System p K h R G S steps} {s : Stage steps} {j : s.Index}

def Fits (steps : List Step) (K : Nat) :=
  ∀ (s : Stage steps) j, ∃ d, Series.Minimum (s.T j) d ∧ d ≤ K

theorem fits (ls : Lists G ys zs) (joint : Reduce.Separating G gen K) :
    Fits (plan ys zs K) K := by
  have each (xs : List Fee) (t) (D : Model) (mem : D ∈ ModelList.list xs K t)
      (inc : ∀ x ∈ xs, x ∈ ys ∨ x ∈ zs) : ∃ d, Series.Minimum D.group d ∧ d ≤ K := by
    obtain ⟨x,h,_,rfl⟩ := (ModelList.listed _ _ _ _).mp mem
    exact ⟨_,x.minimum,ls.fit joint (inc _ h)⟩
  rintro ⟨i,lt,ms,stage⟩
  obtain ⟨t,_,⟨_,eq⟩|⟨_,eq⟩⟩ := slot lt stage
  · subst ms
    exact fun j => each ys (t+1) _ (List.get_mem _ j) (fun _ a => .inl a)
  subst ms
  exact fun j => each zs (t+1) _ (List.get_mem _ j) (fun _ a => .inr a)

theorem readSquare {Ω : Type} {E : Ω → Wires.Env l} {F : Ω → Fin a → Fin m}
    {A : Support.Action T d} {C : Points.Circuit a Q}
    (small : C.Small h) (labels : ∀ x, C.Labels (F x) A) (le : d ≤ K) (fit : K ≤ Q) :
    Reads E 20 h T (matrix A le) F := by
  intro y query
  apply EdgeRead.Bits.pack (Y:=fun x => OrbitCodes.pad le (A.act (y x)))
  intro i j
  apply (query _ (small.2 (Fin.castLE fit i) (Fin.castLE fit j))).congr
  intro x
  exact (((labels x).2.2 (y x)).2 _ _).trans (EdgeRead.entry A le (y x) i j)

def widthPower (p : Parameters) (h : Nat) := scalePower p h + 2
def decodeCost (p : Parameters) (h : Nat) := scalePower p h + 5
def decodeDepth (p : Parameters) (h : Nat) := 7000*scalePower p h+100

abbrev sq (K : Nat) := ceilLog K * ceilLog K

theorem sq_pos (big : 2 ≤ K) : 0 < sq K :=
  Nat.mul_pos (DyadicCalendar.ceilLog_positive big) (DyadicCalendar.ceilLog_positive big)

theorem log_budget (p : Parameters) (h i : Nat) (big : 2 ≤ K) :
    ceilLog (budget p h K i) ≤ scalePower p h * sq K :=
  DyadicCalendar.ceilLog_le.mpr (budget_le big p h i)

theorem log_width (p : Parameters) (h i : Nat) (big : 2 ≤ K) :
    ceilLog (budget p h K i) ≤ K^widthPower p h := by
  have small : ceilLog K ≤ K := DyadicCalendar.ceilLog_le.mpr (Growth.le_two_pow _)
  have c := Nat.le_trans (Growth.le_two_pow (scalePower p h))
    (Nat.pow_le_pow_left big _)
  rw [widthPower,Nat.pow_add,Nat.pow_two K]
  exact Nat.le_trans (log_budget p h i big) (Nat.mul_le_mul c (Nat.mul_le_mul small small))

set_option genInjectivity false in
structure Decoder (u : System p K h R G S steps) (s : Stage steps) (j : s.Index) where
  w : Nat
  code : Fin (s.order j) → Vec w
  sep : CosetReader.Separates code
  width : w ≤ K^widthPower p h
  cost : Nat
  depth : Nat
  short : cost ≤ limit K (decodeCost p h)
  low : depth ≤ decodeDepth p h * sq K
  reads : ∀ {Ω : Type} {l} (E : Ω → Wires.Env l) (π : Ω → Fin n → Fin (s.order j)),
    (∀ x, (u.frame s).valid j (π x)) →
    Reads E cost depth (s.T j) code (fun x => reading G S (π x) (u.levels s).Z)

theorem decoder (u : System p K h R G S steps) (fit : Fits steps K)
    (s : Stage steps) (j : s.Index) : Nonempty (Decoder u s j) := by
  let Q := budget p h K s.i
  have bits := (DyadicCalendar.ceilLog_spec Q).1
  have log : ceilLog Q ≤ scalePower p h * sq K := log_budget _ _ _ u.big
  have pos := sq_pos u.big
  have large : 2^5 ≤ limit K 5 :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right 5 pos)
  have q_le : Q ≤ limit K (scalePower p h) := budget_le u.big _ _ _
  cases (u.levels s).coding with
  | order C small models supply ok =>
    obtain ⟨code,sep⟩ := CosetReader.digits (Nat.le_trans (models.size j) bits)
    refine ⟨⟨_,code,sep,log_width _ _ _ u.big,Q+Q,orderDepth Q 8+1+1+ceilLog Q+2,
      ?_,?_,?_⟩⟩
    · rw [decodeCost,RootWords.limit_add,← Nat.mul_two]
      exact Nat.mul_le_mul q_le (Nat.le_trans (by decide) large)
    · rw [decodeDepth,Nat.add_mul,Nat.mul_assoc]
      unfold orderDepth orderBits
      omega
    intro Ω l E π v
    exact EdgeRead.order_reads small (fun x => (ok j _ (v x)).2) (models.size j) code bits
  | natural C small supply d act alt low le distinct ok =>
    obtain ⟨m,min,bound⟩ := fit s j
    have deg : d j ≤ K := Nat.le_trans
      (Nat.le_of_eq (ModelList.minimum ⟨s.ms.get j,m,min⟩
        (Nat.le_trans (by decide : 5 ≤ 10) (low j)) ⟨act j,alt j⟩)) bound
    have width : K*K ≤ K^widthPower p h := by
      rw [← Nat.pow_two]
      exact Nat.pow_le_pow_right (by have := u.big; omega) (Nat.le_add_left _ _)
    refine ⟨⟨_,_,matrix_exact (alt j) deg,width,20,naturalDepth Q 72,?_,?_,?_⟩⟩
    · exact Nat.le_trans (Nat.le_trans (by decide) large)
        (RootWords.limit_mono (Nat.le_add_left _ _) K)
    · rw [decodeDepth,Nat.add_mul,Nat.mul_assoc]
      unfold naturalDepth
      omega
    intro Ω l E π v
    exact readSquare small (fun x => (ok j _ (v x)).2) deg (room p h s.i u.big).2.1

end

section
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters)
open SWP.RootWords (limit limit_add limit_mono)
open SWP.Gate (Bound)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R i a c d e t : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {u : System p K h R G S steps} {s : Stage steps} {j : s.Index}

/-! ## A common walk list and the cost of reading an edge -/

theorem log_sq (big : 2 ≤ K) : ceilLog K ≤ sq K :=
  Nat.le_mul_of_pos_right _ (DyadicCalendar.ceilLog_positive big)

theorem limit_big (big : 2 ≤ K) : 2 ≤ limit K 1 :=
  Nat.le_trans big (RootWords.alphabet big (Nat.le_of_eq (Nat.pow_one _).symm))

theorem limit_sum (big : 2 ≤ K) (x : a ≤ limit K c) (y : d ≤ limit K e) :
    a+d ≤ limit K (c+e+1) := by
  rw [limit_add]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans x (limit_mono (Nat.le_add_right c e) K))
      (Nat.le_trans y (limit_mono (Nat.le_add_left e c) K)))
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (limit_big big))

theorem limit_prod (x : a ≤ limit K c) (y : d ≤ limit K e) :
    a*d ≤ limit K (c+e) := by
  rw [limit_add]
  exact Nat.mul_le_mul x y

theorem poly_raise (big : 2 ≤ K) (x : a ≤ K^c) (le : c ≤ e) : a ≤ K^e :=
  Nat.le_trans x (Nat.pow_le_pow_right (by omega) le)

abbrev count (b K : Nat) := Transport.trials b (K^2)+1

theorem count_le (big : 2 ≤ K) (letters : b ≤ K^h) : count b K ≤ K^(h+15) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl _⟩
  have two : Bound K 1 2 := Bound.num big (by decide)
  have lam : Bound K h b := ⟨letters⟩
  have deg : Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  have bits := ((deg.exp 2).prod lam).plus (deg.plus deg big) big
  exact poly_raise big (((two.prod deg).prod (bits.plus one big)).plus one big).le (by omega)

theorem horizon_le (big : 2 ≤ K) (letters : b ≤ K^h) :
    Transport.horizon b (K^2) ≤ K^(h+19) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl _⟩
  have two : Bound K 1 2 := Bound.num big (by decide)
  have lam : Bound K h b := ⟨letters⟩
  have deg : Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  have q := (two.prod deg).prod (two.prod deg)
  exact poly_raise big (((two.prod (lam.plus one big)).prod
    ((deg.exp 2).plus one big)).prod (q.prod q)).le (by omega)

structure Walk (b K h : Nat) where
  W : Fin (count b K) → SignedWord b
  visits : EdgeRead.Visits b (K^2) W
  empty : Fin (count b K)
  nil : W empty = []
  length : ∀ i, (W i).length ≤ K^(h+19)

theorem walk (big : 2 ≤ K) (letters : b ≤ K^h) : Nonempty (Walk b K h) := by
  obtain ⟨W,visits,⟨x,nil⟩,len⟩ := EdgeRead.walks b (show 0 < K^2 from Nat.pow_pos (by omega))
  exact ⟨⟨W,visits,x,nil,fun i => Nat.le_trans (len i) (horizon_le big letters)⟩⟩

def tablePower (p : Parameters) (h : Nat) := h+15+widthPower p h+h
def tableDepth (p : Parameters) (h : Nat) := decodeDepth p h + 46*tablePower p h + 100
def tableCost (p : Parameters) (h e : Nat) :=
  let t := h+19+e+1
  decodeCost p h + (t + fixedPower p h + 1 + t + 1)

theorem Decoder.fit (z : Decoder u s j) (letters : b ≤ K^h) :
    EdgeRead.Fits (count b K) z.w (u.Y s).a (ceilLog K * tablePower p h) := by
  unfold tablePower
  have wd := z.width
  have wd' := Nat.mul_le_mul wd (u.Y s).size
  rw [← Nat.pow_add] at wd'
  exact ⟨OrderAttr.log_size (poly_raise u.big (count_le u.big letters) (by omega)),
    OrderAttr.log_size (poly_raise u.big wd (by omega)),
    OrderAttr.log_size (poly_raise u.big wd' (by omega))⟩

abbrev Decoder.height (z : Decoder u s j) :=
  EdgeRead.readDepth z.depth (ceilLog K * tablePower p h)

abbrev Decoder.rate (z : Decoder u s j) (L : Nat) :=
  z.cost * EdgeRead.price (K^(h+19)) L (limit K (fixedPower p h))

theorem Decoder.low_table (z : Decoder u s j) :
    z.height + 1 + ceilLog K * 8 ≤ tableDepth p h * sq K := by
  have ht := z.low
  have lg := log_sq u.big
  have pos := sq_pos u.big
  have m := Nat.mul_le_mul_left (tablePower p h) lg
  rw [Nat.mul_comm (tablePower p h) (ceilLog K)] at m
  rw [tableDepth,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 46]
  unfold height EdgeRead.readDepth EdgeRead.depth EdgeRead.countDepth EdgeRead.cmp
  omega

theorem Decoder.cost_table (z : Decoder u s j) (le : a ≤ limit K e) :
    z.rate a ≤ limit K (tableCost p h e) := by
  have t := limit_sum u.big (RootWords.alphabet u.big (Nat.le_refl (K^(h+19)))) le
  exact limit_prod z.short (limit_sum u.big
    (limit_sum u.big t (Nat.le_refl (limit K (fixedPower p h)))) t)

end

section
open SWP.Schedule (Step term term_normal)
open SWP.RootCitations (Parameters Search)
open SWP.Earlier (Orbit)
open SWP.EdgeRead (View Generated)
open SWP.LevelNames (Short)
open SWP.RootWords (limit)
open SWP.ModelList (plan)
open SWP.OrbitBudget (Fee)
open SWP.DyadicCalendar (ceilLog)
variable {n b K h R r a L l : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {gen : Fin 2 → Fin n} {ys zs : List Fee}

/-! ## The labelled edge views of an actual catalogue -/

structure Travel (O : Fin r → Orbit G steps) (S : Fin b → Fin n) (K h : Nat) where
  pt : ∀ x, RecordRead.Point (O x) K
  small : ∀ x, (O x).node.b ≤ K^2
  gen : Generated G S
  letters : b ≤ K^h
  walks : Walk b K h

theorem travel (big : 2 ≤ K) (x : Search p K G gen ys zs) :
    Nonempty (Travel x.O x.lettersAt K p.h) := by
  obtain ⟨W⟩ := walk big x.letters
  refine ⟨⟨x.pt,?_,x.generated,x.letters,W⟩⟩
  intro i
  obtain ⟨e,_⟩ := x.matchesPoint i
  exact Nat.le_trans (Nat.le_of_eq e) (x.pt i).small.few

structure Probes (u : System p K h R G S steps) (s : Stage steps) (j : s.Index)
    (P : Fin a → Fin (s.order j)) where
  inj : ∀ i k, P i = P k → i = k
  inv : ClassicalData.Invariant (s.T j) P
  D : Fin a → SignedWord b
  short : ∀ i, Short G S (term G steps s.i) (limit K (fixedPower p h)) (D i)
  fixed : ∀ i π, (u.frame s).valid j π → π (evalWord G S (D i)) = P i

variable {P : Fin a → Fin (s.order j)}

theorem probes (u : System p K h R G S steps) (inj : ∀ i k, P i = P k → i = k)
    (inv : ClassicalData.Invariant (s.T j) P) : Nonempty (Probes u s j P) := by
  obtain ⟨D,e⟩ := CosetWords.finite_selection _ (fun i => (u.fixed s).get j (P i))
  exact ⟨⟨inj,inv,D,fun i => (e i).1,fun i => (e i).2.1⟩⟩

def blank (u : System p K h R G S steps) (s : Stage steps) (j : s.Index) :
    Probes u s j (a:=0) Fin.elim0 :=
  ⟨fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,Fin.elim0,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

namespace Travel
variable (t : Travel O S K h) (z : Decoder u s j) (g : Probes u s j P) (V : SignedWord b)

noncomputable def view (v : Spot u O s j) :
    View G S (term G steps s.i) (s.T j) t.walks.W V g.D P :=
  let σ := Classical.choose v.chart.action
  let law := Classical.choose_spec v.chart.action
  let ρ := EdgeRead.response law.1 g.inj g.inv (evalWord G S V)
  ⟨_,v.chart.π,v.chart.coords,(O v.x).node.F,σ,law.1,law.2,v.origin,
    t.walks.visits _ (t.small v.x) t.gen v.chart.transitive v.origin,
    fun i y => g.fixed y _ (v.chart.ok i).1,Classical.choose ρ,Classical.choose_spec ρ⟩

theorem lists (le : V.length ≤ L) :
    EdgeRead.Lists G S (term G steps s.i) t.walks.W V (u.levels s).Z
      (u.Y s).Y g.D P (K^(h+19)) L (limit K (fixedPower p h)) := by
  refine ⟨term_normal _ _ _,t.walks.length,le,?_,?_,g.short,g.inj⟩
  · intro i
    have step : 14 ≤ nameCost := Nat.le_add_left _ _
    have pos := (room p h s.i u.big).1
    exact ⟨((u.levels s).short i).1,Nat.le_trans ((u.levels s).short i).2
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (by decide) pos) step)) (fixed_le u.big p h s.i))⟩
  intro i
  exact ⟨((u.Y s).words i).1,Nat.le_trans ((u.Y s).words i).2
    (RootWords.limit_mono (Nat.le_add_left _ _) _)⟩

theorem decode {l} (U : Fin l → SignedWord b) :
    EdgeRead.Decode (t.view g V) U (u.levels s).Z z.code z.cost z.depth := by
  intro w
  exact z.reads (EdgeRead.bank (t.view g V) U)
    (fun v => (t.view g V v).label ((t.view g V v).src w)) (fun v => (v.chart.ok _).1)

noncomputable def scene :=
  EdgeRead.tables (t.view g V) z.sep (fun v => (u.Y s).distinct (t.view g V v))

theorem layout (le : V.length ≤ L) :
    RecordRead.Layout (env u O s j) (z.rate L) (z.height+1) (t.scene z g V) :=
  RecordRead.layout (t.lists g V le) (X:=t.view g V) (fun _ => (u.Y s).edges _)
    z.sep (z.fit t.letters) (t.decode z g V) (fun _ => rfl)

abbrev image (x) := (t.pt x).model t.gen

theorem tests (L : Nat) :
    OrderAttr.Tests (env u O s j) (z.rate L) (OrderAttr.scanDepth z.height K) L
      (fun v => t.image v.x) := by
  intro w le
  let X := t.view (blank u s j) w
  have read := EdgeRead.family (X:=X) (t.lists (blank u s j) w le)
    (fun _ => (u.Y s).edges _) z.sep (z.fit t.letters) (t.decode z (blank u s j) w)
  apply OrderAttr.from_edges (Z:=X) (X:=fun v => t.image v.x) (term_normal G steps s.i).group
    (DyadicCalendar.ceilLog_spec (K^2)).1 (fun v => t.small v.x) (fun _ => rfl) _ read
  intro v
  exact ⟨(O v.x).θ,(O v.x).node.point.map_mul,fun _ => rfl,(O v.x).node.fixed⟩

end Travel

end

section
open SWP.Schedule (Step term term_normal)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.EdgeRead (Exact rank number)
open SWP.LevelNames (reading)
open SWP.RootWords (limit)
open SWP.OrderAttr (Signal)
variable {n b K h R r a L l : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {o : Orbit G steps}

/-! ## Canonical row numbers at a simple level

Fixed words read the same at every valid label. Thus the map out of
each orbit factor is forced on the whole group. The joint separating list
then gives an intrinsic numbering, even if two observation maps differ
off the subgroup being tested.
-/

namespace Zone
variable (v w : Zone u s j o) (z : Decoder u s j)

theorem forced (i x) : v.f i x = w.f i x := by
  obtain ⟨d,short,pin,_⟩ := (u.fixed s).get j (v.f i x)
  have l := pin _ (v.ok i).1
  have r := pin _ (w.ok i).1
  rw [v.law i _ short.1] at l
  rw [w.law i _ short.1,(v.iso i).2 _ _ l] at r
  exact r.symm

theorem agree (i x) (hx : term G steps s.i x) : v.π i x = w.π i x := by
  rw [v.law i x hx,w.law i x hx,v.forced w]

def key (i : Fin o.node.b) :=
  OrbitCodes.stack z.w (u.Y s).a (fun k => z.code (reading G S (v.π i) (u.Y s).Y k))

theorem same_key : v.key z = w.key z := by
  funext i
  have h : reading G S (v.π i) (u.Y s).Y = reading G S (w.π i) (u.Y s).Y :=
    funext fun k => v.agree w i _ ((u.Y s).words k).1
  rw [key,key,h]

theorem exact_key : Exact (v.key z) := by
  intro i k he
  have eq := (u.Y s).agrees v.coords.normal.group v.coords.simple
    (v.coords.onto i) (v.coords.onto k) (fun r => z.sep _ _ (OrbitCodes.stack_iff.mp he r))
  apply v.coords.distinct
  intro x hx
  rw [eq x hx]

noncomputable def row (i : Fin o.node.b) : Fin o.node.b :=
  Classical.choose ((v.exact_key z).onto i)

theorem rank_row (i) : rank (v.key z) (v.row z i) = i.val :=
  Classical.choose_spec ((v.exact_key z).onto i)

theorem row_rank (i) : v.row z (number (v.key z) i) = i :=
  (v.exact_key z).inj _ _ (v.rank_row z _)

theorem bijective : Function.Bijective (v.row z) := by
  refine ⟨?_,fun i => ⟨_,v.row_rank z i⟩⟩
  intro i k he
  apply Fin.ext
  rw [← v.rank_row z i,← v.rank_row z k,he]

theorem same_row (i) : v.row z i = w.row z i := by
  apply (v.exact_key z).inj
  rw [v.rank_row z,v.same_key w z,w.rank_row z]

end Zone

theorem Travel.index (t : Travel O S K h) (z : Decoder u s j) (i : Nat) :
    Signal (env u O s j) (limit K (tableCost p h 0)) (tableDepth p h * sq K)
      (fun v => rank (v.chart.key z) v.origin = i) := by
  have raw := (t.layout z (blank u s j) [] (L:=0) (Nat.le_refl _)).index t.walks.empty i
  have cost := z.cost_table (Nat.zero_le (limit K 0))
  apply ((raw.cost cost).mono (Nat.le_trans (Nat.le_add_right _ _) z.low_table)).congr
  intro v
  let x := t.view (blank u s j) [] v
  change rank (v.chart.key z) (x.src (t.walks.W t.walks.empty)) = i ↔ _
  rw [t.walks.nil,x.src_id]
  rfl

end

section
open SWP.Schedule (Step Model)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.ModelList (Equivalent)
open SWP.RootModels (model Index)
open SWP.RootRequests (Labels)
open SWP.Readout (Iso)
variable {n b K h R r C : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index} {o : Orbit G steps} {lab : Nat → Model → Nat} {M : Index K C O} {D E : Model}

/-! ## Common coordinates for the terminal words and the split rows -/

theorem isomorphism (rel : Equivalent D E) : ∃ f, Iso D.group E.group f := by
  obtain ⟨f,ep⟩ := rel
  refine ⟨f,ep,?_⟩
  intro x y same
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply OrbitBudget.kernel_trivial D.simple.2 (Catalogue.live E.simple) ep
  rw [ep.map_mul,ep.inv,same,E.group.mul_inv]

noncomputable def bridge (rel : Equivalent D E) := Classical.choose (isomorphism rel)

theorem bridge_iso (rel : Equivalent D E) : Iso D.group E.group (bridge rel) :=
  Classical.choose_spec (isomorphism rel)

theorem Zone.model_eq (v : Zone u s j o) (pos : 0 < o.node.b) :
    Equivalent (model o) (s.ms.get j) := ⟨_,(v.iso ⟨0,pos⟩).1⟩

set_option genInjectivity false in
structure Site (u : System p K h R G S steps) (o : Orbit G steps) where
  level : Stage steps
  slot : level.Index
  chart : Zone u level slot o

set_option genInjectivity false in
structure Atlas (u : System p K h R G S steps) (O : Fin r → Orbit G steps) where
  t : Travel O S K h
  rig : Rigid steps
  pos : ∀ x, 0 < (O x).node.b
  site : ∀ x, Site u (O x)
  dec : ∀ (s : Stage steps) (j : s.Index), Decoder u s j

theorem atlas (u : System p K h R G S steps) (t : Travel O S K h) (rig : Rigid steps)
    (fit : Fits steps K) (cat : Catalogue.Ready lab O) : Nonempty (Atlas u O) := by
  have atPoint (x) : Nonempty (Site u (O x)) := by
    obtain ⟨s,j,⟨v⟩⟩ := cover u rig cat x
    exact ⟨⟨s,j,v⟩⟩
  exact ⟨⟨t,rig,fun x => OrbitPoint.positive (cat.valid x),
    fun x => Classical.choice (atPoint x),fun s j => Classical.choice (decoder u fit s j)⟩⟩

abbrev Matched (M : Index K C O) (m : Fin M.size) (s : Stage steps) (j : s.Index) :=
  Equivalent (M.fee m).model (s.ms.get j)

theorem unique_model {m m' : Fin M.size} (l : Matched M m s j) (r : Matched M m' s j) :
    m = m' := by
  apply Classical.byContradiction
  intro ne
  exact M.distinct _ _ ne (l.trans r.symm)

namespace Atlas
variable (a : Atlas u O) (M : Index K C O)

include a in
theorem matched {x} (v : Zone u s j (O x)) : Matched M (M.index x) s j :=
  (M.iso x).symm.trans (v.model_eq (a.pos x))

include a in
theorem unique_slot {m : Fin M.size} {k : s.Index} (l : Matched M m s j)
    (r : Matched M m s k) : j = k :=
  a.rig s j k (l.symm.trans r)

noncomputable abbrev row (x) := (a.site x).chart.row (a.dec _ _)

theorem maps (x i) : ∃ f,
    Iso (RootRequests.group M (M.index x)) (O x).node.T f ∧
    ∀ z, (a.site x).chart.f (a.row x i) (f z) = bridge (a.matched M (a.site x).chart) z := by
  obtain ⟨g,iso,_,right⟩ := reverseIso ((a.site x).chart.iso (a.row x i))
  exact ⟨_, RootTerminal.iso_iso (bridge_iso (a.matched M (a.site x).chart)) iso,fun _ => right _⟩

noncomputable def labels : Labels M :=
  ⟨a.pos,a.t.small,a.row,fun x => (a.site x).chart.bijective _,
    fun x i => Classical.choose (a.maps M x i),fun x i => (Classical.choose_spec (a.maps M x i)).1⟩

theorem here {x} (v : Zone u s j (O x)) :
    ∀ i, (a.labels M).row x i = v.row (a.dec s j) i ∧
      ∀ z, v.f ((a.labels M).row x i) ((a.labels M).map x i z) = bridge (a.matched M v) z := by
  intro i
  have general (w : Site u (O x)) (f : Fin (M.fee (M.index x)).model.size → Fin (O x).node.d)
      (ok : ∀ z, w.chart.f (w.chart.row (a.dec _ _) i) (f z) =
        bridge (a.matched M w.chart) z) :
      w.chart.row (a.dec _ _) i = v.row (a.dec s j) i ∧
      ∀ z, v.f (w.chart.row (a.dec _ _) i) (f z) = bridge (a.matched M v) z := by
    obtain ⟨s',k,w⟩ := w
    have e := Stage.ext (w.level.symm.trans v.level)
    subst s'
    have e := a.unique_slot M (a.matched M w) (a.matched M v)
    subst k
    exact ⟨w.same_row v _ _,fun z => (v.forced w _ _).trans (ok z)⟩
  exact general (a.site x) _ (Classical.choose_spec (a.maps M x i)).2

end Atlas

end

end SWP.RootLevel
