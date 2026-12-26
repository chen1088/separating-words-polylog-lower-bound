import SWP.S08OrbitComparisons.Assembly.TempLabels

/-! # Recognizing an inner action on the probe list -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World Model Tables)
open SWP.EdgeRead (target frame frame_auto)
open SWP.LocalActions (ActsBy)
open SWP.Outer (Auto)
open SWP.CosetReader (Wire Value)
variable {a b c d e f h k l m n p q r t u v B C : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {ι Ω : Type} {I : Ω → ι → Bool} {X : Ω → World b c T Y z₀}
  {γ δ : Fin m → Fin m} {P₀ P₁ : Ω → Prop} {V : World b c T Y z₀} {i j : Fin V.d} {g : Fin V.n}
  {z : Fin m} {D : Fin r → Fin c}

theorem ext (data : Mixed.Data T Y C) (p : Auto T γ) (q : Auto T δ)
    (h : ∀ j, γ (Y j) = δ (Y j)) (x) : γ x = δ x := by
  obtain ⟨w,le,rfl⟩ := data.spell x
  clear le
  induction w with
  | nil => exact (Row.auto_one p).trans (Row.auto_one q).symm
  | cons j w ih => rw [evalPositive,p.mul,q.mul,h,ih]

theorem faithful (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    {x y} (h : ∀ j, conjugate T x (Y j) = conjugate T y (Y j)) : x = y := by
  have a := ext data (ClassicalData.inner_auto T x) (ClassicalData.inner_auto T y) h
  by_cases e : x = y
  · exact e
  obtain ⟨j,f⟩ := Mixed.separate simple e
  exact (f (a j)).elim

def test (V : World b c T Y z₀) (g i) (z : Fin m) :=
  (V.table g).toPoint i = i ∧
    ∀ x, Y ((V.table g).turn i x) = conjugate T z (Y x)

theorem fixed (V : World b c T Y z₀) (i g) :
    (V.table g).toPoint (V.chart.name i) = V.chart.name i ↔ V.act.act g i = i := by
  rw [World.table,TempLabels.at_name]
  change V.chart.name (target V.act g i) = V.chart.name i ↔ _
  have e := EdgeRead.target_cancel V.act g i
  constructor
  · intro h
    rw [V.chart.inj h] at e
    exact e
  intro h
  exact congrArg _ (V.act.inj _ _ _ (e.trans h.symm))

theorem turn (V : World b c T Y z₀) (i g x) :
    Y ((V.table g).turn (V.chart.name i) x) =
    frame V.act (V.chart.renamed V.act V.spin) g i (Y x) := by
  rw [World.table,TempLabels.label_at]
  exact (V.book.valid g).value i x

theorem change (V : World b c T Y z₀) (i g x)
    (h : V.act.act g i = i) :
    Y ((V.table g).turn (V.chart.name i) x) =
      V.chart.decode i (V.spin g i (V.chart.encode i (Y x))) := by
  have t := V.act.inj _ _ _ ((EdgeRead.target_cancel V.act g i).trans h.symm)
  rw [turn V i g x,frame,t,TempLabels.Chart.renamed,h]

theorem observes (p : ActsBy V.act V.spin T i g z) :
    test V g (V.chart.name i) (V.chart.decode i z) := by
  refine ⟨(fixed V _ _).mpr p.1,fun x => ?_⟩
  have f : KernelTests.Hom T T (V.chart.decode i) := (V.chart.back i).mul
  rw [change _ _ _ _ p.1,p.2,f.conj,V.chart.left]

theorem recognized (data : Mixed.Data T Y C)
    (p : test V g (V.chart.name i) (V.chart.decode i z)) :
    ActsBy V.act V.spin T i g z := by
  have h := (fixed V i g).mp p.1
  refine ⟨h,?_⟩
  have f : KernelTests.Hom T T (V.chart.decode i) := (V.chart.back i).mul
  have e (x) : V.spin g i (V.chart.encode i (Y x)) =
      conjugate T z (V.chart.encode i (Y x)) := by
    apply (V.chart.back i).inj
    rw [← change V i g x h,p.2,f.conj,V.chart.left]
  have a := ext data (Row.compose (V.wr.auto g i) (V.chart.auto i))
    (Row.compose (ClassicalData.inner_auto T z) (V.chart.auto i)) e
  intro x
  have r := a (V.chart.decode i x)
  rw [V.chart.right] at r
  exact r

section

/-! ## Canonical names are determined by the words acting trivially at a point -/

def byWord (V : World b c T Y z₀) (D : Fin r → Fin c) (i : Fin V.d) (t) (z : Fin a) :=
  ActsBy V.act V.spin T i (V.letter (D t)) (Y z)

/- Only the canonical indices carry across instances. Point sets and
    temporary names can differ even for two coordinates of one model. -/
set_option genInjectivity false in
structure Directory (X : Ω → World b c T Y z₀) (D : Fin r → Fin c) (B : Nat) where
  rank : ∀ ω, Fin (X ω).d → Fin B
  distinct : ∀ ω i j, rank ω i = rank ω j → i = j
  raw : ∀ ω, Triples.Raw (X ω).act (X ω).spin (fun t => (X ω).letter (D t)) T Y

namespace Directory
variable (A : Directory X D B)

def present (ω u) := ∃ i, A.rank ω i = u

def reports (ω u t z) := ∃ i, A.rank ω i = u ∧ byWord (X ω) D i t z

theorem correct (ω i t z) :
    A.reports ω (A.rank ω i) t z ↔ byWord (X ω) D i t z := by
  constructor
  · rintro ⟨j,e,h⟩
    rw [← A.distinct ω j i e]
    exact h
  exact fun h => ⟨_,rfl,h⟩

theorem has (ω i z) : ∃ t, A.reports ω (A.rank ω i) t z := by
  obtain ⟨t,f,p,_⟩ := A.raw ω i i z
  exact ⟨t,i,rfl,f,p⟩

theorem separates (simple : SimpleQuotients.NonabelianSimple T) (unit : Y x = T.one)
    (ω i j) (ne : i ≠ j) :
    ∃ t, A.reports ω (A.rank ω j) t x ∧ ¬ A.reports ω (A.rank ω i) t x := by
  obtain ⟨t,f,p,u⟩ := A.raw ω i j z₀
  have a : byWord (X ω) D i t z₀ := ⟨f,p⟩
  obtain ⟨g,h⟩ := u ne
  refine ⟨t,⟨j,rfl,g,fun z => ?_⟩,?_⟩
  · rw [unit,conjugate_one]; exact h _
  intro b
  exact (X ω).chart.source.probe
    ((LocalActions.ActsBy.unique simple a ((A.correct _ _ _ _).mp b)).trans unit)

def agrees (ω i u x) :=
  A.present ω u ∧ ∀ t, (A.reports ω u t x ↔
    test (X ω) ((X ω).letter (D t)) ((X ω).chart.name i) T.one)

theorem mark (d : Model T Y C v k) (unit : Y x = T.one) (ω i t) :
    A.reports ω (A.rank ω i) t x ↔
    test (X ω) ((X ω).letter (D t)) ((X ω).chart.name i) T.one := by
  apply Iff.trans (A.correct _ _ _ _)
  have e : (X ω).chart.decode i (Y x) = T.one := by
    rw [unit,Row.auto_one ((X ω).chart.back _)]
  rw [← e]
  exact ⟨observes,recognized d.data⟩

theorem identifies (d : Model T Y C v k) (unit : Y x = T.one) (ω i u) :
    A.agrees ω i u x ↔ A.rank ω i = u := by
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    by_cases eq : i = j
    · rw [eq]
    obtain ⟨t,on,off⟩ := A.separates d.simple unit ω i j eq
    exact (off ((A.mark d unit ω i t).mpr ((h t).mp on))).elim
  rintro rfl
  exact ⟨⟨_,rfl⟩,A.mark d unit ω i⟩

theorem label (d : Model T Y C v k) (ω i z y) :
    (X ω).chart.decode i (Y z) = Y y ↔ ∃ t, A.reports ω (A.rank ω i) t z ∧
      test (X ω) ((X ω).letter (D t)) ((X ω).chart.name i) (Y y) := by
  constructor
  · intro e
    obtain ⟨t,h⟩ := A.has ω i z
    exact ⟨t,h,e ▸ observes ((A.correct _ _ _ _).mp h)⟩
  rintro ⟨t,h,e⟩
  have p := observes ((A.correct _ _ _ _).mp h)
  exact faithful d.simple d.data (fun j => (p.2 j).symm.trans (e.2 j))

end Directory

end

section
variable {A : Directory X D B} {site : ∀ ω, Fin (X ω).d} {F : Ω → Fin b}

/-! ## Selecting known table entries and comparing record bits -/

def hop (h k : Nat) := h+1+k

theorem up (h k) : h ≤ hop h k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)

theorem select {f : Ω → Fin d} {p : Fin d → Ω → Prop}
    (size : d ≤ 2^k) (atIndex : Value I h f) (choices : ∀ i, Wire I h (p i)) :
    Wire I (hop h k) (fun ω => p (f ω) ω) := by
  apply (CosetReader.any (F:=fun i ω => f ω = i ∧ p i ω) size
    (fun i => (atIndex i).both (choices i))).congr
  intro ω
  exact ⟨fun ⟨_,e,r⟩ => by rw [e]; exact r,fun a => ⟨_,rfl,a⟩⟩

theorem split_wire (p : Wire I h P₀) (ω) : P₀ ω ∨ ¬P₀ ω := by
  obtain ⟨w,_,e⟩ := p
  exact (ClassicalReader.truth w (I ω)).elim (fun t => .inl ((e ω).mp t))
    (fun n => .inr (fun t => n ((e ω).mpr t)))

theorem agree (p : Wire I h P₀) (q : Wire I h P₁) :
    Wire I (h+1+1+1) (fun ω => P₀ ω ↔ P₁ ω) := by
  apply (((p.both q).mono (Nat.le_succ _)).either (p.neg.both q.neg)).congr
  intro ω
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨fun _ => b,fun _ => a⟩
    exact ⟨fun x => (a x).elim,fun y => (b y).elim⟩
  intro e
  rcases split_wire p ω with a|a
  · exact .inl ⟨a,e.mp a⟩
  exact .inr ⟨a,fun t => a (e.mpr t)⟩

theorem test_bit (model : Model T Y C v k) (tables : Tables I h X) (l i z) :
    Wire I (h+k+1) (fun ω => test (X ω) ((X ω).letter l) i (Y z)) := by
  have same (x) : Wire I h (fun ω =>
      Y (((X ω).table ((X ω).letter l)).turn i x) = conjugate T (Y z) (Y x)) := by
    obtain ⟨y,e⟩ := model.data.normal (Y z) x
    exact ((tables.forward l).turn i x y).congr
      (fun ω => ⟨fun t => (congrArg Y t).trans e,fun t => model.data.distinct _ _ (t.trans e.symm)⟩)
  exact (((tables.forward l).point i i).mono (Nat.le_add_right _ _)).both
    (CosetReader.all model.small same)

def names (X : Ω → World b c T Y z₀) (site : ∀ ω, Fin (X ω).d) (ω) :=
  (X ω).chart.name (site ω)

def inspect (h k : Nat) := hop (h+k+1) k

theorem inspect_ge (h k) : h ≤ inspect h k :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) (up _ _)

theorem inspect_site (model : Model T Y C v k) (tables : Tables I h X) (fit : b ≤ 2^k)
    (atSite : Value I h (names X site)) (l z) :
    Wire I (inspect h k) (fun ω => test (X ω) ((X ω).letter l) (names X site ω) (Y z)) :=
  select (p:=fun i ω => test (X ω) ((X ω).letter l) i (Y z))
    fit (atSite.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
      (fun i => test_bit model tables l i z)

/-! ## Logarithmic-depth recovery of the canonical index and inverse probe change -/

structure Seen (I : Ω → ι → Bool) (h k : Nat) (A : Directory X D B)
    (site : ∀ ω, Fin (X ω).d) : Prop where
  tables : Tables I h X
  fit : b ≤ 2^k
  size : B ≤ 2^k
  raw : r ≤ 2^k
  point : Value I h (names X site)
  present : ∀ i, Wire I h (fun ω => A.present ω i)
  reports : ∀ i t z, Wire I h (fun ω => A.reports ω i t z)

def rankDepth (h k : Nat) := inspect h k + 1 + 1 + 1 + k + 1

theorem rank_le (h k) : inspect h k ≤ rankDepth h k := by
  unfold rankDepth
  repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)

theorem rank_ge (h k) : h ≤ rankDepth h k := Nat.le_trans (inspect_ge h k) (rank_le h k)

theorem Seen.rank (p : Seen I h k A site) (m : Model T Y C v k) :
    Value I (rankDepth h k) (fun ω => A.rank ω (site ω)) := by
  obtain ⟨x,e⟩ := m.data.unit
  intro u
  have checks (t) := inspect_site m p.tables p.fit p.point (D t) x
  have tests := CosetReader.all (F:=fun t ω =>
    A.reports ω u t x ↔ test (X ω) ((X ω).letter (D t)) (names X site ω) (Y x))
    p.raw (fun t => agree ((p.reports u t x).mono (inspect_ge h k)) (checks t))
  have le : h ≤ inspect h k + 1 + 1 + 1 + k := by
    apply Nat.le_trans (inspect_ge _ k)
    repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply (((p.present u).mono le).both tests).congr
  intro ω
  rw [e]
  exact A.identifies m e ω (site ω) u

def labelDepth (h k) := hop (hop (rankDepth h k) k) k

theorem label_ge (h k) : rankDepth h k ≤ labelDepth h k :=
  Nat.le_trans (up _ k) (up _ k)

theorem Seen.change (p : Seen I h k A site) (m : Model T Y C v k) (z y) :
    Wire I (labelDepth h k)
      (fun ω => (X ω).chart.decode (site ω) (Y z) = Y y) := by
  have read (t) := select (p:=fun i ω => A.reports ω i t z)
    p.size (p.rank m) (fun i => (p.reports i t z).mono (rank_ge h k))
  have test (t) := (inspect_site m p.tables p.fit p.point (D t) y).mono
    (Nat.le_trans (rank_le h k) (up _ k))
  have a := CosetReader.any (F:=fun t ω => A.reports ω (A.rank ω (site ω)) t z ∧
      OneSplit.test (X ω) ((X ω).letter (D t)) (names X site ω) (Y y))
    p.raw (fun t => (read t).both (test t))
  exact a.congr (fun ω => (A.label m ω (site ω) z y).symm)

theorem guess (X : Ω → World b c T Y z₀) (site : ∀ ω, Fin (X ω).d) (m : Model T Y C v k) (z) :
    ∀ ω, ∃ y, (X ω).chart.decode (site ω) (Y z) = Y y := by
  intro ω
  obtain ⟨y,e⟩ := m.stable _ ((X ω).chart.back (site ω)) z
  exact ⟨y,e.symm⟩

/-! ## Moving probes through the inverse header and the reference header -/

def inv (V : World b c T Y z₀) (l : Fin c) := V.G.inv (V.letter l)

def whereAt (V : World b c T Y z₀) (l : Fin c) := target V.act (inv V l) V.origin

def diff (V : World b c T Y z₀) (l o : Fin c) :=
  V.G.mul (inv V l) (V.letter o)

def send (V : World b c T Y z₀) (l : Fin c) (z) :=
  V.chart.decode V.origin (frame V.act V.spin (inv V l) V.origin z)

theorem send_auto (V : World b c T Y z₀) (l) : Auto T (send V l) :=
  by
    have a := Row.compose (V.chart.back V.origin) (frame_auto V.wr (inv V l) V.origin)
    exact a

theorem sent (V : World b c T Y z₀) (l x y)
    (h : V.chart.decode (whereAt V l) (Y x) = Y y) :
    send V l (Y x) = Y ((V.table (inv V l)).turn (V.chart.name V.origin) y) := by
  rw [turn V,V.chart.adjustment,← h]
  unfold send whereAt
  rw [V.chart.right]

def destination (X : Ω → World b c T Y z₀) (l ω) := whereAt (X ω) l

theorem arrive (tables : Tables I h X) (fit : b ≤ 2^k) (l) :
    Value I (hop h k) (names X (destination X l)) := by
  intro u
  have step := select (p:=fun i ω => ((X ω).table (inv (X ω) l)).toPoint i = u)
    (f:=TempLabels.named X) fit tables.origin (fun i => (tables.backward l).point i u)
  apply step.congr
  intro ω
  rw [TempLabels.named,World.table,TempLabels.at_name]
  exact Iff.rfl

theorem transported (tables : Tables I h X) (fit : b ≤ 2^k) (l x) :
    Value I (hop h k) (fun ω =>
      ((X ω).table (inv (X ω) l)).turn (TempLabels.named X ω) x) :=
  fun y => select (p:=fun i ω => ((X ω).table (inv (X ω) l)).turn i x = y)
    (f:=TempLabels.named X) fit tables.origin (fun i => (tables.backward l).turn i x y)

def innerDepth (h k) := hop (hop (hop h k) k) k

theorem inner_map (tables : Tables I h X) (fit : b ≤ 2^k) (few : a ≤ 2^k)
    (l o x) : Value I (innerDepth h k) (fun ω =>
      ((X ω).table (diff (X ω) l o)).turn (TempLabels.named X ω) x) := by
  have d := (tables.backward l).compose (tables.forward o) fit few
  have v := d.same (E:=fun ω => (X ω).table (diff (X ω) l o))
    (fun ω => (X ω).point_mul _ _) (fun ω => (X ω).turn_mul _ _)
  intro y
  exact select (p:=fun i ω => ((X ω).table (diff (X ω) l o)).turn i x = y)
    (f:=TempLabels.named X) fit
    (fun i => ((tables.origin i).mono (up _ k)).mono (up _ k))
    (fun i => v.turn i x y)

theorem inner_bit (model : Model T Y C v k) (tables : Tables I h X) (fit : b ≤ 2^k)
    {l o} {f : Ω → Fin m}
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin (diff (X ω) l o) (f ω))
    (x y) : Wire I (innerDepth h k) (fun ω =>
      conjugate T ((X ω).chart.decode (X ω).origin (f ω)) (Y x) = Y y) := by
  apply (inner_map tables fit model.small l o x y).congr
  intro ω
  have t := (observes (V:=X ω) (acts ω)).2 x
  exact ⟨fun e => t.symm.trans (congrArg Y e),
    fun e => model.data.distinct _ _ (t.trans e)⟩

end

section
variable {A : Directory X D B} {site : ∀ ω, Fin (X ω).d} {F : Ω → Fin b}
variable {χ : Ω → Fin B → Fin p → Fin a}

/-! ## Reading the spelling at the destination of the inverse header -/

structure Data (I : Ω → ι → Bool) (h k : Nat) (A : Directory X D B) : Prop where
  tables : Tables I h X
  fit : b ≤ 2^k
  size : B ≤ 2^k
  raw : r ≤ 2^k
  present : ∀ i, Wire I h (fun ω => A.present ω i)
  reports : ∀ i t z, Wire I h (fun ω => A.reports ω i t z)

theorem lift (v : Tables I h X) (e : h ≤ t) : Tables I t X :=
  ⟨fun i => (v.origin i).mono e,fun i => (v.used i).mono e,
    fun i => (v.forward i).mono e,fun i => (v.backward i).mono e⟩

theorem Data.seen (p : Data I h k A) (l) : Seen I (hop h k) k A (destination X l) :=
  ⟨lift p.tables (up _ _),p.fit,p.size,p.raw,arrive p.tables p.fit l,
    fun i => (p.present i).mono (up _ _),fun i t z => (p.reports i t z).mono (up _ _)⟩

structure Probe (_T : FinGroup m) (Y : Fin a → Fin m) (I : Ω → ι → Bool)
    (h : Nat) (f : Ω → Fin m) : Prop where
  range : ∀ ω, ∃ j, f ω = Y j
  wire : ∀ j, Wire I h (fun ω => f ω = Y j)

def fromDepth (h k) := hop (labelDepth (hop h k) k) k

theorem Data.sent (p : Data I h k A) (m : Model T Y C v k) (l z) :
    Probe T Y I (fromDepth h k) (fun ω => send (X ω) l (Y z)) := by
  have le : hop h k ≤ labelDepth (hop h k) k :=
    Nat.le_trans (rank_ge _ _) (label_ge _ _)
  constructor
  · intro ω
    obtain ⟨j,e⟩ := m.stable _ (send_auto (X ω) l) z
    exact ⟨_,e.symm⟩
  intro t
  have a := CosetReader.any (F:=fun y ω =>
      (X ω).chart.decode (whereAt (X ω) l) (Y z) = Y y ∧
      ((X ω).table (inv (X ω) l)).turn (TempLabels.named X ω) y = t)
    m.small (fun y => ((p.seen l).change m z y).both
      ((transported p.tables p.fit l y t).mono le))
  apply a.congr
  intro ω
  constructor
  · rintro ⟨y,e,d⟩
    exact (OneSplit.sent (X ω) l _ _ e).trans (congrArg Y d)
  intro u
  obtain ⟨y,e⟩ := guess X (destination X l) m z ω
  exact ⟨y,e,m.data.distinct _ _ ((OneSplit.sent (X ω) l _ _ e).symm.trans u)⟩

def digit (A : Directory X D B) (χ : Ω → Fin B → Fin p → Fin a)
    (l ω t) := χ ω (A.rank ω (whereAt (X ω) l)) t

def digitDepth (h k) := hop (fromDepth h k) k

theorem Data.digit (p : Data I h k A) (m : Model T Y C v k) (l)
    (given : ∀ i t, Value I h (fun ω => χ ω i t)) (t) :
    Probe T Y I (digitDepth h k) (fun ω => send (X ω) l (Y (OneSplit.digit A χ l ω t))) := by
  have a : h ≤ rankDepth (hop h k) k := Nat.le_trans (up _ k) (rank_ge _ _)
  have val : Value I (fromDepth h k) (fun ω => OneSplit.digit A χ l ω t) := by
    intro j
    apply select (p:=fun i ω => χ ω i t = j) p.size
      (((p.seen l).rank m).mono (label_ge _ _))
    exact fun i => (given i t j).mono (Nat.le_trans a (label_ge _ _))
  exact ⟨fun ω => (p.sent m l _).range ω,fun j =>
    select (p:=fun i ω => send (X ω) l (Y i) = Y j) m.small val
      (fun i => (p.sent m l i).wire j)⟩

end

end SWP.OneSplit
