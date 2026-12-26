import SWP.S08OrbitComparisons.Assembly.AtRows

/-! # Temporary point names from the least active row family -/

namespace SWP.TempLabels
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target target_mul frame frame_auto)
open SWP.Boundary (Stops Frame Table Follow Visible)
open SWP.Outer (Auto)
open SWP.CosetReader (Wire)
open SWP.MatrixReader (First)
open SWP.OrbitPull (Node)
variable {a b c d e f h k l m n p q r s t u v C K : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {i j : Fin d} {g z : Fin n} {ι Ω : Type} {I : Ω → ι → Bool}
  {w : PositiveWord c}
variable {H₀ : Fin n → Prop} {A : FinGroup p} {P : FinGroup r} {ψ : Fin n → Fin p}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ} {D : Fin a → Fin o.d} {V : Fin b → Fin a → Fin n}

abbrev Signals (m d b a : Nat) := Fin d → Fin b → Fin a → Fin m

def projected (o : Node G H₀ A ψ P θ) (V : Fin b → Fin a → Fin n) : Signals o.d o.b b a :=
  fun i j z => if ψ (V j z) = A.one then o.T.one else o.π i (V j z)

theorem at_base {j : Fin b} (h : H₀ (V j x)) (i) :
    projected o V i j x = o.π i (V j x) := by
  unfold projected
  by_cases e : ψ (V j x) = A.one
  · rw [ite_eq_left e,Row.visible o h e]
  exact ite_eq_right e

def Live (T : FinGroup m) (z₀ : Fin a) (s : Signals m d b a) (i j) :=
  s i j z₀ ≠ T.one

structure Source (T : FinGroup m) (Y : Fin a → Fin m) (z₀ : Fin a)
    (s : Signals m d b a) : Prop where
  probe : Y z₀ ≠ T.one
  exists_at : ∀ i, ∃ j, Live T z₀ s i j
  unique : ∀ i i' j, Live T z₀ s i j → Live T z₀ s i' j → i = i'
  shape : ∀ i j, Live T z₀ s i j → ∃ γ, Auto T γ ∧ ∀ z, s i j z = γ (Y z)
  absent : ∀ i j, ¬Live T z₀ s i j → ∀ z, s i j z = T.one

theorem source (c : Row.Covers o D V) (nz : D z₀ ≠ o.T.one) :
    Source o.T D z₀ (projected o V) := by
  have only (i j) (h : Live o.T z₀ (projected o V) i j) : Row.Supplies o D (V j) i := by
    rcases c.sound j with q|⟨k,γ,f⟩
    · apply False.elim (h ?_)
      exact ite_eq_left (q _)
    by_cases e : i = k
    · rw [e]; exact ⟨γ,f⟩
    apply False.elim (h ?_)
    rw [at_base (f.member _),f.off _ e]
  refine ⟨nz,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨j,γ,f⟩ := c.all i
    refine ⟨j,?_⟩
    unfold Live
    rw [at_base (f.member _)]
    exact f.detects nz
  · intro i k j a b
    obtain ⟨_,f⟩ := only i j a
    obtain ⟨_,g⟩ := only k j b
    exact f.unique g nz
  · intro i j a
    obtain ⟨γ,f⟩ := only i j a
    exact ⟨γ,f.auto,fun z => (at_base (f.member z) _).trans (f.on z)⟩
  intro i j no z
  rcases c.sound j with q|⟨k,γ,f⟩
  · exact ite_eq_left (q _)
  rw [at_base (f.member _)]
  by_cases e : i = k
  · apply False.elim (no ?_)
    unfold Live
    rw [e,at_base (f.member _)]
    exact f.detects nz
  exact f.off _ e _

section
variable {F : Signals m d b a} {γ δ : Fin m → Fin m}

/-! ## An injective point number and an invertible orientation at each point -/

theorem inverse (a : Auto T γ) :
    ∃ δ, Auto T δ ∧ (∀ z, δ (γ z) = z) ∧ ∀ z, γ (δ z) = z := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun y x => γ x = y) a.onto
  have e (x) : f (γ x) = x := a.inj _ _ (h _)
  refine ⟨f,⟨?_,?_,fun z => ⟨_,e z⟩⟩,e,h⟩
  · intro x y
    apply a.inj
    rw [h,a.mul,h,h]
  intro x y u
  exact (h x).symm.trans ((congrArg γ u).trans (h y))

set_option genInjectivity false in
structure Chart (T : FinGroup m) (Y : Fin a → Fin m) (z₀ : Fin a)
    (F : Signals m d b a) where
  source : Source T Y z₀ F
  name : Fin d → Fin b
  first : ∀ i, First (Live T z₀ F i) (name i)
  encode : Fin d → Fin m → Fin m
  decode : Fin d → Fin m → Fin m
  auto : ∀ i, Auto T (encode i)
  back : ∀ i, Auto T (decode i)
  left : ∀ i z, decode i (encode i z) = z
  right : ∀ i z, encode i (decode i z) = z
  eq : ∀ i z, F i (name i) z = encode i (Y z)

theorem chart (s : Source T Y z₀ F) : Nonempty (Chart T Y z₀ F) := by
  have fst (i) : ∃ j, First (Live T z₀ F i) j := by
    obtain ⟨j,h⟩ := s.exists_at i
    let _ : DecidablePred (Live T z₀ F i) := fun j => by unfold Live; exact inferInstance
    exact MatrixReader.least (P:=Live T z₀ F i) h
  obtain ⟨name,p⟩ := CosetWords.finite_selection (fun i => First (Live T z₀ F i)) fst
  obtain ⟨f,a⟩ := CosetWords.finite_selection (fun i f => Auto T f ∧ ∀ z, F i (name i) z = f (Y z))
    (fun i => s.shape i _ (p i).1)
  obtain ⟨g,b⟩ := CosetWords.finite_selection (fun i g => Auto T g ∧
    (∀ z, g (f i z) = z) ∧ ∀ z, f i (g z) = z) (fun i => inverse (a i).1)
  exact ⟨⟨s,name,p,f,g,fun i => (a i).1,fun i => (b i).1,
    fun i => (b i).2.1,fun i => (b i).2.2,fun i => (a i).2⟩⟩

namespace Chart
variable (C : Chart T Y z₀ F)

theorem inj (e : C.name i = C.name j) : i = j :=
  C.source.unique _ _ _ (C.first i).1 (by rw [e]; exact (C.first j).1)

theorem identified (i j) : C.name i = j ↔ First (Live T z₀ F i) j :=
  ⟨fun e => e ▸ C.first i,fun h => (C.first i).unique h⟩

theorem normalized (i z) : C.decode i (F i (C.name i) z) = Y z := by
  rw [C.eq,C.left]

def point (o : Fin d) (h : Fin b) :=
  Prepare.scan (fun i => decide (C.name i = h)) o (Catalog.points d)

theorem found (o i) : C.point o (C.name i) = i :=
  C.inj (Prepare.scanned (fun j => C.name j = C.name i) o rfl (Catalog.point i))

theorem same_number (o h) : C.name (C.point o h) = h ↔ ∃ i, C.name i = h :=
  ⟨fun e => ⟨_,e⟩,fun ⟨i,e⟩ => by rw [← e,C.found]⟩
end Chart

end

section
variable {F : Signals m d b a} {γ δ : Fin m → Fin m}
open SWP.OrbitAction (Wreath)
open SWP.Support (Action)
open SWP.Boundary (Book)
variable {A₀ : Action G d} {σ : Fin n → Fin d → Fin m → Fin m}

/-! ## Changing coordinates in the wreath action -/

namespace Chart
variable (C : Chart T Y z₀ F)

def renamed (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m) (g i z) :=
  C.decode (A.act g i) (σ g i (C.encode i z))

theorem wreath (a : Wreath G T A₀ σ) : Wreath G T A₀ (C.renamed A₀ σ) := by
  constructor
  · intro g i
    have h := Row.compose (C.back (A₀.act g i)) (Row.compose (a.auto g i) (C.auto i))
    exact h
  · intro i z
    rw [renamed,A₀.one,a.one,C.left]
  intro g h i z
  rw [renamed,A₀.mul,a.mul,renamed,renamed,C.right]

theorem adjustment (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m) (g i z) :
    frame A (C.renamed A σ) g i z =
      C.decode i (frame A σ g i (C.encode (target A g i) z)) := by
  rw [frame,renamed,EdgeRead.target_cancel]
  rfl

theorem build (a : Wreath G T A₀ σ) (d : ∀ i j, Y i = Y j → i = j)
    (inv : ClassicalData.Invariant T Y) :
    Nonempty (Book A₀ (C.renamed A₀ σ) T Y) := Boundary.book (C.wreath a) d inv

def observe (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m) (g i h z) :=
  C.decode i (frame A σ g i (F (target A g i) h z))

theorem active (a : Wreath G T A₀ σ) (g i j) :
    C.observe A₀ σ g i j z₀ ≠ T.one ↔ Live T z₀ F (target A₀ g i) j := by
  have t := Row.compose (C.back i) (frame_auto a g i)
  have e := Row.auto_one t
  constructor
  · intro h eq
    unfold observe at h
    rw [eq] at h
    exact h e
  intro h eq
  exact h (t.inj _ _ (eq.trans e.symm))

theorem reading (book : Book A₀ (C.renamed A₀ σ) T Y) (g i z) :
    C.observe A₀ σ g i (C.name (target A₀ g i)) z = Y (book.row g i z) := by
  rw [observe,C.eq,(book.valid _).value,C.adjustment]

end Chart

end

section
variable {F : Signals m d b a} {γ δ : Fin m → Fin m}
open SWP.OrbitAction (Wreath)
open SWP.Support (Action)
open SWP.Boundary (Book)
variable {A₀ : Action G d} {σ : Fin n → Fin d → Fin m → Fin m}

/-! ## Permutations on the numbered families with unused numbers fixed -/

def real (C : Chart T Y z₀ F) (origin h) := C.name (C.point origin h) = h

def widen (C : Chart T Y z₀ F) (origin : Fin d) (D : Boundary.Table d a) : Boundary.Table b a where
  toPoint j := if C.name (C.point origin j) = j then C.name (D.toPoint (C.point origin j)) else j
  turn j x := if C.name (C.point origin j) = j then D.turn (C.point origin j) x else x

theorem at_name (C : Chart T Y z₀ F) (origin : Fin d) (D : Boundary.Table d a) (i) :
    (widen C origin D).toPoint (C.name i) = C.name (D.toPoint i) := by
  dsimp only [widen]
  rw [C.found,ite_eq_left rfl]

theorem label_at (C : Chart T Y z₀ F) (origin : Fin d) (D : Boundary.Table d a) (i x) :
    (widen C origin D).turn (C.name i) x = D.turn i x := by
  dsimp only [widen]
  rw [C.found,ite_eq_left rfl]

theorem dummy (C : Chart T Y z₀ F) (origin : Fin d) (D : Boundary.Table d a) (j)
    (h : ¬ real C origin j) :
    (widen C origin D).toPoint j = j ∧ ∀ x, (widen C origin D).turn j x = x :=
  ⟨ite_eq_right h,fun _ => ite_eq_right h⟩

theorem alternatives (C : Chart T Y z₀ F) (origin : Fin d) (j) :
    (∃ i, C.name i = j) ∨ ¬ real C origin j := by
  by_cases e : C.name (C.point origin j) = j
  · exact .inl ⟨_,e⟩
  exact .inr e

theorem back (C : Chart T Y z₀ F) (origin : Fin d) {D E : Boundary.Table d a}
    (h : Boundary.Back D E) : Boundary.Back (widen C origin D) (widen C origin E) := by
  constructor
  · intro j
    rcases alternatives C origin j with ⟨i,rfl⟩|e
    · rw [at_name,at_name,h.1]
    rw [(dummy _ _ _ _ e).1,(dummy _ _ _ _ e).1]
  intro j x
  rcases alternatives C origin j with ⟨i,rfl⟩|e
  · rw [at_name,label_at,label_at,h.2]
  rw [(dummy _ _ _ _ e).1,(dummy _ _ _ _ e).2,(dummy _ _ _ _ e).2]

def showFrame (C : Chart T Y z₀ F) (v : Frame d a) : Frame b a :=
  ⟨C.name v.point,v.turn,v.inj,v.onto⟩

theorem follows (C : Chart T Y z₀ F) (origin : Fin d) {D : Boundary.Table d a} {v v' : Frame d a}
    (h : Follow D v v') : Follow (widen C origin D) (showFrame C v) (showFrame C v') := by
  unfold Follow
  dsimp only [showFrame]
  exact ⟨by rw [at_name,h.1],fun _ => by rw [label_at,h.2]⟩

end

section
variable {F : Signals m d b a} {γ δ : Fin m → Fin m}
open SWP.OrbitAction (Wreath)
open SWP.Support (Action)
open SWP.Boundary (Book)
variable {A₀ : Action G d} {σ : Fin n → Fin d → Fin m → Fin m}

/-! ## Changing the names in a row tour, including unused names -/

set_option genInjectivity false in
structure World (b c : Nat) (T : FinGroup m) (Y : Fin a → Fin m) (z₀ : Fin a) where
  d : Nat
  n : Nat
  G : FinGroup n
  act : Action G d
  spin : Fin n → Fin d → Fin m → Fin m
  wr : Wreath G T act spin
  signals : Signals m d b a
  chart : Chart T Y z₀ signals
  book : Book act (chart.renamed act spin) T Y
  origin : Fin d
  base : Fin n
  letter : Fin c → Fin n

namespace World
variable (X : World b c T Y z₀)

def edge (l) := X.G.mul X.base (X.letter l)

def table (g : Fin X.n) := widen X.chart X.origin (X.book.table g)

def walk (p : PositiveWord c) := evalPositive X.G X.edge p

def view (p) := showFrame X.chart (X.book.view (X.walk p) X.origin)

def visit (p) := target X.act (X.walk p) X.origin

def see (p h z) := X.chart.observe X.act X.spin (X.walk p) X.origin h z

def used (i) := real X.chart X.origin i

def reaches := ∀ j, Transport.Reach (EdgeRead.arrows X.act X.edge) X.origin j

theorem inverse (g) : Boundary.Inverse (X.table g) (X.table (X.G.inv g)) :=
  ⟨back _ _ (X.book.inverse g).1,back _ _ (X.book.inverse g).2⟩

theorem step (s : Stops w) (i) :
    Follow (X.table (X.edge (s.label i))) (X.view (s.left i))
      (X.view (s.left i ++ [s.label i])) := by
  unfold table view walk
  rw [word_eval_append,show evalPositive X.G X.edge [s.label i] = X.edge (s.label i)
    from X.G.mul_one _]
  exact follows _ _ (X.book.follow _ _ _)

theorem cover (s : Stops w) (p : Transport.Universal K w) (le : X.d ≤ K)
    (r : X.reaches) (i x) (e : X.used i) :
    ∃ t, s.label t = x ∧ (X.view (s.left t)).point = i := by
  obtain ⟨u,h,f⟩ := s.cover p le (r (X.chart.point X.origin i)) x
  exact ⟨u,h,(congrArg X.chart.name f).trans e⟩

theorem real_visit (p) : X.used (X.view p).point :=
  (X.chart.same_number _ _).mpr ⟨_,rfl⟩

theorem point_mul (g z i) :
    (Boundary.compose (X.table g) (X.table z)).toPoint i =
      (X.table (X.G.mul g z)).toPoint i := by
  unfold table
  dsimp only [Boundary.compose]
  rcases alternatives X.chart X.origin i with ⟨j,rfl⟩|h
  · rw [at_name,at_name,at_name]
    exact congrArg X.chart.name (target_mul _ _ _ _).symm
  rw [(dummy _ _ _ _ h).1,(dummy _ _ _ _ h).1,(dummy _ _ _ _ h).1]

theorem turn_mul (g z i x) :
    (Boundary.compose (X.table g) (X.table z)).turn i x =
      (X.table (X.G.mul g z)).turn i x := by
  unfold table
  dsimp only [Boundary.compose]
  rcases alternatives X.chart X.origin i with ⟨j,rfl⟩|h
  · rw [at_name,label_at,label_at,label_at]
    exact (X.book.turn _ _ _ _).symm
  rw [(dummy _ _ _ _ h).1,(dummy _ _ _ _ h).2,(dummy _ _ _ _ h).2,(dummy _ _ _ _ h).2]

end World

end

section
variable {F : Signals m d b a} {γ δ : Fin m → Fin m}
open SWP.OrbitAction (Wreath)
open SWP.Support (Action)
open SWP.Boundary (Book)
variable {A₀ : Action G d} {σ : Fin n → Fin d → Fin m → Fin m}
variable {X : Ω → World b c T Y z₀}
open SWP.TwoEnds (Prefix)

/-! ## Finding the first signal and reading the change of labels -/

def Inputs (I : Ω → ι → Bool) (h : Nat) (X : Ω → World b c T Y z₀) (w) :=
  ∀ p, Prefix p w → ∀ j z y, Wire I h (fun ω => (X ω).see p j z = Y y)

def visibility (h k : Nat) := MatrixReader.selectDepth (h+1) k

theorem Inputs.visible (r : Inputs I h X w) (unit : Y x = T.one)
    (fit : b ≤ 2^k) {p} (e : Prefix p w) :
    Visible I (visibility h k) (fun ω => (X ω).view p) := by
  let acts (ω : Ω) := Live T z₀ (X ω).signals ((X ω).visit p)
  have v (j) : Wire I (h+1) (fun ω => acts ω j) := by
    apply (r p e j z₀ x).neg.congr
    intro ω
    rw [unit]
    exact (X ω).chart.active (X ω).wr _ _ _
  have seen (ω) := (X ω).chart.first ((X ω).visit p)
  constructor
  · intro j
    apply ((MatrixReader.first_wire fit v j).mono (Nat.le_trans
      (Nat.le_succ _) (Nat.le_add_right _ _))).congr
    intro ω
    exact ((X ω).chart.identified _ _).symm
  intro z y
  have u := ClassicalReader.select_bit (p:=acts)
    (z:=fun ω j => (X ω).see p j z = Y y) fit seen v
    (fun j => (r p e j z y).mono (Nat.le_succ _))
  apply u.congr
  intro ω
  have eq := (X ω).chart.reading (X ω).book ((X ω).walk p) (X ω).origin z
  exact ⟨fun t => (X ω).book.distinct _ _ (eq.symm.trans t),
    fun t => eq.trans (congrArg Y t)⟩

theorem left (s : Stops w) (i) : Prefix (s.left i) w := by
  obtain ⟨u,e⟩ := s.actual i
  exact ⟨_,e⟩

theorem right (s : Stops w) (i) : Prefix (s.left i ++ [s.label i]) w := by
  obtain ⟨u,e⟩ := s.actual i
  exact ⟨u,by rw [Transport.assoc]; exact e⟩

end

end SWP.TempLabels
