import SWP.S08OrbitComparisons.Assembly.TempLabelsTour

/-! # Building equality tests by signed lookup in the candidate labels -/

namespace SWP.TempLabels
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target target_one frame)
open SWP.Boundary (Known)
open SWP.Outer (Auto)
open SWP.CosetReader (Wire)
open SWP.MatrixReader (First firstDepth)
open SWP.OrbitPull (Node)
variable {a b c d e f h k l m n p q r s t u v C K L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {i j : Fin d} {g z : Fin n} {ι Ω : Type} {I : Ω → ι → Bool}
  {w : PositiveWord c}
variable {H₀ : Fin n → Prop} {A : FinGroup p} {P : FinGroup r} {ψ : Fin n → Fin p}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ} {D : Fin a → Fin o.d}
variable {γ : Fin m → Fin m}
variable {X : Ω → World b c T Y z₀}
open SWP.TwoEnds (Prefix)
open SWP.CosetWords (eval_append)
open SWP.Mixed (Ore)
open SWP.SimultaneousLinear (ClassWidth)
variable {S : Ω → Fin q → Fin m} {ok P₀ : Ω → Prop} {D₀ : Fin a → SignedWord q} {w₀ : SignedWord q}
  {U : Fin q → Fin m}

section

def bits (Y : Fin a → Fin m) (S : Ω → Fin q → Fin m) (ω : Ω) (i : Fin q × Fin a) :=
  decide (S ω i.1 = Y i.2)

theorem bit (Y : Fin a → Fin m) (S : Ω → Fin q → Fin m) (i z) :
    Wire (bits Y S) 0 (fun ω => S ω i = Y z) := by
  apply (Wire.bit _ (i,z)).congr
  intro ω
  exact ⟨of_decide_eq_true,decide_eq_true⟩

def lookup (C v k : Nat) := TwoEnds.lookupCost C v k * fee 1 1

structure Model (T : FinGroup m) (Y : Fin a → Fin m) (C v k : Nat) : Prop where
  simple : SimpleQuotients.NonabelianSimple T
  data : Mixed.Data T Y C
  ore : Ore T
  width : ClassWidth v
  small : a ≤ 2^k
  stable : ClassicalData.Invariant T Y

structure Basis (T : FinGroup m) (Y : Fin a → Fin m) (S : Ω → Fin q → Fin m)
    (ok : Ω → Prop) (idx : Fin a → Fin q) : Prop where
  fixed : ∀ ω, ok ω → ∀ i, S ω (idx i) = Y i
  range : ∀ ω, ok ω → ∀ t, ∃ y, Y y = S ω t

variable {idx : Fin a → Fin q}

theorem Basis.raw (p : Basis T Y S ok idx) (d : Model T Y C v k) :
    Raw T S ok (bits Y S) (lookup C v k) := by
  rintro ⟨t,y⟩ z
  obtain ⟨r,b,e,h⟩ := TwoEnds.lookup d.simple d.data d.ore d.width d.small y z
  let D (i) := atom (idx i)
  refine ⟨useReader D (atom t) r,cost (L:=1) (M:=1) (fun _ => Nat.le_refl _)
    (Nat.le_refl _) b,?_⟩
  intro ω good
  have a (i) : evalWord T (S ω) (D i) = Y i := (eval_atom _ _ _).trans (p.fixed ω good i)
  rw [run _ _ a,eval_atom]
  constructor
  · intro on
    rw [show S ω t = Y y from of_decide_eq_true on]
    exact e
  intro off
  obtain ⟨i,f⟩ := p.range ω good t
  rw [← f]
  exact h i (fun u => off (decide_eq_true (f.symm.trans u)))

theorem Basis.compile (p : Basis T Y S ok idx) (d : Model T Y C v k)
    (r : Wire (bits Y S) h P₀) : Mask T S ok (16^h*lookup C v k) P₀ := by
  have raw := p.raw d
  apply wire_gate raw d.ore _ r
  intro z
  obtain ⟨i,_⟩ := d.data.unit
  obtain ⟨w,l,t⟩ := raw (idx i,i) z
  exact ⟨w,l,fun ω a => (t ω a).1 (decide_eq_true (p.fixed _ a _))⟩

end

section
variable {J : Fin b → Fin a → Fin q} {j₀ : Fin b}

/-! ## Actual, normalized and candidate probe alphabets -/

theorem auto_inv (f : Auto T γ) (x) : γ (T.inv x) = T.inv (γ x) := by
  apply cancel_left T (x:=γ x)
  rw [← f.mul,T.mul_inv,Row.auto_one f,T.mul_inv]

theorem move (f : Auto T γ) (U : Fin q → Fin m) (w : SignedWord q) :
    evalWord T (fun t => γ (U t)) w = γ (evalWord T U w) := by
  induction w with
  | nil => exact (Row.auto_one f).symm
  | cons i w ih =>
    rw [evalWord,evalWord,ih,f.mul]
    obtain ⟨i,b⟩ := i
    cases b
    · exact congrArg (fun z => T.mul z _) (auto_inv f _).symm
    rfl

def named (X : Ω → World b c T Y z₀) (ω) := (X ω).chart.name (X ω).origin

def active (X : Ω → World b c T Y z₀) (ω) :=
  Live T z₀ (X ω).signals (X ω).origin

def decode (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m) (ω t) :=
  (X ω).chart.decode (X ω).origin (S ω t)

def input (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m) := bits Y (decode X S)

def varied (S : Ω → Fin q → Fin m) (u : Ω × (Fin m → Fin m)) (t) := u.2 (S u.1 t)

def valid (T : FinGroup m) (Y : Fin a → Fin m) (S : Ω → Fin q → Fin m)
    (idx : Fin a → Fin q) (u : Ω × (Fin m → Fin m)) :=
  Auto T u.2 ∧ ∀ z, u.2 (S u.1 (idx z)) = Y z

structure Bank (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m)
    (J : Fin b → Fin a → Fin q) : Prop where
  initial : ∀ ω j z, S ω (J j z) = (X ω).signals (X ω).origin j z
  range : ∀ ω t, ∃ y, Y y = S ω t

namespace Bank
variable (bank : Bank X S J)
include bank

theorem basis (d : Model T Y C v k) (j) :
    Basis T Y (varied S) (valid T Y S (J j)) (J j) := by
  refine ⟨fun _ a => a.2,?_⟩
  intro u a t
  obtain ⟨z,e⟩ := bank.range u.1 t
  unfold varied
  rw [← e]
  exact d.stable _ a.1 z

theorem start (d : Model T Y C v k) (j) :
    Basis T Y (decode X S) (fun ω => named X ω = j) (J j) := by
  constructor
  · intro ω e z
    rw [← e,decode,bank.initial]
    exact (X ω).chart.normalized _ _
  intro ω _ t
  obtain ⟨i,e⟩ := bank.range ω t
  rw [decode,← e]
  exact d.stable _ ((X ω).chart.back _) _

theorem choose {ω} (h : active X ω j₀) :
    ∃ f, valid T Y S (J j₀) (ω,f) := by
  obtain ⟨γ,a,e⟩ := (X ω).chart.source.shape _ _ h
  obtain ⟨f,b,r,_⟩ := inverse a
  exact ⟨f,b,fun z => by
    change f (S ω (J j₀ z)) = _
    rw [bank.initial,e,r]⟩

theorem silent {ω} (h : ¬active X ω j₀) (z) : S ω (J j₀ z) = T.one :=
  (bank.initial _ _ _).trans ((X ω).chart.source.absent _ _ h _)

end Bank

end

section
variable {J : Fin b → Fin a → Fin q} {j₀ : Fin b}

/-! ## Selecting the first live initial family with actual signed words -/

def test (T : FinGroup m) (S : Ω → Fin q → Fin m)
    (J : Fin b → Fin a → Fin q) (z₀ : Fin a)
    (u : Ω × (Fin m → Fin m)) (j) := varied S u (J j z₀) ≠ T.one

theorem first_wire (d : Model T Y C v k) (fit : b ≤ 2^k)
    (S : Ω → Fin q → Fin m) (J : Fin b → Fin a → Fin q) (z₀ j) :
    Wire (bits Y (varied S)) (firstDepth 1 k)
      (fun u => First (test T S J z₀ u) j) := by
  obtain ⟨y,e⟩ := d.data.unit
  apply MatrixReader.first_wire fit
  intro i
  exact (bit Y (varied S) (J i z₀) y).neg.congr (fun u => by rw [e]; exact Iff.rfl)

theorem Bank.identify (p : Bank X S J) (ω) (f : Auto T γ) (j) :
    First (test T S J z₀ (ω,γ)) j ↔ named X ω = j := by
  have e (i) : test T S J z₀ (ω,γ) i ↔ active X ω i := by
    change γ (S ω (J i z₀)) ≠ T.one ↔ _
    rw [p.initial]
    exact ⟨fun h a => h ((congrArg γ a).trans (Row.auto_one f)),
      fun h a => h (f.inj _ _ (a.trans (Row.auto_one f).symm))⟩
  refine Iff.trans ?_ ((X ω).chart.identified (X ω).origin j).symm
  exact ⟨fun h => ⟨(e j).mp h.1,fun i t a => h.2 i t ((e i).mpr a)⟩,
    fun h => ⟨(e j).mpr h.1,fun i t a => h.2 i t ((e i).mp a)⟩⟩

def maskFee (C v k : Nat) := 16^(firstDepth 1 k)*lookup C v k

theorem Bank.gates (p : Bank X S J) (d : Model T Y C v k) (fit : b ≤ 2^k) (j) :
    ∃ D : Fin a → SignedWord q, ∀ z, (D z).length ≤ maskFee C v k ∧
      ∀ ω, active X ω j → (named X ω = j → evalWord T (S ω) (D z) = S ω (J j z)) ∧
        (named X ω ≠ j → evalWord T (S ω) (D z) = T.one) := by
  apply CosetWords.finite_selection (fun z (w : SignedWord q) =>
    w.length ≤ maskFee C v k ∧ ∀ ω, active X ω j →
      (named X ω = j → evalWord T (S ω) w = S ω (J j z)) ∧
      (named X ω ≠ j → evalWord T (S ω) w = T.one))
  intro z
  obtain ⟨w,l,g⟩ := (p.basis d j).compile d (first_wire d fit S J z₀ j) (Y z)
  refine ⟨w,l,?_⟩
  intro ω h
  obtain ⟨f,a⟩ := p.choose h
  have v := g (ω,f) a
  have b : Auto T f := a.1
  have e : evalWord T (varied S (ω,f)) w = f (evalWord T (S ω) w) := move b _ _
  have i := p.identify ω b j
  constructor
  · exact fun r => b.inj _ _ (e.symm.trans ((v.1 (i.mpr r)).trans (a.2 z).symm))
  exact fun r => b.inj _ _
    (e.symm.trans ((v.2 (fun t => r (i.mp t))).trans (Row.auto_one b).symm))

/-! ## Both reader applications, including the wholly inactive case -/

theorem Bank.read (p : Bank X S J) (r : Mixed.Word a) (reads : Mixed.Reader T Y r)
    {ω} (l : active X ω j₀) (f : ∀ z, evalWord T (S ω) (D₀ z) = S ω (J j₀ z))
    (w : SignedWord q) :
    evalWord T (S ω) (useReader D₀ w r) = evalWord T (S ω) w := by
  obtain ⟨γ,e⟩ := p.choose l
  have a : Auto T γ := e.1
  have eq (z) : evalWord T (fun i => γ (S ω i)) (D₀ z) = Y z := by
    rw [move a,f]; exact e.2 z
  apply a.inj
  rw [← move a,← move a,run _ r eq,reads]

theorem zero (h : ∀ z, evalWord T U (D₀ z) = T.one)
    (w : SignedWord q) (r : Mixed.Word a) :
    evalWord T U (useReader D₀ w r) = T.one :=
  (run (Y:=fun _ => T.one) w r h).trans (blank _ _ _)

def twice (C v k L : Nat) := C*fee 1 (C*fee (maskFee C v k) L)

theorem Bank.filter (p : Bank X S J) (d : Model T Y C v k) (fit : b ≤ 2^k)
    (j) (f : w₀.length ≤ L) :
    ∃ w : SignedWord q, w.length ≤ twice C v k L ∧ ∀ ω,
      (named X ω = j → evalWord T (S ω) w = evalWord T (S ω) w₀) ∧
      (named X ω ≠ j → evalWord T (S ω) w = T.one) := by
  obtain ⟨D,g⟩ := p.gates d fit j
  obtain ⟨r,l,e⟩ := d.data.reads
  let A z := atom (J j z)
  let w := useReader D w₀ r
  have b : w.length ≤ C*fee (maskFee C v k) L := cost (fun i => (g i).1) f l
  refine ⟨useReader A w r,cost (L:=1) (fun _ => Nat.le_refl _) b l,?_⟩
  intro ω
  have start (z) : evalWord T (S ω) (A z) = S ω (J j z) := eval_atom _ _ _
  by_cases t : (X ω).signals (X ω).origin j z₀ = T.one
  · have n : ¬active X ω j := fun h => h t
    constructor
    · intro h
      exact (n (by rw [← h]; exact ((X ω).chart.first _).1)).elim
    exact fun _ => zero (D₀:=A) (fun z => (start z).trans (p.silent n z)) _ _
  have h : active X ω j := t
  have out := p.read (D₀:=A) r e h start w
  exact ⟨fun a => out.trans (p.read (D₀:=D) r e h (fun z => ((g z).2 ω h).1 a) _),
    fun a => out.trans (zero (D₀:=D) (fun z => ((g z).2 ω h).2 a) _ _)⟩

/-! ## Ordered product over the candidate indices -/

def join : (b : Nat) → (Fin b → SignedWord q) → SignedWord q
  | 0, _ => []
  | b+1, w => join b (fun i => w i.castSucc) ++ w (Fin.last b)

theorem join_length {w : Fin b → SignedWord q} (e : ∀ i, (w i).length ≤ L) :
    (join b w).length ≤ b*L := by
  induction b with
  | zero => rw [join,Nat.zero_mul]; exact Nat.zero_le _
  | succ b ih =>
    rw [join,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (w:=fun i => w i.castSucc) (fun i => e _)) (e _)

theorem join_blank {w : Fin b → SignedWord q} (e : ∀ i, evalWord T U (w i) = T.one) :
    evalWord T U (join b w) = T.one := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [join,eval_append,e,T.mul_one]
    exact ih (fun _ => e _)

theorem join_eval {w : Fin b → SignedWord q} (j : Fin b)
    (e : ∀ i, j ≠ i → evalWord T U (w i) = T.one) :
    evalWord T U (join b w) = evalWord T U (w j) := by
  induction b with
  | zero => exact Fin.elim0 j
  | succ b ih =>
    rw [join,eval_append]
    rcases Coord.split j with h|⟨i,h⟩
    · rw [h,join_blank,T.one_mul]
      intro u
      apply e
      rw [h]
      exact fun f => Nat.ne_of_lt u.isLt (congrArg Fin.val f.symm)
    rw [h,e _ (by rw [h];exact fun f => Nat.ne_of_lt i.isLt (congrArg Fin.val f)),T.mul_one]
    apply ih
    intro l neq
    apply e
    rw [h]
    exact fun f => neq (Fin.ext (congrArg (fun a : Fin (b+1) => a.val) f))

def Candidates (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m)
    (L : Nat) (target : Ω → Fin m) :=
  ∀ j, ∃ w : SignedWord q, w.length ≤ L ∧ ∀ ω, named X ω = j →
    evalWord T (decode X S ω) w = target ω

def Emits (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m)
    (L : Nat) (f : Ω → Fin m) :=
  ∃ w : SignedWord q, w.length ≤ L ∧ ∀ ω, evalWord T (S ω) w =
    (X ω).chart.encode (X ω).origin (f ω)

theorem Bank.select (p : Bank X S J) (d : Model T Y C v k) (fit : b ≤ 2^k)
    {f : Ω → Fin m} (a : Candidates X S L f) :
    Emits X S (b*twice C v k L) f := by
  obtain ⟨w,l⟩ := CosetWords.finite_selection (fun j (w : SignedWord q) =>
    w.length ≤ L ∧ ∀ ω, named X ω = j → evalWord T (decode X S ω) w = f ω) a
  obtain ⟨r,g⟩ := CosetWords.finite_selection (fun j (u : SignedWord q) =>
    u.length ≤ twice C v k L ∧ ∀ ω,
      (named X ω = j → evalWord T (S ω) u = evalWord T (S ω) (w j)) ∧
      (named X ω ≠ j → evalWord T (S ω) u = T.one))
    (fun j => p.filter d fit j (l j).1)
  refine ⟨join b r,join_length (fun i => (g i).1),?_⟩
  intro ω
  rw [join_eval (named X ω) (fun i => ((g i).2 ω).2),((g _).2 ω).1 rfl]
  have eq := (l (named X ω)).2 ω rfl
  unfold decode at eq
  rw [move ((X ω).chart.back _)] at eq
  rw [← eq,(X ω).chart.right]

/-! ## All prefix inputs, the common origin and the two directions of every table -/

/-- Every model occupies its own interval. The column for a prefix may
    depend on the prefix, but is the same across origins and instances. -/
def Ports (X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m) (w) :=
  ∀ p, Prefix p w → ∀ j z, ∃ t, ∀ ω, S ω t =
    frame (X ω).act (X ω).spin ((X ω).walk p) (X ω).origin
      ((X ω).signals ((X ω).visit p) j z)

theorem Ports.inputs (r : Ports X S w) : Inputs (input X S) 0 X w := by
  intro p h j z y
  obtain ⟨t,e⟩ := r p h j z
  apply (bit Y (decode X S) t y).congr
  intro ω
  rw [decode,e]
  exact Iff.rfl

def height (k) := tableDepth (visibility 0 k) k + 1 + k

structure Tables (I : Ω → ι → Bool) (h : Nat) (X : Ω → World b c T Y z₀) : Prop where
  origin : ∀ i, Wire I h (fun ω => named X ω = i)
  used : ∀ i, Wire I h (fun ω => (X ω).used i)
  forward : ∀ l, Known I h (fun ω => (X ω).table ((X ω).letter l))
  backward : ∀ l, Known I h (fun ω => (X ω).table ((X ω).G.inv ((X ω).letter l)))

theorem height_ge (k) : visibility 0 k + k ≤ height k := by
  have le : visibility 0 k + k ≤ visibility 0 k + 1 + k :=
    Nat.add_le_add_right (Nat.le_succ _) _
  apply Nat.le_trans le
  unfold height tableDepth Visits.depth Boundary.forward
  repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)

theorem tables (r : Ports X S w) (d : Model T Y C v k) (fit : b ≤ 2^k)
    (short : w.length ≤ 2^k) (tour : Transport.Universal K w)
    (size : ∀ ω, (X ω).d ≤ K) (go : ∀ ω, (X ω).reaches)
    {empty} (base : ∀ ω, (X ω).letter empty = (X ω).G.one) :
    Tables (input X S) (height k) X := by
  obtain ⟨s⟩ := Boundary.stops w
  obtain ⟨x,e⟩ := d.data.unit
  have v := r.inputs.visits e fit d.small short s tour size go
  have h : Prefix [] w := ⟨w,rfl⟩
  refine ⟨?_,fun i => (v.used empty i).mono (height_ge k),
    fun l => (v.tables base fit l).1,fun l => (v.tables base fit l).2⟩
  intro i
  apply (((r.inputs.visible e fit h).point i).mono
    (Nat.le_trans (Nat.le_add_right _ _) (height_ge k))).congr
  intro ω
  change (X ω).chart.name (target (X ω).act (X ω).G.one (X ω).origin) = i ↔ _
  rw [target_one]
  exact Iff.rfl

end

end SWP.TempLabels
