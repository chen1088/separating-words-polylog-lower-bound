import SWP.S08OrbitComparisons.Assembly.TempLabelsBank

/-! # Explicit logarithmic depth and polynomial signed length -/

namespace SWP.TempLabels
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target target_one frame frame_auto)
open SWP.Boundary (Stops)
open SWP.CosetReader (Wire Formula)
open SWP.MatrixReader (firstDepth)
open SWP.Gate (Bound)
open SWP.OrbitPull (Node)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h k l m n p q r s t u v C K L M R : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {i j : Fin d} {g z : Fin n} {ι Ω : Type}
  {w : PositiveWord c}
variable {H₀ : Fin n → Prop} {A : FinGroup p} {P : FinGroup r} {ψ : Fin n → Fin p}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ} {D : Fin a → Fin o.d} {V : Fin b → Fin a → Fin n}
variable {F : Signals m d b a} {γ : Fin m → Fin m}
variable {σ : Fin n → Fin d → Fin m → Fin m}
variable {X : Ω → World b c T Y z₀}
open SWP.TwoEnds (Prefix)
variable {S : Ω → Fin q → Fin m} {P₀ : Ω → Prop} {U : Fin q → Fin m}
variable {J : Fin b → Fin a → Fin q}

section
open SWP.DyadicCalendar (ceilLog)

theorem height_eq (k) : height k = 8*k + 12 := by
  unfold height tableDepth Visits.depth Boundary.forward visibility
    MatrixReader.selectDepth firstDepth
  have step (x a : Nat) : (x*k+a)+k = (x+1)*k+a := by
    rw [Nat.succ_mul,Nat.add_right_comm]
  have init : 1+1+k = 1*k+2 := by rw [Nat.one_mul,Nat.add_comm]
  change 1+1+k+1+1+k+1+k+1+1+k+1+1+k+1+k+1+k+1+k = _
  rw [init]
  change 1*k+4+k+1+k+1+1+k+1+1+k+1+k+1+k+1+k = _
  rw [step 1 4]
  change 2*k+5+k+1+1+k+1+1+k+1+k+1+k+1+k = _
  rw [step 2 5]
  change 3*k+7+k+1+1+k+1+k+1+k+1+k = _
  rw [step 3 7]
  change 4*k+9+k+1+k+1+k+1+k = _
  rw [step 4 9]
  change 5*k+10+k+1+k+1+k = _
  rw [step 5 10]
  change 6*k+11+k+1+k = _
  rw [step 6 11]
  exact step 7 12

theorem logarithmic (big : 2 ≤ K) (e : k ≤ t*ceilLog K) :
    height k ≤ (8*t+12)*ceilLog K := by
  rw [height_eq,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e)
    (Nat.le_mul_of_pos_right _ (DyadicCalendar.ceilLog_positive big))

def feePower (l s : Nat) := s+l+1+s+1

theorem fee_bound (big : 2 ≤ K) (a : Bound K l L) (b : Bound K s M) :
    Bound K (feePower l s) (fee L M) := (b.plus a big).plus b big

def maskPower (e u t : Nat) := 8*(8*t+12)+TwoEnds.basePower e u t

theorem mask_bound (big : 2 ≤ K) (size : C ≤ K^e) (scale : v ≤ K^u)
    (bits : k ≤ t*ceilLog K) :
    Bound K (maskPower e u t) (maskFee C v k) := by
  have le : firstDepth 1 k ≤ height k := by
    apply Nat.le_trans _ (height_ge k)
    unfold visibility MatrixReader.selectDepth
    repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact ⟨ControlGate.price_poly big (Nat.le_trans le (logarithmic big bits))
    (TwoEnds.base_bound big size scale bits).le⟩

def lengthPower (e u t l s : Nat) :=
  l+(e+feePower 0 (e+feePower (maskPower e u t) s))

theorem length_bound (big : 2 ≤ K) (size : C ≤ K^e) (scale : v ≤ K^u)
    (bits : k ≤ t*ceilLog K) (count : b ≤ K^l) (length : L ≤ K^s) :
    b*twice C v k L ≤ K^lengthPower e u t l s := by
  have c : Bound K e C := ⟨size⟩
  have one : Bound K 0 1 := Bound.num big (by decide)
  have a := mask_bound big size scale bits
  have p : Bound K l b := ⟨count⟩
  exact (p.prod (c.prod (fee_bound big one
    (c.prod (fee_bound big a (show Bound K s L from ⟨length⟩)))))).le

end

section
open SWP.AtRows (mark)
open SWP.Extract (pack)
variable {s₀ : Stops w}

/-! ## Reading the actual prefix columns, uniformly in the orbit and origin -/

set_option genInjectivity false in
structure Columns (b a : Nat) {w : PositiveWord c} (s : Stops w) (q : Nat) where
  site : Fin q → Fin (w.length+1)
  fam : Fin q → Fin b
  probe : Fin q → Fin a
  start : Fin b → Fin a → Fin q
  first : ∀ j z, mark s (site (start j z)) = [] ∧ fam (start j z) = j ∧ probe (start j z) = z
  all : ∀ p, Prefix p w → ∀ j z, ∃ t, mark s (site t) = p ∧ fam t = j ∧ probe t = z

theorem columns (b a) (s : Stops w) :
    Nonempty (Columns b a s ((w.length+1)*(b*a))) := by
  obtain ⟨U⟩ := Gain.pairs (w.length+1) (b*a)
  obtain ⟨V⟩ := Gain.pairs b a
  obtain ⟨i,f⟩ := AtRows.every s (show Prefix [] w from ⟨w,rfl⟩)
  have e (l j z) : U.left (pack l (pack j z)) = l ∧
      V.left (U.right (pack l (pack j z))) = j ∧ V.right (U.right (pack l (pack j z))) = z := by
    rw [U.fst,U.snd,V.fst,V.snd]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨⟨U.left,fun t => V.left (U.right t),fun t => V.right (U.right t),
    fun j z => pack i (pack j z),?_,?_⟩⟩
  · intro j z
    exact ⟨(congrArg (mark s) (e i j z).1).trans f,(e i j z).2⟩
  intro p h j z
  obtain ⟨u,g⟩ := AtRows.every s h
  exact ⟨_,(congrArg (mark s) (e u j z).1).trans g,(e u j z).2⟩

def sample (X : World b c T Y z₀) (p j z) :=
  frame X.act X.spin (X.walk p) X.origin (X.signals (X.visit p) j z)

theorem initial (X : World b c T Y z₀) (j z) :
    sample X [] j z = X.signals X.origin j z := by
  unfold sample World.visit World.walk
  rw [evalPositive,target_one,frame,X.wr.one]

theorem within (X : World b c T Y z₀) (d : Model T Y C v k) (p j z) :
    ∃ y, Y y = sample X p j z := by
  by_cases h : X.signals (X.visit p) j z₀ = T.one
  · rw [sample,X.chart.source.absent _ _ (fun a => a h),Row.auto_one (frame_auto X.wr _ _)]
    exact d.data.unit
  obtain ⟨γ,a,e⟩ := X.chart.source.shape _ _ h
  rw [sample,e]
  exact d.stable _ (Row.compose (frame_auto X.wr _ _) a) z

namespace Columns
variable (Z : Columns b a s₀ q)
def values (X : Ω → World b c T Y z₀) (ω t) :=
  sample (X ω) (mark s₀ (Z.site t)) (Z.fam t) (Z.probe t)

theorem ports (X : Ω → World b c T Y z₀) : Ports X (Z.values X) w := by
  intro p h j z
  obtain ⟨t,e,f,g⟩ := Z.all p h j z
  exact ⟨t,fun ω => by rw [values,e,f,g]; rfl⟩

theorem bank (X : Ω → World b c T Y z₀) (d : Model T Y C v k) :
    Bank X (Z.values X) Z.start := by
  refine ⟨?_,fun ω t => within (X ω) d _ _ _⟩
  intro ω j z
  obtain ⟨e,f,g⟩ := Z.first j z
  rw [values,e,f,g,initial]

end Columns

end

/-! ## Record bits from the gated initial probes and signed table bits -/

/-- A record column is a gated copy of the corresponding initial probe.
    A single record may have a different value in different instances. -/
def RecordPorts (_X : Ω → World b c T Y z₀) (S : Ω → Fin q → Fin m)
    (J : Fin b → Fin a → Fin q) (R : Ω → Fin r → Prop) :=
  ∀ i, ∃ g : Fin b → Fin q, ∀ ω,
    (R ω i ∨ ¬ R ω i) ∧
    (R ω i → ∀ j, S ω (g j) = S ω (J j z₀)) ∧
    (¬ R ω i → ∀ j, S ω (g j) = T.one)

theorem Bank.record (p : Bank X S J) (d : Model T Y C v k)
    (fit : b ≤ 2^k) {R : Ω → Fin r → Prop} (e : RecordPorts X S J R) (i) :
    Wire (input X S) (1+k) (fun ω => R ω i) := by
  obtain ⟨u,h⟩ := d.data.unit
  obtain ⟨g,a⟩ := e i
  have v := CosetReader.any (F:=fun j ω => ¬ decode X S ω (g j) = Y u)
    fit (fun j => (bit Y (decode X S) (g j) u).neg)
  apply v.congr
  intro ω
  constructor
  · rintro ⟨j,n⟩
    rcases (a ω).1 with y|no
    · exact y
    exact (n (by rw [h,decode,(a ω).2.2 no,Row.auto_one ((X ω).chart.back _)])).elim
  intro y
  refine ⟨named X ω,?_⟩
  rw [h,decode,(a ω).2.1 y,p.initial]
  exact fun n => (X ω).chart.source.probe (((X ω).chart.normalized _ _).symm.trans n)

def truth (i : ι → Bool) : (f : Formula ι) → Decidable (f.eval i)
  | .bit t => inferInstanceAs (Decidable (i t = true))
  | .fixed b => inferInstanceAs (Decidable (b = true))
  | .neg p =>
    letI := truth i p
    inferInstanceAs (Decidable (¬ p.eval i))
  | .both p q =>
    letI := truth i p
    letI := truth i q
    inferInstanceAs (Decidable (p.eval i ∧ q.eval i))
  | .either p q =>
    letI := truth i p
    letI := truth i q
    inferInstanceAs (Decidable (p.eval i ∨ q.eval i))

def gateCost (b C v k h) := b*twice C v k (16^h*lookup C v k)

theorem Bank.emit (p : Bank X S J) (d : Model T Y C v k) (fit : b ≤ 2^k)
    (r : Wire (input X S) h P₀) (z : Fin m) :
    ∃ w : SignedWord q, w.length ≤ gateCost b C v k h ∧ ∀ ω,
      (P₀ ω → evalWord T (S ω) w = (X ω).chart.encode (X ω).origin z) ∧
      (¬ P₀ ω → evalWord T (S ω) w = T.one) := by
  obtain ⟨f,l,t⟩ := r
  let _ : ∀ ω, Decidable (f.eval (input X S ω)) := fun ω => truth _ f
  let out (ω) := if f.eval (input X S ω) then z else T.one
  have a : Candidates X S (16^h*lookup C v k) out := by
    intro j
    obtain ⟨w,l',e⟩ := (p.start d j).compile d (show Wire (input X S) h P₀ from ⟨f,l,t⟩) z
    refine ⟨w,l',fun ω u => ?_⟩
    unfold out
    rcases ClassicalReader.truth f (input X S ω) with b|b
    · rw [ite_eq_left b]; exact (e ω u).1 ((t ω).mp b)
    rw [ite_eq_right b]
    exact (e ω u).2 (fun x => b ((t ω).mpr x))
  obtain ⟨w,m,e⟩ := p.select d fit a
  refine ⟨w,m,fun ω => ?_⟩
  rw [e]
  unfold out
  constructor
  · intro x; rw [ite_eq_left ((t ω).mpr x)]
  intro n
  rw [ite_eq_right (fun x => n ((t ω).mp x)),Row.auto_one ((X ω).chart.auto _)]

section
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Tuple Presents)
open SWP.AtRows (mark projection answer edges)
open SWP.ExtraCalls (diff)
variable {steps : List Step} {B₀ : Orbit G steps} {s₀ : Stops w} {Z : Columns b a s₀ q}
  {W : Fin l → Fin n} {U₀ : Dictionary l c} {R₀ : PositiveWord l} {E : Dictionary l q}

/-! ## Projecting a signed boundary product in every coordinate -/

theorem one_tuple (A : Orbit G steps) :
    Presents A (fun _ => A.node.T.one) A.A.one := by
  refine ⟨G.one,A.node.coord.normal.group.1,A.node.action.one,?_⟩
  intro i
  exact Section.Hom.one (A.node.coord.onto i).mul A.node.coord.normal.group

theorem transported {f : Tuple B₀} {z : Fin B₀.m} (p : Presents B₀ f z) (g) :
    Presents B₀ (fun i => frame B₀.node.F B₀.node.σ g i (f (target B₀.node.F g i)))
      (conjugate B₀.A (B₀.ψ g) z) := by
  obtain ⟨h,u,rfl,e⟩ := p
  refine ⟨_,B₀.node.coord.normal.stable g trivial _ u,B₀.node.action.conj _ _,?_⟩
  intro i
  rw [EdgeRead.frame_eq B₀.node.law _ _ _ u,e]

theorem projected_word {Y : Fin B₀.node.b → Fin q → Fin B₀.node.d}
    {P : Fin q → Fin B₀.m} (a : ∀ j, Presents B₀ (fun i => Y i j) (P j)) (w : SignedWord q) :
    Presents B₀ (fun i => evalWord B₀.node.T (Y i) w) (evalWord B₀.A P w) := by
  induction w with
  | nil => exact one_tuple B₀
  | cons t w ih =>
    obtain ⟨i,e⟩ := t
    cases e
    · exact (a i).inv.mul ih
    exact (a i).mul ih

def accepts (o : Orbit G steps) (S : Fin l → Fin n)
    (U : Dictionary l c) (V : PositiveWord l) (s : Stops w)
    (idx : Fin q → Fin (w.length+1)) (E : Dictionary l q)
    (Y : Fin o.node.b → Fin q → Fin o.node.d) :=
  ∀ j, Presents o (fun i => Y i j) (conjugate o.A
    (o.ψ (evalPositive G (edges G S U V) (mark s (idx j)))) (projection o S V (E j)))

theorem accepts.eval {Y : Fin B₀.node.b → Fin q → Fin B₀.node.d}
    {idx : Fin q → Fin (w.length+1)} (r : accepts B₀ W U₀ R₀ s₀ idx E Y) (u) :
    Presents B₀ (fun i => evalWord B₀.node.T (Y i) u) (answer B₀ W U₀ R₀ s₀ idx E u) :=
  projected_word r _

end

section
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Tuple Presents)
open SWP.AtRows (mark projection answer edges)
open SWP.ExtraCalls (diff)
variable {steps : List Step} {B₀ : Orbit G steps} {s₀ : Stops w} {Z : Columns b a s₀ q}
  {W : Fin l → Fin n} {U₀ : Dictionary l c} {R₀ : PositiveWord l} {E : Dictionary l q}

/-! ## Installing a covering row on an actual orbit -/

def delta (G : FinGroup n) (S : Fin l → Fin n) (R : PositiveWord l)
    (D : Fin b → Dictionary l a) (j z) := diff G S (D j z) R

end

section
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Tuple Presents)
open SWP.AtRows (mark projection answer edges)
open SWP.ExtraCalls (diff)
variable {steps : List Step} {B₀ : Orbit G steps} {s₀ : Stops w} {Z : Columns b a s₀ q}
  {W : Fin l → Fin n} {U₀ : Dictionary l c} {R₀ : PositiveWord l} {E : Dictionary l q}

/-! ## Identifying the signed programs with concrete boundary projections -/

theorem map_eval {f : Fin m → Fin n} (a : SimpleQuotients.Epi T G f) (S : Fin q → Fin m)
    (w : SignedWord q) :
    evalWord G (fun i => f (S i)) w = f (evalWord T S w) := by
  induction w with
  | nil => exact a.one.symm
  | cons t w ih =>
    rw [evalWord,evalWord,ih,a.map_mul]
    obtain ⟨i,b⟩ := t
    cases b
    · exact congrArg (fun z => G.mul z _) (a.inv _).symm
    rfl

/-- Each physical point names a member of the common input family.
    Compatibility is checked on individual probe columns only. -/
structure Link (T : FinGroup m) (S : Ω → Fin q → Fin m)
    (o : Orbit G steps) (W : Fin l → Fin n) (U : Dictionary l c)
    (R : PositiveWord l) (s : Stops w) (idx : Fin q → Fin (w.length+1))
    (E : Dictionary l q) (loc : Fin o.node.b → Ω)
    (send : Fin o.node.b → Fin m → Fin o.node.d) : Prop where
  map : ∀ i, Readout.Iso T o.node.T (send i)
  check : accepts o W U R s idx E (fun i t => send i (S (loc i) t))

variable {idx : Fin q → Fin (w.length+1)} {loc : Fin B₀.node.b → Ω}
  {send : Fin B₀.node.b → Fin m → Fin B₀.node.d}

theorem Link.read (p : Link T S B₀ W U₀ R₀ s₀ idx E loc send)
    (u : SignedWord q) {f : Ω → Fin m} (eq : ∀ ω, evalWord T (S ω) u = f ω) :
    Presents B₀ (fun i => send i (f (loc i))) (answer B₀ W U₀ R₀ s₀ idx E u) := by
  obtain ⟨h,a,e,v⟩ := p.check.eval u
  refine ⟨h,a,e,fun i => ?_⟩
  exact (v i).trans ((map_eval (p.map i).1 (S (loc i)) u).trans (congrArg _ (eq _)))

end

end SWP.TempLabels
