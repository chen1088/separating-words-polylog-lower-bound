import SWP.S08OrbitComparisons.Assembly.OperandsCycle

/-! # Selecting the key, bit and joint return in one bounded-depth circuit -/

namespace SWP.Operands
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step)
open SWP.Earlier (Orbit Prior)
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.ClassicalData (Invariant)
open SWP.Affine (gp)
variable {a b c d e f h i j k l m n p q r s t u v w B C H K L N : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {o : Orbit G steps} {S : Fin b → Fin n} {D : Fin a → Fin o.node.d} {Y : Fin o.m}
  {Z : Fin o.node.d}
open SWP.ExtraCalls (Keys AuxAt Selection Variant diff)
open SWP.LastTree (Family Top Response Solution)
open SWP.TwoLeaves (Rest)
open SWP.OrbitTests (Domain)
open SWP.AltInvert (Dictionary)
open SWP.WordMerge (copies)
variable {J : Keys O q} {A sel : Fin q → Prop} {want : ∀ u, Fin (O u).m} {R : Dictionary 2 b}
  {P V : PositiveWord b} {req : Fin N → ∀ u, Fin (O u).m}
open SWP.ControlGate (Place Values Board Gated)
variable {Y₀ : Fin a → Fin m} {place : Place O T} {ξ : Fin a} {Γ : Board O q N}
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)
variable {ι : Type} {I : Fin r → ι → Bool} {flag : Fin r → Prop} {slots : Nat}
variable {bit : Fin r → Bool} {time : Fin r → Nat} {z₁ z₂ : Fin m}
open SWP.ControlGate (Record Stock testDepth)

def Clock (p : Place O T) (g : Fin n) (z w : Fin m) (slots : Nat) (time : Fin r → Nat) :=
  ∀ x, Success p g z w (time x) x ∧ time x ≤ slots

def On (bit : Fin r → Bool) (time : Fin r → Nat) (e : Nat) (x : Fin r) :=
  bit x = true ∧ time x = e

instance (x : Fin r) : Decidable (On bit time e x) :=
  inferInstanceAs (Decidable (bit x = true ∧ time x = e))

def depth (h slots B q : Nat) := checkDepth h slots+1+testDepth B q+1

theorem select (p : Clock place g z₁ z₂ slots time) (j : Fin slots) (x) :
    Success place g z₁ z₂ (j.val+1) x ↔ time x = j.val+1 :=
  ⟨fun h => (p x).1.unique h,fun h => h ▸ (p x).1⟩

theorem circuit (c : Clock place g z₁ z₂ slots time)
    (one : Returns place g z₁ slots I h) (two : Returns place g z₂ slots I h)
    (pick : Selection J A sel) (rec₀ : Record J I B)
    (w : Wire I h (fun x => bit x = true)) (j : Fin slots) :
    Wire I (depth h slots B q) (fun x => sel (J.key x) ∧ On bit time (j.val+1) x) := by
  have l : h ≤ checkDepth h slots := Nat.le_trans
    (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have u := (w.mono l).both ((chosen one two j).congr (select c j))
  have key := rec₀.membership pick.cases
  exact (key.mono (Nat.le_add_left _ _)).both (u.mono (Nat.le_add_right _ _))

def levels (d s : Nat) := d+1+1+s+1+1+ControlGate.levels s+1

theorem depth_bound (big : 2 ≤ K) (size : slots ≤ K^s) (width : B ≤ K^s)
    (keys : q ≤ K^s) (table : h ≤ d*ceilLog K) :
    depth h slots B q ≤ levels d s*ceilLog K := by
  have pos := DyadicCalendar.ceilLog_positive big
  have slots_le := (DyadicCalendar.ceilLog_spec slots).2 _
    (Nat.le_trans size (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 s))
  have rec_le := Nat.le_trans (Nat.le_succ _) (ControlGate.key_depth big width keys)
  unfold depth checkDepth levels
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add table pos) pos)
      slots_le) pos) pos) rec_le) pos

/-! ## The four controls for one joint return use one common time window -/

inductive Kind where
  | left
  | right
  | leftInv
  | rightInv

def choose (G : FinGroup n) (x y : Fin n) : Kind → Fin n
  | .left => x
  | .right => y
  | .leftInv => G.inv x
  | .rightInv => G.inv y

def targetAt (p : Place O T) (z w : Fin m) (s : Kind) : Values O :=
  fun x => choose (O x).A (p.put x z) (p.put x w) s

def wanted (p : Place O T) (z w : Fin m) (bit : Fin r → Bool) (time : Fin r → Nat)
    (e : Nat) (s : Kind) : Values O :=
  fun x => if On bit time e x then targetAt p z w s x else (O x).A.one

theorem masked {P₀ : Fin r → Prop}
    (a : Gated Γ L P₀ (place.constant z₁)) (b : Gated Γ L P₀ (place.constant z₂))
    (s) : Gated Γ L P₀ (targetAt place z₁ z₂ s) := by
  cases s with
  | left => exact a
  | right => exact b
  | leftInv => exact a.inv
  | rightInv => exact b.inv

theorem activate {s₀ : Kind}
    (a : Gated Γ L (fun x => sel (Γ.Z.key x) ∧ On bit time e x) (targetAt place z₁ z₂ s₀))
    (pick : Selection Γ.Z Γ.A sel) :
    Prepare.Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span L (wanted place z₁ z₂ bit time e s₀) := by
  apply ControlGate.Gated.control _ pick
  obtain ⟨f,spell,good⟩ := a
  refine ⟨f,spell,?_⟩
  intro x h
  unfold wanted
  rcases good x h with ⟨⟨on,fire⟩,a⟩|⟨miss,b⟩
  · rw [ite_eq_left fire]
    exact .inl ⟨on,a⟩
  rcases pick.cases (Γ.Z.key x) with hit|no
  · rw [ite_eq_right (show ¬On bit time e x from fun u => miss ⟨hit,u⟩)]
    exact .inl ⟨hit,b⟩
  exact .inr ⟨no,b⟩

/-! ## A common reduced reference and simultaneous positive variants -/

/-- Data needed for the later commutator intervals. Every change passes the
retained tests and lies in the domain even for the removed tests. -/
structure Change (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q)
    (A : Fin q → Prop) (V : PositiveWord b) (want : Values O) (P : PositiveWord b) : Prop where
  variant : Variant R P V
  response : Response J (Rest J A) (Top J A) want (diff G S P V)
  domain : ∀ x i, AuxAt O x i → A (J.aux x i) →
    Domain (O x).A (O x).ψ steps i (diff G S P V)

theorem change (cat : Earlier.Catalogue O) (fam : Family J A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution S R J (Rest J A) req V) (unit : Prepare.Identity J (Rest J A) req)
    (control : Prepare.Control J (Rest J A) (Top J A) req (evalPositive G S V) H L want) :
    ∃ P, Change S R J A (copies V (Prepare.copiesFor H L)) want P := by
  obtain ⟨P,a,w⟩ := control.realize (selection fam pr) (fam.rest pr) pr sol unit .left
  exact ⟨P,a,w,fun _ _ => domain cat fam w⟩

structure Package (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (p : Place O T) (z w : Fin m) (V : PositiveWord b) (bit : Fin r → Bool)
    (slots : Nat) (time : Fin r → Nat) (i : Nat) : Prop where
  clock : Clock p (evalPositive G S V) z w slots time
  pos : 1 ≤ i
  supply : ∀ j : Fin slots, ∀ kind, ∃ P, Change S R J A (copies V i)
    (wanted p z w bit time (j.val+1) kind) P

section
variable {kind : Kind}

/-! ## The selected values are fixed at every required absolute slot -/

theorem Joint.choose (p : Joint G g x y e) (m l s) :
    Fixes G (gp G g m) (Operands.choose G x y s) (e*l) := by
  obtain ⟨a,b,c,d⟩ := p.four m l
  cases s with
  | left => exact a
  | right => exact b
  | leftInv => exact c
  | rightInv => exact d

theorem copies_value (S : Fin b → Fin n) (V i) (u : Fin r) :
    (O u).ψ (evalPositive G S (copies V i)) = gp (O u).A ((O u).ψ (evalPositive G S V)) i := by
  rw [Prepare.value,Segment.gp_map (show KernelTests.Hom G (O u).A (O u).ψ from
    (O u).node.action.map_mul)]

theorem Clock.fixed (p : Clock place (evalPositive G S V) z₁ z₂ slots time)
    (e i l kind) (u : Fin r) :
    Fixes (O u).A ((O u).ψ (evalPositive G S (copies V i)))
      (wanted place z₁ z₂ bit time e kind u) (e*l) := by
  rw [copies_value]
  unfold wanted
  by_cases h : On bit time e u
  · rw [ite_eq_left h,← h.2]
    exact (p u).1.choose i l kind
  rw [ite_eq_right h]
  exact conjugate_identity _ _

end

section
variable {kind : Kind}
open SWP.ControlGate (Confined Masks Signals)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Prepare (virtual)
open SWP.CosetReader (Formula)

/-! ## Read the transported list entry using only the original point -/

theorem observe (p : Place O T) (data : Mixed.Data T Y₀ C) (inv : Invariant T Y₀)
    (ξ : Fin a) (x) (g : Fin (O x).m) :
    ∃ j, Reading T (O x) (p.put x) g (Y₀ ξ) (Y₀ j) ∧
      ∀ y, conjugate (O x).A (conjugate (O x).A g (p.put x (Y₀ ξ))) (p.put x y) =
        p.put x (conjugate T (Y₀ j) y) := by
  rcases p.point x with blank | ⟨π,iso,u,live⟩
  · exact ⟨ξ,.inl ⟨blank _ trivial,rfl⟩,
      fun y => by rw [blank y trivial,blank (conjugate T _ _) trivial,conjugate_identity]⟩
  have h : Entry (O x) u (π (Y₀ ξ)) (p.put x (Y₀ ξ)) := live _ trivial
  obtain ⟨w,i,q⟩ := h.orbit (D:=fun z => π (Y₀ z)) (ξ:=ξ) (invariant iso inv) g
  let v := ReadingShift.singleton (O x).node.T w (π (Y₀ i))
  have idx : ∃ j, v u = π (Y₀ j) := by
    unfold v ReadingShift.singleton
    by_cases a : u = w
    · exact ⟨i,ite_eq_left a⟩
    obtain ⟨j,t⟩ := data.unit
    exact ⟨j,by rw [ite_eq_right a,t,iso.1.one]⟩
  obtain ⟨j,t⟩ := idx
  have value : Presents (O x) v (conjugate (O x).A g (p.put x (Y₀ ξ))) := q
  refine ⟨j,.inr ⟨π,iso,u,h,v,value,t⟩,?_⟩
  intro y
  apply (((value.mul (live y trivial)).mul value.inv).equivalent (live _ trivial)).mpr
  intro l
  unfold ReadingShift.singleton
  by_cases d : l = u
  · rw [ite_eq_left d,ite_eq_left d,iso.1.conj,d,t]
    rfl
  rw [ite_eq_right d,ite_eq_right d,(O x).node.T.mul_one,(O x).node.T.mul_inv]

theorem sensor (p : Place O T) (data : Mixed.Data T Y₀ C) (inv : Invariant T Y₀)
    (Γ : Board O q N) (ξ : Fin a) (j : Nat) :
    ∃ f : Fin r → Fin a,
      Confined Γ p (virtual O Γ.ref (.ofNat j) (p.constant (Y₀ ξ))) (fun x => Y₀ (f x)) ∧
      ∀ x, Trial p Γ.ref (Y₀ ξ) j x ↔ Y₀ (f x) = Y₀ ξ := by
  obtain ⟨f,s⟩ := CosetWords.finite_selection _ (fun x => observe p data inv ξ x
    (gp (O x).A ((O x).ψ Γ.ref) j))
  exact ⟨f,fun x _ => (s x).2,fun x => (s x).1.iff⟩

theorem mask_trial (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y₀ C)
    (inv : Invariant T Y₀) (ore : Mixed.Ore T) (width : ClassWidth v) (fit : a ≤ 2^k)
    (stock : Stock Γ place Y₀ I) (ξ : Fin a) (j : Nat) :
    Masks Γ place Y₀ (TwoEnds.base C v k) (Trial place Γ.ref (Y₀ ξ) j) := by
  obtain ⟨f,h,e⟩ := sensor place data inv Γ ξ j
  exact (TwoEnds.signal simple data ore width fit stock.constants
    ((stock.full ξ).shift (.ofNat j)) h (fun x => ⟨f x,rfl⟩) ξ).congr
      (fun x _ => (e x).symm)

/-! ## Use the new tests in parallel with the old record and request bit -/

instance (p : Place O T) (g z e x) : Decidable (Trial p g z e x) :=
  inferInstanceAs (Decidable (Fixes (O x).A ((O x).ψ g) (p.put x z) e))

abbrev Ports (ι : Type) (a slots : Nat) := ι ⊕ (Fin a × Fin slots)

def panel (p : Place O T) (g : Fin n) (Y : Fin a → Fin m)
    (slots : Nat) (I : Fin r → ι → Bool) (x : Fin r) : Ports ι a slots → Bool
  | .inl j => I x j
  | .inr z => decide (Fixes (O x).A ((O x).ψ g) (p.put x (Y z.1)) (z.2.val+1))

theorem extend {τ : Type} (f : ι → τ) (c : Formula ι) :
    ∃ d : Formula τ, d.depth = c.depth ∧ ∀ y, d.eval y ↔ c.eval (fun i => y (f i)) := by
  induction c with
  | bit i => exact ⟨.bit (f i),rfl,fun _ => Iff.rfl⟩
  | fixed b => exact ⟨.fixed b,rfl,fun _ => Iff.rfl⟩
  | neg c ih =>
    obtain ⟨d,h,e⟩ := ih
    exact ⟨.neg d,congrArg Nat.succ h,fun y => ⟨fun no v => no ((e y).mpr v),
      fun no v => no ((e y).mp v)⟩⟩
  | both c₁ c₂ i j =>
    obtain ⟨v,h,p⟩ := i
    obtain ⟨w,l,q⟩ := j
    refine ⟨.both v w,?_,fun y => and_congr (p y) (q y)⟩
    rw [Formula.depth,Formula.depth,h,l]
  | either c₁ c₂ i j =>
    obtain ⟨v,h,p⟩ := i
    obtain ⟨w,l,q⟩ := j
    refine ⟨.either v w,?_,fun y => or_congr (p y) (q y)⟩
    rw [Formula.depth,Formula.depth,h,l]

theorem old (p : Place O T) (g : Fin n) (Y : Fin a → Fin m) (slots)
    (w : Wire I h flag) : Wire (panel p g Y slots I) h flag := by
  obtain ⟨c,h,e⟩ := w
  obtain ⟨d,l,f⟩ := extend (Sum.inl : ι → Ports ι a slots) c
  exact ⟨d,Nat.le_trans (Nat.le_of_eq l) h,fun x => (f _).trans (e x)⟩

theorem key (p : Place O T) (g : Fin n) (Y : Fin a → Fin m) (slots)
    (w : Record J I B) : Record J (panel p g Y slots I) B := by
  obtain ⟨read,pattern,h⟩ := w
  exact ⟨fun i => .inl (read i),pattern,h⟩

theorem new (p : Place O T) (g : Fin n) (Y : Fin a → Fin m) (slots)
    (I : Fin r → ι → Bool) (ξ h) :
    Returns p g (Y ξ) slots (panel p g Y slots I) h := by
  intro j
  have a := Wire.bit (panel p g Y slots I) (.inr (ξ,j))
  exact (a.mono (Nat.zero_le _)).congr (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)

theorem signals (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y₀ C)
    (inv : Invariant T Y₀) (ore : Mixed.Ore T) (width : ClassWidth v) (fit : a ≤ 2^k)
    (stock : Stock Γ place Y₀ I) (slots) :
    Signals Γ place Y₀ (1+TwoEnds.base C v k) (panel place Γ.ref Y₀ slots I) := by
  intro i
  cases i with
  | inl j => exact (stock.signals j).mono (Nat.le_add_right _ _)
  | inr z =>
    have t := mask_trial simple data inv ore width fit stock z.1 (z.2.val+1)
    exact (t.mono (Nat.le_add_left _ _)).congr
      (fun _ _ => ⟨decide_eq_true,of_decide_eq_true⟩)

end

end SWP.Operands
