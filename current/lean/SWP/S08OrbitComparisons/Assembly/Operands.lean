import SWP.S08OrbitComparisons.Assembly.OperandsGate

/-! # Compile the return gates from the reduced stock including their costs -/

namespace SWP.Operands
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit)
open SWP.ClassicalData (Invariant)
variable {a b c d h i j l m n p q r s t u v w B C H K N : Nat} {G : FinGroup n} {T : FinGroup m}
  {x z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {S : Fin b → Fin n} {D : Fin a → Fin o.node.d} {lab : Nat → Model → Nat} {Z : Fin o.node.d}
open SWP.ExtraCalls (Keys Selection)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest)
open SWP.AltInvert (Dictionary)
variable {J : Keys O q} {A sel : Fin q → Prop} {R : Dictionary 2 b} {V : PositiveWord b}
  {req : Fin N → ∀ u, Fin (O u).m}
open SWP.ControlGate (Place Board context)
variable {Y₀ : Fin a → Fin m} {place : Place O T} {ξ η : Fin a} {Γ : Board O q N}
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)
variable {ι : Type} {I : Fin r → ι → Bool} {slots : Nat}
variable {bit : Fin r → Bool} {time : Fin r → Nat}
open SWP.ControlGate (price Record Stock)
variable {kind : Kind}
open SWP.ControlGate (Constants)
open SWP.SimultaneousLinear (ClassWidth)

def power (c v d s : Nat) := 8*levels d s+(0+TwoEnds.basePower c v c+1)

theorem polynomial (big : 2 ≤ K) (size : slots ≤ K^s) (width : B ≤ K^s)
    (keys : q ≤ K^s) (table : h ≤ d*ceilLog K) (cost : C ≤ K^c) (v) :
    price (1+TwoEnds.base C v (c*ceilLog K)) (depth h slots B q) ≤ K^power c v d s := by
  have a : Gate.Bound K 0 1 := ⟨Nat.le_refl _⟩
  have b := TwoEnds.base_bound big cost (TwoEnds.constant big v) (Nat.le_refl (c*ceilLog K))
  exact ControlGate.price_poly big (depth_bound big size width keys table) (a.plus b big).le

theorem automatic (big : 2 ≤ K) (size : slots ≤ K^s) (width : B ≤ K^s)
    (keys : q ≤ K^s) (table : h ≤ d*ceilLog K)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y₀ C)
    (inv : Invariant T Y₀) (ore : Mixed.Ore T) (cls : ClassWidth v) (bound : C ≤ K^c)
    (stock : Stock Γ place Y₀ I) (record : Record Γ.Z I B)
    (pick : Selection Γ.Z Γ.A sel)
    (clock : Clock place Γ.ref (Y₀ ξ) (Y₀ η) slots time)
    (w : Wire I h (fun x => bit x = true)) (j : Fin slots) (kind : Kind) :
    Prepare.Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span (K^power c v d s)
      (wanted place (Y₀ ξ) (Y₀ η) bit time (j.val+1) kind) := by
  have fit := Nat.le_trans (Nat.le_trans data.count bound)
    (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 c)
  have inputs := signals simple data inv ore cls fit stock slots
  have const : Constants Γ place Y₀ (1+TwoEnds.base C v (c*ceilLog K)) :=
    fun i => (stock.constants i).mono (Nat.le_add_right _ _)
  have test := circuit clock (new _ _ _ _ I ξ h) (new _ _ _ _ I η h)
    pick (key _ _ _ _ record) (old _ _ _ _ w) j
  have hit := ControlGate.compile data const inputs test
  exact activate ((masked (hit ξ) (hit η) kind).mono
    (polynomial big size width keys table bound v)) pick

def extent (s c : Nat) := s+(2+c)*2

def trials (K a : Nat) := (K^2*a)^2

theorem capacity (big : 2 ≤ K) (l : a ≤ K^c) (s) : trials K a ≤ K^(extent s c) := by
  have p : Gate.Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  have t : Gate.Bound K c a := ⟨l⟩
  exact Nat.le_trans (((p.prod t).exp 2).le)
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) (Nat.le_add_left _ _))

def count (K H c v d s : Nat) := Prepare.copiesFor H (K^power c v d (extent s c))

theorem payment (big : 2 ≤ K) (span : H ≤ K^l) (c v d s) :
    1 ≤ count K H c v d s ∧ count K H c v d s ≤ K^(power c v d (extent s c)+l+1) :=
  Prepare.pay big span (Nat.le_refl _)

/-! ## Preparation at the least joint return in an actual reduced solution -/

/-- The trial readings use the shifted reduced word itself. Neither the clock
nor a table of answers for the return tests is an input. The reference length
depends only on shared bounds and can be used for every model of that size. -/
theorem operands {gen : Fin 2 → Fin n}
    (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) (table : h ≤ d*ceilLog K)
    (simple : SimpleQuotients.NonabelianSimple T) (ready : ModelProbes.Ready T K c Y₀)
    (ore : Mixed.Ore T) (cls : ClassWidth v)
    (sch : Projective.Schreier) (jointly : Reduce.Separating G gen K)
    (cat : Catalogue.Ready lab O) (fam : Family J A)
    (sol : Solution S R J (Rest J A) req V) (unit : Prepare.Identity J (Rest J A) req)
    (stock : Stock (context S J (Rest J A) req V H) place Y₀ I) (record : Record J I B)
    (w : Wire I h (fun x => bit x = true)) (ξ η : Fin a) :
    ∃ time, Package S R J A place (Y₀ ξ) (Y₀ η) V bit (trials K a) time (count K H c v d s) := by
  obtain ⟨interval,_,D,dec,model⟩ := ready
  obtain ⟨C,le,data⟩ := model.reader
  have size := capacity big (Nat.le_trans data.count le) s
  have more : K^s ≤ K^(extent s c) := Nat.pow_le_pow_right
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) (Nat.le_add_right _ _)
  obtain ⟨time,t⟩ := finite jointly cat big place model.invariant ξ η (evalPositive G S V)
  have clock : Clock place (evalPositive G S V) (Y₀ ξ) (Y₀ η) (trials K a) time := t
  have pr := cat.cases sch
  refine ⟨time,clock,Nat.le_add_right _ _,?_⟩
  intro j kind
  exact change cat.covers fam pr sol unit (automatic big size (Nat.le_trans width more)
    (Nat.le_trans keys more) table simple data model.invariant ore cls le stock record
    (selection fam pr) clock w j kind)

theorem commutator {gen : Fin 2 → Fin n}
    (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) (table : h ≤ d*ceilLog K)
    (simple : SimpleQuotients.NonabelianSimple T) (ready : ModelProbes.Ready T K c Y₀)
    (ore : Mixed.Ore T) (cls : ClassWidth v)
    (sch : Projective.Schreier) (jointly : Reduce.Separating G gen K)
    (cat : Catalogue.Ready lab O) (fam : Family J A)
    (sol : Solution S R J (Rest J A) req V) (unit : Prepare.Identity J (Rest J A) req)
    (stock : Stock (context S J (Rest J A) req V H) place Y₀ I) (record : Record J I B)
    (w : Wire I h (fun x => bit x = true)) (z : Fin a) :
    ∃ ξ η time, SimpleQuotients.comm T (Y₀ ξ) (Y₀ η) = Y₀ z ∧
      Package S R J A place (Y₀ ξ) (Y₀ η) V bit (trials K a) time (count K H c v d s) := by
  have word : ∃ ξ η, SimpleQuotients.comm T (Y₀ ξ) (Y₀ η) = Y₀ z := by
    obtain ⟨_,_,_,_,model⟩ := ready
    obtain ⟨_,_,data⟩ := model.reader
    exact data.comm z
  obtain ⟨ξ,η,h⟩ := word
  obtain ⟨t,p⟩ := operands big width keys table simple ready ore cls sch jointly cat fam
    sol unit stock record w ξ η
  exact ⟨ξ,η,t,h,p⟩

end SWP.Operands
