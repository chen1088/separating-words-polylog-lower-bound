import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S05SimpleGroups.BooleanCircuits

/-! # Logarithmic-depth readers for alternating factor positions

The alternating reader in `AlternatingReader` supplies polynomial signed words.  This
module adds the different assertion needed by Lemma 7.10: one-hot Boolean
formulas for each factor value, with bounded operand length and logarithmic
depth.  Ranks use the parallel counter in `BooleanCircuits`; prefix signs use a
balanced XOR tree; a final parallel selection identifies the corrected
insertion.
-/
namespace SWP.Alt

open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Cycles
open SWP.Support (Action)
open SWP.DyadicCalendar (ceilLog)

variable {n a d k u v l b r t p q h N : Nat} {G : FinGroup n} {A : Action G d} {S : Fin a → Fin n}
  {F : Fin n → Fin n}

/-- The environment of signed words in all constants and one variable. -/
def wireEnv (G : FinGroup n) : Fin n → Wires.Env (n+1) :=
  fun x => ⟨n,G,assign x⟩

/-- A fixed-cost word gives an atomic equality test against a constant. -/
theorem fixed_value_wire (fixed : FixedCost G u F) (z : Fin n) :
    Wires.Wire (wireEnv G) (u+1) 0 (fun x => F x = z) := by
  obtain ⟨w,len,ok⟩ := fixed
  apply (Wires.equal (wireEnv G) (p:=w) (q:=lit z)
    (Nat.le_trans len (Nat.le_add_right u 1)) (Nat.le_add_left 1 u)).congr
  intro x
  change value G x w = value G x (lit z) ↔ F x = z
  rw [ok x,lit_value]

/-- The common operand bound for all atomic alternating observations. -/
def positionWireCost (d : Nat) := d^pairCost*3+1

/-- A numeric comparison of two images is one equality test after the
polynomial alternating lookup. -/
theorem Basis.comparison_wire (base : Basis A S) (i j : Fin d) :
    Wires.Wire (wireEnv G) (positionWireCost d) 0
      (fun x => (A.act x j).val < (A.act x i).val) := by
  obtain ⟨z,live⟩ := base.live
  let F : Fin n → Fin n := fun y =>
    if (A.act y j).val < (A.act y i).val then z else G.one
  have cost : Cost G S (d^pairCost) F := by
    apply base.paired i j
    intro x y ex ey
    dsimp only [F]
    rw [ex,ey]
  apply (fixed_value_wire cost.plain z).congr
  intro x
  dsimp only [F]
  by_cases lt : (A.act x j).val < (A.act x i).val
  · rw [ite_eq_left lt]
    exact ⟨fun _ => lt,fun _ => rfl⟩
  · rw [ite_eq_right lt]
    exact ⟨fun e => (live e.symm).elim,fun h => (lt h).elim⟩

/-- Depth of every value test for one insertion rank. -/
def rankWireDepth (k : Nat) := 1+42*k+13

/-- Parallel comparison and carry-save counting reads every rank value. -/
theorem Basis.rank_wire (base : Basis A S) (i : Fin d) (fit : d ≤ 2^k)
    (r : Fin d) :
    Wires.Wire (wireEnv G) (positionWireCost d) (rankWireDepth k)
      (fun x => label A i x = r) := by
  let P : Fin d → Fin n → Prop := fun j x =>
    j.val < i.val ∧ (A.act x j).val < (A.act x i).val
  have pieces : ∀ j, Wires.Wire (wireEnv G) (positionWireCost d) 1 (P j) := by
    intro j
    by_cases early : j.val < i.val
    · apply (base.comparison_wire i j).mono (Nat.zero_le 1) |>.congr
      intro x
      exact ⟨fun lt => ⟨early,lt⟩,fun h => h.2⟩
    · apply (Wires.fixed (wireEnv G) _ 0 False).congr
      intro x
      exact ⟨False.elim,fun h => (early h.1).elim⟩
  have count := Wires.exact_count (E:=wireEnv G) fit pieces
    (fun x => inferInstance) r.val
  apply count.congr
  intro x
  change (@coreCard d (fun j => P j x) _) = r.val ↔ label A i x = r
  rw [← position_card,← rank_eq]
  exact ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩

/-- Depth of one value of an insertion-sign bit. -/
def tagWireDepth (k : Nat) := rankWireDepth k+1+k+2

/-- Read the sign indexed by an insertion rank in parallel over all ranks. -/
theorem Basis.tag_wire (base : Basis A S) (tags : Signs d) (j : Fin d)
    (fit : d ≤ 2^k) :
    Wires.Bit (wireEnv G) (positionWireCost d) (tagWireDepth k)
      (fun x => tags j (label A j x)) := by
  let P : Fin d → Fin n → Prop := fun r x =>
    label A j x = r ∧ tags j r = true
  have branches : ∀ r, Wires.Wire (wireEnv G) (positionWireCost d)
      (rankWireDepth k+1) (P r) := by
    intro r
    by_cases bit : tags j r = true
    · apply (base.rank_wire j fit r).mono (Nat.le_add_right _ 1) |>.congr
      intro x
      exact ⟨fun e => ⟨e,bit⟩,fun h => h.1⟩
    · apply (Wires.fixed (wireEnv G) _ (rankWireDepth k) False).congr
      intro x
      exact ⟨False.elim,fun h => (bit h.2).elim⟩
  apply (Wires.any fit branches).congr
  intro x
  constructor
  · rintro ⟨r,eq,bit⟩
    change tags j (label A j x) = true
    rw [eq]
    exact bit
  · intro bit
    exact ⟨label A j x,rfl,bit⟩

/-- Boolean parity of a list of observed bits. -/
def listParity {α Ω : Type} (D : α → Ω → Bool) (x : Ω) : List α → Bool
  | [] => false
  | i::xs => Bool.xor (D i x) (listParity D x xs)

theorem listParity_append {α Ω : Type} (D : α → Ω → Bool) (x : Ω) (xs ys : List α) :
    listParity D x (xs++ys) = Bool.xor (listParity D x xs) (listParity D x ys) := by
  induction xs with
  | nil =>
    change listParity D x ys = Bool.xor false (listParity D x ys)
    cases listParity D x ys <;> rfl
  | cons i xs ih =>
    change Bool.xor (D i x) (listParity D x (xs++ys)) =
      Bool.xor (Bool.xor (D i x) (listParity D x xs)) (listParity D x ys)
    rw [ih]
    cases D i x <;> cases listParity D x xs <;> cases listParity D x ys <;> rfl

/-- A balanced fan-in-two XOR tree, costing five formula levels per layer. -/
theorem parity_list {α Ω : Type} {l t h : Nat} {E : Ω → Wires.Env l}
    {D : α → Ω → Bool} (bits : ∀ i, Wires.Bit E t h (D i))
    (xs : List α) (fit : xs.length ≤ 2^k) :
    Wires.Bit E t (h+5*k+1) (fun x => listParity D x xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      apply (Wires.fixed E t h False).congr
      intro x
      exact ⟨False.elim,fun e => Bool.noConfusion e⟩
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        apply (bits i).bump 1 |>.congr
        intro x
        change D i x = true ↔ Bool.xor (D i x) false = true
        cases D i x <;> rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    have left := ih ys le
    have right := ih zs ri
    rw [Nat.mul_succ 5]
    apply (left.xor right).congr
    intro x
    change Bool.xor (listParity D x ys) (listParity D x zs) = true ↔
      listParity D x (ys++zs) = true
    rw [listParity_append]

/-- The indices below `p`, from newest to oldest. -/
def below (d : Nat) : Nat → List (Fin d)
  | 0 => []
  | p+1 => if h : p < d then ⟨p,h⟩::below d p else below d p

theorem below_length (d p : Nat) (le : p ≤ d) : (below d p).length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [below,dite_eq_left (Nat.lt_of_succ_le le),List.length_cons,
      ih (Nat.le_of_succ_le le)]

theorem listParity_below (A : Action G d) (tags : Signs d) (x : Fin n)
    (p : Nat) (le : p ≤ d) :
    listParity (fun j y => tags j (label A j y)) x (below d p) = carry A tags x p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    let i : Fin d := ⟨p,Nat.lt_of_succ_le le⟩
    rw [below,dite_eq_left i.isLt]
    change Bool.xor (tags i (label A i x))
      (listParity (fun j y => tags j (label A j y)) x (below d p)) = carry A tags x (p+1)
    rw [ih (Nat.le_of_succ_le le),carry_step A tags x i]

/-- Depth of an equality test for a prefix parity. -/
def carryWireDepth (k : Nat) := tagWireDepth k+5*k+2

/-- Balanced XOR computes either value of every prefix parity. -/
theorem Basis.carry_wire (base : Basis A S) (tags : Signs d) (p : Nat)
    (le : p ≤ d) (fit : d ≤ 2^k) (b : Bool) :
    Wires.Wire (wireEnv G) (positionWireCost d) (carryWireDepth k)
      (fun x => carry A tags x p = b) := by
  have fitBelow : (below d p).length ≤ 2^k := by
    rw [below_length d p le]
    exact Nat.le_trans le fit
  have bits := parity_list (E:=wireEnv G) (t:=positionWireCost d)
    (fun j => base.tag_wire tags j fit) (below d p) fitBelow
  have positive : Wires.Wire (wireEnv G) (positionWireCost d) (tagWireDepth k+5*k+1)
      (fun x => carry A tags x p = true) := by
    apply bits.congr
    intro x
    change listParity (fun j y => tags j (label A j y)) x (below d p) = true ↔
      carry A tags x p = true
    rw [listParity_below A tags x p le]
  cases b with
  | false =>
    apply positive.neg.congr
    intro x
    cases carry A tags x p <;> decide
  | true =>
    apply positive.mono (Nat.le_add_right _ 1)

/-- Depth of a one-hot test for any value of any padded factor. -/
def factorWireDepth (k N : Nat) := rankWireDepth k+carryWireDepth k+3+N+2

variable {tags : Signs d} {τ : Support.Flip d} {L : Fin d → Fin n → Fin n}

/-- One fixed padded factor has a one-hot logarithmic-depth reader. -/
theorem Stages.factor_wire (h : Stages A tags τ L) (base : Basis A S)
    {z : Column n a} (hz : z ∈ columns ys L d) (v : Fin a)
    (fit : d ≤ 2^k) (few : n ≤ 2^N) :
    Wires.Wire (wireEnv G) (positionWireCost d) (factorWireDepth k N)
      (fun x => z x = v) := by
  obtain ⟨i,g,_,e⟩ := member (Nat.le_refl d) hz
  let R := rankWireDepth k
  let C := carryWireDepth k
  let P : Fin n → Fin n → Prop := fun y x =>
    label A i x = label A i y ∧ carry A tags x i.val = carry A tags y i.val ∧
      g (L i y) = v
  have branches : ∀ y, Wires.Wire (wireEnv G) (positionWireCost d) (R+C+3) (P y) := by
    intro y
    have rank : Wires.Wire (wireEnv G) (positionWireCost d) (R+C+1)
        (fun x => label A i x = label A i y) :=
      (base.rank_wire i fit (label A i y)).mono (by
        dsimp only [R,C]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have parity : Wires.Wire (wireEnv G) (positionWireCost d) (R+C+1)
        (fun x => carry A tags x i.val = carry A tags y i.val) :=
      (base.carry_wire tags i.val (Nat.le_of_lt i.isLt) fit
        (carry A tags y i.val)).mono (by
          dsimp only [R,C]
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have target : Wires.Wire (wireEnv G) (positionWireCost d) (R+C+1)
        (fun _ => g (L i y) = v) := Wires.fixed _ _ (R+C) _
    exact rank.and3 parity target
  rw [factorWireDepth]
  apply (Wires.any few branches).congr
  intro x
  constructor
  · rintro ⟨y,hr,hc,hv⟩
    have same : L i x = L i y := by
      apply base.alt.faithful
      intro j
      rw [h,h,stage,stage,hr,hc]
    rw [e x,same]
    exact hv
  · intro value
    exact ⟨x,rfl,rfl,(e x).symm.trans value⟩

/-- Lemma 7.10, natural case.  The original padded factors and their signed
word bounds are retained, and every value of every factor additionally has a
bounded-depth one-hot formula over polynomial-length equality tests. -/
theorem factor_position_readers (big : 10 ≤ d) (alt : Alternating A)
    (list : Listing A S) (fit : d ≤ 2^k) (few : n ≤ 2^N) :
    ∃ xs : List (Column n a), xs.length = d^2 ∧ a ≤ d^4 ∧
      (∀ x, evalPositive G S (row xs x) = x) ∧
      (∀ z ∈ xs, ∀ f : Fin a → Fin n,
        FixedCost G (d^readerCost) (fun x => f (z x))) ∧
      ∀ z ∈ xs, ∀ v : Fin a,
        Wires.Wire (wireEnv G) (positionWireCost d) (factorWireDepth k N)
          (fun x => z x = v) := by
  have base : Basis A S := ⟨big,alt,list⟩
  obtain ⟨tags,τ,L,ok,h⟩ := plan base
  obtain ⟨ys,len,hv⟩ := base.spellings
  refine ⟨columns ys L d,(columns_size len L (Nat.le_refl d)).trans (Nat.pow_two d).symm,
    base.alphabet,fun x => (columns_value hv L (Nat.le_refl d) x).trans (h.value alt ok x),
    fun _ hz => h.factor base hz,?_⟩
  intro z hz v
  exact h.factor_wire base hz v fit few

/-- Both the degree and the alternating group order are bounded by `Q`, so the
reader depth is explicitly `O(log Q)`. -/
theorem factor_position_readers_log (big : 10 ≤ d) (alt : Alternating A)
    (list : Listing A S) {Q : Nat} (degree : d ≤ Q) (order : n ≤ Q) :
    ∃ xs : List (Column n a), xs.length = d^2 ∧ a ≤ d^4 ∧
      (∀ x, evalPositive G S (row xs x) = x) ∧
      (∀ z ∈ xs, ∀ f : Fin a → Fin n,
        FixedCost G (d^readerCost) (fun x => f (z x))) ∧
      ∀ z ∈ xs, ∀ v : Fin a,
        Wires.Wire (wireEnv G) (positionWireCost d)
          (factorWireDepth (ceilLog Q) (ceilLog Q)) (fun x => z x = v) := by
  have fit : d ≤ 2^(ceilLog Q) := Nat.le_trans degree (DyadicCalendar.ceilLog_spec Q).1
  have few : n ≤ 2^(ceilLog Q) := Nat.le_trans order (DyadicCalendar.ceilLog_spec Q).1
  exact factor_position_readers big alt list fit few

end SWP.Alt
