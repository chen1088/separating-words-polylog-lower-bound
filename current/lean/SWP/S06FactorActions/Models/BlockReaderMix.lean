import SWP.S06FactorActions.Models.BlockReaderRule

/-! # Testing a Gram address with two balanced conjunctions -/

namespace SWP.BlockReader
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat dot unit dot_congr unit_dot)
open SWP.Rank (mv mv_unit)
open SWP.Coefficients (EqV dot_add act matrix)
open SWP.MatrixReader (Same FieldAlphabet)
open SWP.CosetReader (Value Lookup Wire level)
variable {R : Type} [Field R] {a b c d e f h k l n q r t u v w : Nat} {G : FinGroup n}
  {X : Fin n → Mat R r} {g p z : Fin n} {M : Mat R l} {x y : Vec R r}

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}

theorem code_ext {a q} {f g : Fin a → Fin q} (h : ∀ i, f i = g i) :
    SimultaneousLinear.code q a f = SimultaneousLinear.code q a g := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [SimultaneousLinear.code,SimultaneousLinear.code,h (Rank.first a),ih (f:=fun i => f i.succ) (g:=fun i => g i.succ)
      (fun _ => h _)]

omit [Field R] in
theorem address_ext {A C : Mat R l} (e : Same A C) (label : R → Fin q) :
    record label A = record label C :=
  code_ext (fun i => code_ext (fun j => congrArg label (e i j)))

def Queries (I : Ω → ι → Bool) (d : Nat) (G : FinGroup n) (X : Fin n → Mat R r)
    (P T : Ω → Fin n) :=
  ∀ a b x y, Value I d (fun w => query G X (P w) (T w) a b x y)

theorem Queries.address (c : Queries I h G X P T) (alpha : Alphabet R q label)
    (B : Block R r) :
    Value I (h+2+2) (fun w => BlockReader.address B G X label (P w) (T w)) := by
  let f := BlockReader.address B G X label
  intro i
  rcases find (f:=f) i with ⟨p,g,e⟩|no
  · have fit : B.size ≤ 2^2 := B.small
    have test (j l) : Wire I h (fun w => B.gram G X (P w) (T w) j l = B.gram G X p g j l) :=
      c (B.port j) (B.port l) (B.dual j) (B.col l) _
    have eq := CosetReader.all fit (fun j => CosetReader.all fit (test j))
    exact eq.congr (fun w => ⟨fun a => (address_ext a label).trans e,
      fun a => read_record alpha (a.trans e.symm)⟩)
  exact (Wire.constant I _ False).congr (fun w => ⟨False.elim,fun a => no _ _ a⟩)

def tableDepth (h k : Nat) := h+2+2+1+k*16

theorem address_size (le : q ≤ 2^k) (small : l ≤ 4) :
    (q^l)^l ≤ 2^(k*16) := by
  have e := Nat.pow_le_pow_left (Nat.pow_le_pow_left le l) l
  rw [← Nat.pow_mul 2,← Nat.pow_mul 2,Nat.mul_assoc] at e
  exact Nat.le_trans e (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k
    (Nat.mul_le_mul small small)))

theorem Queries.lookup (c : Queries I h G X P T) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (B : Block R r) :
    Lookup I (tableDepth h k) (fun w => BlockReader.address B G X label (P w) (T w)) :=
  (c.address alpha B).lookup (CosetReader.fin_cover _) (address_size le B.small)

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}

/-! ## Updating a query through one rank-four correction -/

def mixed (G : FinGroup n) (X : Fin n → Mat R r) (p g z : Fin n) (a b : Port)
    (x y : Vec R r) :=
  dot (row G X (place G p g a) x) (mv (X z) (mv (X (place G p g b)) y))

def patch (B : Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (p g : Fin n) (M : Mat R B.size) (a b : Port) (x y : Vec R r) :=
  query G X p g a b x y + dot (fun i => query G X p g a (B.port i) x (B.col i))
    (mv M (fun j => query G X p g (B.port j) b (B.dual j) y))

theorem mix_eq {M : Mat R B.size}
    (e : Same (X z) (matrix (B.F G X p g) (B.K G X p g) M)) (a b x y) :
    mixed G X p g z a b x y = patch B G X p g M a b x y := by
  let u := row G X (place G p g a) x
  let v := mv (X (place G p g b)) y
  change dot u (mv (X z) v) = _
  rw [dot_congr (EqV.refl _) (moves e v),Coefficients.act,dot_add,
    Coefficients.dot_transpose (B.F G X p g),Pairing.dot_comm (mv M _)]
  apply congrArg (dot u v + ·)
  exact dot_congr (fun i => Pairing.dot_comm _ _) (EqV.refl _)

def dotDepth (h k u : Nat) := h+level k + u*level k

variable [DecidableEq R]

theorem dot_gate (K : FieldAlphabet R k) (fit : l ≤ 2^u)
    {x y : Ω → Vec R l} (p : ∀ i, Value I h (fun w => x w i))
    (q : ∀ i, Value I h (fun w => y w i)) :
    Value I (dotDepth h k u) (fun w => dot (x w) (y w)) :=
  K.total_gate (f:=fun w i => x w i * y w i) (fun i => K.gate (p i) (q i) (· * ·)) fit

def stepDepth (h k : Nat) := dotDepth (dotDepth (tableDepth h k) k 2) k 2 + level k

theorem dot_mono (h k u) : h ≤ dotDepth h k u :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem table_mono (h k) : h ≤ tableDepth h k :=
  Nat.le_trans (Nat.le_add_right h 5) (Nat.le_add_right _ _)

theorem step_mono (h k) : h ≤ stepDepth h k :=
  Nat.le_trans (table_mono h k) (Nat.le_trans (dot_mono _ _ _)
    (Nat.le_trans (dot_mono _ _ _) (Nat.le_add_right _ _)))

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}
variable [DecidableEq R]

/-! ## Constant-width field arithmetic for one step and its inverse -/

theorem Queries.mix (c : Queries I h G X P T) (K : FieldAlphabet R k)
    (alpha : Alphabet R q label) (le : q ≤ 2^k)
    (B : Block R r) (A : Address B q → Mat R B.size) {Z : Ω → Fin n}
    (e : ∀ w, Same (X (Z w)) (matrix (B.F G X (P w) (T w)) (B.K G X (P w) (T w))
      (A (BlockReader.address B G X label (P w) (T w))))) (a b x y) :
    Value I (stepDepth h k) (fun w => mixed G X (P w) (T w) (Z w) a b x y) := by
  let d := tableDepth h k
  let M := fun w => A (BlockReader.address B G X label (P w) (T w))
  let f := fun w i => query G X (P w) (T w) (B.port i) b (B.dual i) y
  let g := fun w i => query G X (P w) (T w) a (B.port i) x (B.col i)
  have mat (i j) : Value I d (fun w => M w i j) :=
    ((c.lookup alpha le B).map (fun v => A v i j)).value
  have v (i) : Value I d (fun w => f w i) := (c _ _ _ _).mono (table_mono h k)
  have product (i) : Value I (dotDepth d k 2) (fun w => mv (M w) (f w) i) :=
    dot_gate (u:=2) K B.small (x:=fun w => M w i) (y:=f) (mat i) v
  have left (i) : Value I (dotDepth d k 2) (fun w => g w i) :=
    (c _ _ _ _).mono (Nat.le_trans (table_mono h k) (dot_mono _ _ _))
  have delta := dot_gate (u:=2) K B.small (x:=g) (y:=fun w => mv (M w) (f w)) left product
  have bound := Nat.le_trans (table_mono h k) (Nat.le_trans (dot_mono _ k 2) (dot_mono _ k 2))
  have out := K.gate ((c a b x y).mono bound) delta (· + ·)
  exact out.congr (fun w => (mix_eq (e w) a b x y).symm)

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}

/-! ## Updating both pairings and the output factor in parallel -/

theorem query_left (rep : Rep G X) (p g z b x y)
    (f : place G (G.mul z p) g b = place G p g b) :
    mixed G X p g (G.inv z) .current b x y =
      query G X (G.mul z p) g .current b x y := by
  unfold query
  rw [f]
  change _ = dot (row G X (G.mul z p) x) _
  rw [dot_congr (rep.dual _ _ _) (EqV.refl _),read_row]
  rfl

theorem query_right (rep : Rep G X) (p g z a x y)
    (f : place G (G.mul z p) g a = place G p g a) :
    mixed G X p g z a .current x y = query G X (G.mul z p) g a .current x y := by
  unfold query
  rw [f]
  exact dot_congr (EqV.refl _) (rep.product _ _ _).symm

theorem entry (rep : Rep G X) (p g z i j) :
    mixed G X p g z .base .base (unit i) (unit j) = X z i j := by
  apply Eq.trans (dot_congr (rep.row_one (unit i)) ((rep.act_one (unit j)).map (X z)))
  rw [unit_dot,mv_unit]

variable [DecidableEq R]

theorem Queries.factor (c : Queries I h G X P T) (rep : Rep G X) (K : FieldAlphabet R k)
    (alpha : Alphabet R q label) (le : q ≤ 2^k) (L : Rule B G X label) (i j) :
    Value I (stepDepth h k) (fun w => X (L.step (P w) (T w)) i j) :=
  (c.mix K alpha le B L.front (Z:=fun w => L.step (P w) (T w))
    (fun w => (L.response (P w) (T w)).forward) .base .base (unit i) (unit j)).congr
      (fun w => entry rep (P w) (T w) _ _ _)

theorem Queries.next (c : Queries I h G X P T) (rep : Rep G X) (K : FieldAlphabet R k)
    (alpha : Alphabet R q label) (le : q ≤ 2^k) (L : Rule B G X label) :
    Queries I (stepDepth h k) G X (fun w => G.mul (L.step (P w) (T w)) (P w)) T := by
  let Z := fun w => L.step (P w) (T w)
  intro a b x y
  have left (u) := c.mix K alpha le B L.back (Z:=fun w => G.inv (Z w))
    (fun w => (L.response _ _).backward) .current u x y
  have right (u) := c.mix K alpha le B L.front (Z:=Z) (fun w => (L.response _ _).forward)
    u .current x y
  have fixed (a b) := (c a b x y).mono (step_mono h k)
  cases a <;> cases b
  · exact fixed .base .base
  · exact (right .base).congr (fun w => query_right rep _ _ _ _ _ _ rfl)
  · exact fixed .base .target
  · exact (left .base).congr (fun w => query_left rep _ _ _ _ _ _ rfl)
  · exact (Value.const I _ (dot x y)).congr (fun w =>
      (rep.invariant (G.mul (Z w) (P w)) x y).symm)
  · exact (left .target).congr (fun w => query_left rep _ _ _ _ _ _ rfl)
  · exact fixed .target .base
  · exact (right .target).congr (fun w => query_right rep _ _ _ _ _ _ rfl)
  · exact fixed .target .target

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}

/-! ## Initializing all query values from a matrix and its inverse -/

def Read (I : Ω → ι → Bool) (h : Nat) (X : Fin n → Mat R r) (T : Ω → Fin n) :=
  ∀ i j, Value I h (fun w => X (T w) i j)

def start (h k u : Nat) := dotDepth (dotDepth h k u) k u

variable [DecidableEq R]

theorem Read.scalar (p : Read I h X T) (K : FieldAlphabet R k) (fit : r ≤ 2^u) (x y) :
    Value I (start h k u) (fun w => dot x (mv (X (T w)) y)) := by
  have row (i) : Value I (dotDepth h k u) (fun w => mv (X (T w)) y i) :=
    dot_gate K fit (x:=fun w => X (T w) i) (y:=fun _ => y) (p i)
      (fun j => Value.const _ _ _)
  exact dot_gate K fit (x:=fun _ => x) (y:=fun w => mv (X (T w)) y)
    (fun i => Value.const _ _ _) row

theorem initial (rep : Rep G X) (K : FieldAlphabet R k) (fit : r ≤ 2^u) (p : Read I h X T)
    (b : Read I h X (fun w => G.inv (T w))) :
    Queries I (start h k u) G X (fun _ => G.one) T := by
  intro a c x y
  have right := p.scalar K fit (row G X G.one x) y
  have left : Value I (start h k u) (fun w => dot (row G X (T w) x) (mv (X G.one) y)) :=
    (b.scalar K fit x (mv (X G.one) y)).congr (fun w => (read_row G X (T w) _ _).symm)
  have base := Value.const I (start h k u) (dot (row G X G.one x) (mv (X G.one) y))
  cases a <;> cases c
  · exact base
  · exact base
  · exact right
  · exact base
  · exact base
  · exact right
  · exact left
  · exact left
  exact (Value.const I _ (dot x y)).congr (fun w => (rep.invariant (T w) x y).symm)

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}
variable {B' : Fin a → Block R r}

/-! ## Composing corrections from the last factor to the first -/

/-- The displayed product order is opposite the order of application.
Repeated indices are allowed. -/
structure Basis (G : FinGroup n) (X : Fin n → Mat R r)
    (B : Fin a → Block R r) (order : List (Fin a)) : Prop where
  cost : order.length ≤ r
  orth : ∀ i j, i ≠ j → Orthogonal (B i) (B j)
  separates : ∀ p g, (∀ i ∈ order, Matched (B i) G X p g) → p = g
  local_rule : ∀ i, Local (B i) G X

abbrev Program (B : Fin a → Block R r) (G : FinGroup n) (X : Fin n → Mat R r)
    (label : R → Fin q) := ∀ i, Rule (B i) G X label

variable {order : List (Fin a)}

theorem Basis.program (h : Basis G X B' order) (alpha : Alphabet R q label) :
    Nonempty (Program B' G X label) := by
  obtain ⟨f,_⟩ := Extract.choose (X:=fun i => Rule (B' i) G X label)
    (fun _ _ => True) (fun i => by
      obtain ⟨z⟩ := (h.local_rule i).rule alpha
      exact ⟨z,trivial⟩)
  exact ⟨f⟩

def run (L : Program B' G X label) (g : Fin n) : List (Fin a) → Fin n
  | [] => G.one
  | i::l => G.mul ((L i).step (run L g l) g) (run L g l)

theorem matched (b : Basis G X B' order) (rep : Rep G X)
    (L : Program B' G X label) (g : Fin n) (l : List (Fin a)) :
    ∀ i ∈ l, Matched (B' i) G X (run L g l) g := by
  induction l with
  | nil => exact fun _ e => nomatch e
  | cons i l ih =>
    intro j e
    have p := (L i).response (run L g l) g
    by_cases h : i = j
    · subst j
      exact p.aligns
    apply p.preserves rep (b.orth i j h)
    cases e with
    | head => exact (h rfl).elim
    | tail _ u => exact ih j u

theorem done (b : Basis G X B' order) (rep : Rep G X)
    (L : Program B' G X label) (g : Fin n) : run L g order = g :=
  b.separates _ _ (matched b rep L g order)

end

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}
variable {B' : Fin a → Block R r}

/-! ## A single fixed output list and uniform rank bound -/

abbrev Position (a : Nat) := Fin a × List (Fin a)

def positions : List (Fin a) → List (Position a)
  | [] => []
  | i::l => (i,l)::positions l

theorem count (l : List (Fin a)) : (positions l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def trim (r : Nat) (l : List (Fin a)) := if l.length ≤ r then l else []

theorem trim_length (r : Nat) (l : List (Fin a)) : (trim r l).length ≤ r := by
  by_cases h : l.length ≤ r
  · rw [trim,ite_eq_left h]; exact h
  rw [trim,ite_eq_right h]
  exact Nat.zero_le _

def factor (L : Program B' G X label) (g : Fin n) (i : Position a) :=
  (L i.1).step (run L g (trim r i.2)) g

theorem small_factor [DecidableEq R] (L : Program B' G X label) (g : Fin n) (i) :
    Restriction.Bound (X (factor L g i)) 4 :=
  ((L i.1).response _ _).bound

theorem product (L : Program B' G X label) (g : Fin n) (l : List (Fin a))
    (le : l.length ≤ r) : CosetReader.product G (factor L g) (positions l) = run L g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have d : l.length ≤ r := Nat.le_trans (Nat.le_succ _) le
    change G.mul ((L i).step (run L g (trim r l)) g)
      (CosetReader.product G (factor L g) (positions l)) = _
    rw [trim,ite_eq_left d,ih d]
    rfl

theorem Basis.product {order : List (Fin a)} (b : Basis G X B' order) (rep : Rep G X)
    (L : Program B' G X label) (g) :
    CosetReader.product G (factor L g) (positions order) = g :=
  (BlockReader.product L g order b.cost).trans (done b rep L _)

end

/-! ## Depth linear in the number of blocks -/

/-- Depth before the first block and at most 49k per successive block. -/
def budget (h k d : Nat) := h+d*(k*49)

theorem plus {x y z h} (p : x ≤ h+k*y) (q : z ≤ k*b) :
    x+z ≤ h+k*(y+b) := by
  rw [Nat.mul_add,← Nat.add_assoc]
  exact Nat.add_le_add p q

theorem table_cost (p : 0 < k) (h) : tableDepth h k ≤ h+k*21 := by
  have a : 5 ≤ k*5 := Nat.le_mul_of_pos_left _ p
  exact plus (Nat.add_le_add_left a h) (Nat.le_refl (k*16))

theorem dot_cost (p : 0 < k) (h) : dotDepth h k 2 ≤ h+k*12 := by
  have a := MatrixReader.gate_bound p
  have b := Nat.mul_le_mul_left 2 a
  rw [Nat.mul_comm 2 (k*4),Nat.mul_assoc] at b
  exact plus (Nat.add_le_add_left a h) b

theorem dot_twice (p : 0 < k) (h) : start h k 2 ≤ h+k*24 := by
  exact Nat.le_trans (dot_cost p _) (plus (dot_cost p h) (Nat.le_refl _))

theorem step_cost (p : 0 < k) (h) : stepDepth h k ≤ h+k*49 := by
  have a : start (tableDepth h k) k 2 ≤ h+k*45 :=
    Nat.le_trans (dot_twice p _) (plus (table_cost p h) (Nat.le_refl _))
  exact plus a (MatrixReader.gate_bound p)

theorem budget_step (p : 0 < k) (h d) :
    stepDepth (budget h k d) k ≤ budget h k (d+1) := by
  apply Nat.le_trans (step_cost p _)
  unfold budget
  rw [Nat.succ_mul,Nat.add_assoc]

theorem budget_mono (h k) (le : d ≤ r) : budget h k d ≤ budget h k r :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

section
open SWP.SimultaneousLinear (Alphabet record read_record code)
variable {B : Block R r} {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {P T : Ω → Fin n}
variable {B' : Fin a → Block R r}

/-! ## Reading the entire ordered factorization at a single depth -/

theorem Queries.mono (c : Queries I h G X P T) (p : h ≤ d) : Queries I d G X P T :=
  fun a b x y => (c a b x y).mono p

variable [DecidableEq R]

theorem state (rep : Rep G X) (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (L : Program B' G X label)
    (c : Queries I h G X (fun _ => G.one) T) (l : List (Fin a)) :
    Queries I (budget h k l.length) G X (fun w => run L (T w) l) T := by
  induction l with
  | nil =>
    have e : budget h k 0 = h := by rw [budget,Nat.zero_mul,Nat.add_zero]
    rw [List.length_nil,e]
    exact c
  | cons i l ih => exact (ih.next rep K alpha le (L i)).mono (budget_step pos _ _)

theorem output (rep : Rep G X) (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (L : Program B' G X label)
    (c : Queries I h G X (fun _ => G.one) T) (i : Position a) :
    Read I (budget h k (r+1)) X (fun w => factor L (T w) i) := by
  have p := state rep K alpha le pos L c (trim r i.2)
  intro j t
  exact (p.factor rep K alpha le (L i.1) j t).mono
    (Nat.le_trans (budget_step pos _ _) (budget_mono _ _ (Nat.succ_le_succ (trim_length _ _))))

theorem output_bits (rep : Rep G X) (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (L : Program B' G X label)
    (c : Queries I h G X (fun _ => G.one) T) (i : Position a) (j t) :
    Lookup I (budget h k (r+1)+1+k) (fun w => X (factor L (T w) i) j t) :=
  (output rep K alpha le pos L c i j t).lookup (K.cover _) K.le

end

end SWP.BlockReader
