import SWP.S08OrbitComparisons.Branches.SingleSplitRows

/-! # The bounded sequence of table lookups has logarithmic depth -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World)
open SWP.Gate (Bound)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h k l m n p q r s t u v B C K H L M N R : Nat} {G : FinGroup n}
  {T : FinGroup m} {Y : Fin a → Fin m} {z₀ x y : Fin a} {ι Ω : Type} {I : Ω → ι → Bool}
  {V : World b c T Y z₀} {i j : Fin V.d} {z : Fin m} {S : Ω → Fin q → Fin m}
variable {F : Ω → Fin b} {Z : Ω → Fin a}
open SWP.CosetReader (product)
variable {U : Ω → Fin q → Fin m}
open SWP.Earlier (Orbit Catalogue)
open SWP.Schedule (Step)
open SWP.WordMerge (copies copies_length)
open SWP.ExtraCalls (Keys Variant)
open SWP.TwoLeaves (Ordinary Active Rest)
open SWP.LastTree (Response Top Solution)
variable {steps : List Step} {O : Fin s → Orbit G steps} {Z₀ : Keys O u} {fam : Fin u → Prop}
  {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m} {W : Fin l → Fin n}
  {U₀ : Dictionary 2 l} {P V₀ : PositiveWord l}
open SWP.AtRows (answer)
variable {w : PositiveWord c}
open SWP.LastTree (Family)
open SWP.Earlier (Prior)
open SWP.TempLabels (height)

structure Depth (K t h : Nat) : Prop where
  le : h ≤ t*DyadicCalendar.ceilLog K

theorem Depth.plus (a : Depth K e h) (b : Depth K f k) : Depth K (e+f) (h+k) := by
  constructor
  rw [Nat.add_mul]
  exact Nat.add_le_add a.le b.le

theorem Depth.up (a : Depth K e h) (big : 2 ≤ K) : Depth K (e+1) (h+1) := by
  apply a.plus
  constructor
  rw [Nat.one_mul]
  exact DyadicCalendar.ceilLog_positive big

theorem Depth.jump (a : Depth K e h) (big : 2 ≤ K) (b : Depth K t k) :
    Depth K (hop e t) (hop h k) := (a.up big).plus b

theorem Depth.rank (a : Depth K e h) (big : 2 ≤ K) (b : Depth K t k) :
    Depth K (rankDepth e t) (rankDepth h k) := by
  have c := ((a.plus b).up big).jump big b
  exact (((((c.up big).up big).up big).plus b).up big)

theorem Depth.labels (a : Depth K e h) (big : 2 ≤ K) (b : Depth K t k) :
    Depth K (labelDepth e t) (labelDepth h k) :=
  ((a.rank big b).jump big b).jump big b

theorem Depth.digit (a : Depth K e h) (big : 2 ≤ K) (b : Depth K t k) :
    Depth K (digitDepth e t) (digitDepth h k) :=
  (((a.jump big b).labels big b).jump big b).jump big b

theorem Depth.inner (a : Depth K e h) (big : 2 ≤ K) (b : Depth K t k) :
    Depth K (innerDepth e t) (innerDepth h k) :=
  ((a.jump big b).jump big b).jump big b

theorem tables_depth (big : 2 ≤ K) (bits : k ≤ t*DyadicCalendar.ceilLog K) :
    Depth K (8*t+12) (height k) :=
  ⟨TempLabels.logarithmic big bits⟩

/-! ## Polynomial signed length including both selection gates -/

def queryPower (d e u t level) := d + (8*level + TwoEnds.basePower e u t)

theorem query_bound (big : 2 ≤ K) (probes : a ≤ K^d) (size : C ≤ K^e)
    (scale : v ≤ K^u) (bits : k ≤ t*DyadicCalendar.ceilLog K) (depth : Depth K f h) :
    Bound K (queryPower d e u t f) (queryCost a C v k h) := by
  have b : Bound K d a := ⟨probes⟩
  exact b.prod ⟨ControlGate.price_poly big depth.le (TwoEnds.base_bound big size scale bits).le⟩

def pricePower (d e u t f r) :=
  r + queryPower d e u t (digitDepth f t) +
    (e + (queryPower d e u t (innerDepth f t)+0+1)) + 1

theorem price_bound (big : 2 ≤ K) (probes : a ≤ K^d) (size : C ≤ K^e)
    (scale : v ≤ K^u) (bits : k ≤ t*DyadicCalendar.ceilLog K)
    (depth : Depth K f h) (digits : p ≤ K^r) :
    Bound K (pricePower d e u t f r) (price a C v k h p) := by
  have pow : Bound K r p := ⟨digits⟩
  have count : Bound K e C := ⟨size⟩
  have one : Bound K 0 1 := Bound.num big (by decide)
  have x := query_bound big probes size scale bits (depth.digit big ⟨bits⟩)
  have y := query_bound big probes size scale bits (depth.inner big ⟨bits⟩)
  exact (pow.prod x).plus (count.prod (y.plus one big)) big

def copiesPower (d e u t f r s l) :=
  TempLabels.lengthPower e u t s (pricePower d e u t f r) + l

theorem copies_bound (big : 2 ≤ K) (probes : a ≤ K^d) (size : C ≤ K^e)
    (scale : v ≤ K^u) (bits : k ≤ t*DyadicCalendar.ceilLog K)
    (depth : Depth K f h) (digits : p ≤ K^r) (families : b ≤ K^s) (span : H ≤ K^l) :
    Bound K (copiesPower d e u t f r s l) (repetitions a b C v k h p H) := by
  have rate := price_bound big probes size scale bits depth digits
  have b₀ : Bound K (TempLabels.lengthPower e u t s (pricePower d e u t f r))
      (b*TempLabels.twice C v k (price a C v k h p)) :=
    ⟨TempLabels.length_bound big size scale bits families rate.le⟩
  exact b₀.prod ⟨span⟩

section
open SWP.AltInvert (Correct Small expand evaluate)
variable {I₀ : Dictionary 2 l}

/-! ## Reusing stored companions and bounding every expanded variant -/

def companion (I : Dictionary 2 l) (w : PositiveWord l) := expand I (Transport.rev w)

theorem reversal {V W : Fin l → Fin n} (e : ∀ i, V i = G.inv (W i)) (w) :
    evalPositive G V (Transport.rev w) = G.inv (evalPositive G W w) := by
  induction w with
  | nil => exact (inv_one G).symm
  | cons i w ih =>
    rw [Transport.rev,word_eval_append,ih,evalPositive,evalPositive,G.mul_one,e,
      evalPositive,inv_mul_rev]

theorem stored {S : Fin 2 → Fin n} (h : Correct G S U₀ I₀) (w) :
    evalPositive G S (companion I₀ w) = G.inv (evalPositive G S (expand U₀ w)) := by
  rw [companion,evaluate,evaluate]
  exact reversal h _

structure Paid (U I : Dictionary 2 l) (M : Nat) (w : PositiveWord l) : Prop where
  length : (expand U w).length ≤ M
  inverse : (companion I w).length ≤ M
  works : ∀ {n} (G : FinGroup n) (S : Fin 2 → Fin n), Correct G S U I →
    evalPositive G S (companion I w) = G.inv (evalPositive G S (expand U w))

theorem paid (u : Small U₀ L) (inv : Small I₀ L) (p : P.length ≤ M) :
    Paid U₀ I₀ (M*L) P := by
  refine ⟨Nat.le_trans (AltInvert.expand_length u P) (Nat.mul_le_mul_right L p),
    Nat.le_trans (AltInvert.expand_length inv _) ?_,fun _ _ h => stored h _⟩
  rw [Transport.cost]
  exact Nat.mul_le_mul_right L p

structure Solved (W : Fin l → Fin n) (U I : Dictionary 2 l) (Z : Keys O u)
    (fam : Fin u → Prop) (req : Fin N → ∀ x, Fin (O x).m) (V : PositiveWord l) (M : Nat) : Prop where
  reference : Paid U I M V
  words : ∀ j, ∃ P, Variant U P V ∧ Paid U I M P ∧
    Response Z fam (Top Z fam) (req j) (ExtraCalls.diff G W P V)

theorem pay (u : Small U₀ L) (inv : Small I₀ L) (p : V₀.length ≤ M)
    (a : Solution W U₀ Z₀ fam req V₀) :
    Solved W U₀ I₀ Z₀ fam req V₀ (M*L) := by
  refine ⟨paid u inv p,?_⟩
  intro j
  obtain ⟨P,v,e⟩ := a j
  exact ⟨P,v,paid u inv (Nat.le_trans (Nat.le_of_eq v.1.length) p),e⟩

/-! ## The reduced family with a polynomial cost at one split -/

def exponent (span length width count row : Nat) :=
  (length+span+1+width) + (count+row) + 1

theorem split_cost {i j D₀ : Nat} (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (width : V₀.length ≤ K^e) (count : M ≤ K^i) (row : D₀ ≤ K^j)
    (a : P.length ≤ (copies V₀ (Prepare.copiesFor H L)).length + M*D₀) :
    P.length ≤ K^exponent c d e i j := by
  have h : Bound K (d+c+1) (Prepare.copiesFor H L) := ⟨(Prepare.pay big span length).2⟩
  have w : Bound K e V₀.length := ⟨width⟩
  have s : Bound K i M := ⟨count⟩
  have y : Bound K j D₀ := ⟨row⟩
  rw [copies_length] at a
  exact Nat.le_trans a ((h.prod w).plus (s.prod y) big).le

theorem split {i j D₀ F : Nat} {given : Fin F → ∀ x, Fin (O x).m}
    (cat : Catalogue O) (family : Family Z₀ fam)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut false) given V₀)
    (unit : Prepare.Identity Z₀ (Ordinary Z₀ tag fam cut false) given)
    (control : ∀ j, Prepare.Control Z₀ (Ordinary Z₀ tag fam cut false)
      (side Z₀ fam tag cut false) given (evalPositive G W V₀) H L (req j))
    (rows : ∀ P, Headers W U₀ Z₀ fam tag cut req P (copies V₀ (Prepare.copiesFor H L)) →
      ∃ R, Rows W Z₀ fam req P (copies V₀ (Prepare.copiesFor H L)) D₀
        (branch Z₀ fam tag cut true) G.one R M)
    (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (width : V₀.length ≤ K^e) (count : M ≤ K^i) (row : D₀ ≤ K^j)
    (blocks : Small U₀ B) (inverses : Small I₀ B) :
    ∃ V, Solved W U₀ I₀ Z₀ (Rest Z₀ fam) req V (K^exponent c d e i j*B) := by
  obtain ⟨P,a⟩ := headers family pr sol unit control
  obtain ⟨R,r⟩ := rows P a
  obtain ⟨v,b⟩ := solve cat family.closed a r
  exact ⟨_,pay blocks inverses (split_cost big span length width count row b) v⟩

theorem degenerate {dir : Bool}
    (all : ∀ u, Active Z₀ fam u → cut.answer (tag u) = dir)
    (sol : Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut dir) req V₀)
    (width : V₀.length ≤ K^e) (blocks : Small U₀ B) (inverses : Small I₀ B) :
    Solved W U₀ I₀ Z₀ (Rest Z₀ fam) req V₀ (K^e*B) :=
  pay blocks inverses width (single all sol)

/-! ## Canonical spellings of uniform width from the probe diameter -/

def entry (T : FinGroup m) (Y : Fin a → Fin m) (u : Fin p → Fin a) :=
  product T (fun i => Y (u i)) (Catalog.points p)

theorem restrict_product (T : FinGroup m) (Y : Fin a → Fin m) (u : Fin p → Fin a)
    (x) (l : List (Fin p)) :
    product T (fun i => Y (Coord.extend u x i)) (Catalog.expand l (fun j => [Catalog.up j])) =
      product T (fun i => Y (u i)) l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    change T.mul (Y (Coord.extend u x i.castSucc)) _ = T.mul (Y (u i)) _
    rw [Coord.extend_old]
    exact congrArg _ ih

theorem entry_push (T : FinGroup m) (Y : Fin a → Fin m) (u : Fin p → Fin a) (x) :
    entry T Y (Coord.extend u x) = T.mul (Y x) (entry T Y u) := by
  unfold entry
  change T.mul (Y (Coord.extend u x (Fin.last p))) _ = _
  rw [Coord.extend_last]
  exact congrArg _ (restrict_product T Y u x (Catalog.points p))

theorem encode_word (T : FinGroup m) (Y : Fin a → Fin m) (w : PositiveWord a) :
    ∃ u : Fin w.length → Fin a, entry T Y u = evalPositive T Y w := by
  induction w with
  | nil => exact ⟨fun i => Fin.elim0 i,rfl⟩
  | cons x w ih =>
    obtain ⟨u,e⟩ := ih
    exact ⟨Coord.extend u x,(entry_push T Y u x).trans (congrArg (T.mul (Y x)) e)⟩

theorem spelling (d : Mixed.Data T Y C) (z) :
    ∃ u : Fin C → Fin a, entry T Y u = z := by
  obtain ⟨w,len,e⟩ := d.spell z
  obtain ⟨v,size,h⟩ := Cycles.pad d.unit len
  subst C
  obtain ⟨u,f⟩ := encode_word T Y v
  exact ⟨u,f.trans (h.trans e)⟩

theorem spell_all (d : Mixed.Data T Y C) (z : Fin N → Fin B → Fin m) :
    ∃ u : Fin N → Fin B → Fin C → Fin a, ∀ j i, entry T Y (u j i) = z j i := by
  apply CosetWords.finite_selection (fun j (u : Fin B → Fin C → Fin a) => ∀ i, entry T Y (u i) = z j i)
  intro j
  exact CosetWords.finite_selection (fun i u => entry T Y u = z j i) (fun i => spelling d _)

end

end SWP.OneSplit
