import SWP.S08OrbitComparisons.Branches.TwoEndsTour

/-! # Testing a variable probe against a particular value -/

namespace SWP.TwoEnds
open SWP.PositiveWalk SWP.Counting
open SWP.Boundary (Stops Read Known)
open SWP.Support (Action)
open SWP.Transport (Universal)
variable {a b c d e f h k l m n p q r s t u v C K L N : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {ι : Type} {i j : Fin d}
  {x y : Fin a} {W : Fin c → PositiveWord b} {P V Z : PositiveWord b} {w w₁ : PositiveWord c}
  {side : Bool}
open SWP.AltInvert (Dictionary)
open SWP.LastTree (Solution)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Identity)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}

section
open ClassicalReader (Width Computes Separate)
open SimultaneousLinear (ClassWidth conjugates)

def leaf (C L : Nat) := L+L*(L+(C+L)+L)

theorem separate (p : Mixed.Data T Y C) (c : ClassicalReader.Constants T Y L)
    (cls : Width T L) : Separate T Y id (leaf C L) := by
  have a : Computes T Y C id := p.reads
  intro y z ne t
  obtain ⟨l,b,h⟩ := cls _ (fun e => ne ((SimpleQuotients.ratio_one T y z).mp e)) t
  have cv := a.mul (U:=fun _ => T.inv z) (v:=L) (c (T.inv z))
  obtain ⟨v,cost,e⟩ := ClassicalReader.class_word cv c l
  refine ⟨v,Nat.le_trans cost (Nat.le_trans (Nat.mul_le_mul_right _ b)
    (Nat.le_add_left _ _)),?_,?_⟩
  · intro x g
    rw [e]
    change conjugates T (T.mul (id x) (T.inv z)) l = t
    rw [g,h]
  intro x g
  rw [e]
  change conjugates T (T.mul (id x) (T.inv z)) l = T.one
  rw [g,T.mul_inv,ClassicalReader.class_one]

def lookupCost (C v k : Nat) := 4^k*leaf C (v*C)

theorem lookup (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (fit : a ≤ 2^k) (y z) :
    ∃ w : Mixed.Word a, w.length ≤ lookupCost C v k ∧
      Mixed.eval T Y (Y y) w = z ∧
      ∀ i, Y i ≠ Y y → Mixed.eval T Y (Y i) w = T.one := by
  obtain ⟨i,h⟩ := Boundary.live simple data
  have cls : Width T (v*C) := width T simple C data.order
  have c := ClassicalReader.constants (S:=Y) ⟨Y i,h,fun g => data.normal g i⟩ cls
  have size : (Catalog.points a).length ≤ 2^k := by rw [catalog_points_length]; exact fit
  obtain ⟨w,l,e,f⟩ := ClassicalReader.isolate ore (separate data c cls)
    (c.mono (Nat.le_add_right _ _)) _ size (Y y) z
  exact ⟨w,l,e _ rfl,fun j no => f j (Catalog.point j) (Ne.symm no) _ rfl⟩

theorem reading_mem (p : Mixed.Data T Y C) (F : Boundary.Frame d a) (i x) :
    ∃ j, Y j = F.read T Y i x := by
  by_cases e : i = F.point
  · exact ⟨_,(ite_eq_left e).symm⟩
  obtain ⟨j,h⟩ := p.unit
  exact ⟨j,h.trans (ite_eq_right e).symm⟩

end

section
open SWP.ControlGate (Board Place Values Spell Gated Confined Constants Masks Signals
  readCost price)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {X : Fin r → Scene W d T Y} {u₀ : Fin r → Fin m}
  {f₀ : Values O}

/-! ## Making the equality bits from signed scripts at the output point -/

def base (C v k : Nat) := lookupCost C v k*readCost 1 1

theorem signal (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (fit : a ≤ 2^k)
    (const : Constants Γ place Y 1) (word : Spell Γ 1 f₀)
    (hit : Confined Γ place f₀ u₀) (mem : ∀ x, ∃ i, Y i = u₀ x) (y) :
    Masks Γ place Y (base C v k) (fun x => u₀ x = Y y) := by
  intro z
  obtain ⟨w,len,yes,no⟩ := lookup simple data ore width fit y (Y z)
  have s := (const.on.read data word hit w).always
  refine ⟨_,s.mono (Nat.mul_le_mul_right _ len),?_⟩
  intro x _
  change (_ ∧ place.put x (Mixed.eval T Y (u₀ x) w) = _) ∨
    (_ ∧ place.put x (Mixed.eval T Y (u₀ x) w) = _)
  by_cases e : u₀ x = Y y
  · exact .inl ⟨e,by rw [e,yes]; rfl⟩
  obtain ⟨i,h⟩ := mem x
  have a := no i (fun g => e (h.symm.trans g))
  exact .inr ⟨e,by rw [← h,a,place.one]⟩

def trace (s : Stops w) : Fin (w.length+1) → PositiveWord c := Coord.extend s.left w

theorem valid (s : Stops w) (i) : Prefix (trace s i) w := by
  rcases Coord.split i with e | ⟨t,e⟩
  · rw [e,trace,Coord.extend_last]
    exact ⟨[],(Transport.tail _).symm⟩
  rw [e,trace,Coord.extend_old]
  exact (stops s t).1

theorem listed (s : Stops w) (h : Prefix w₁ w) : ∃ i, trace s i = w₁ := by
  obtain ⟨v,e⟩ := h
  cases v with
  | nil =>
    rw [Transport.tail] at e
    exact ⟨Fin.last _,(Coord.extend_last s.left w).trans e⟩
  | cons i v =>
    obtain ⟨j,a,_⟩ := s.covers _ _ _ e
    exact ⟨j.castSucc,(Coord.extend_old s.left w j).trans a⟩

def cut (W : Fin c → PositiveWord b) (V : PositiveWord b) (side : Bool) (u) :=
  if side then first W V u else last W V u

def refAt (P V : PositiveWord b) (side : Bool) := if side then P else V

theorem actual (W : Fin c → PositiveWord b) (P V) (s : Stops w) (side : Bool) (i) :
    Slot side (block W (P++V) w) (refAt P V side) (cut W (P++V) side (trace s i)) := by
  cases side
  · exact at_right W P V (valid s i)
  exact at_left W P V (valid s i)

def frame (X : Fin r → Scene W d T Y) (P V : PositiveWord b) (s : Stops w)
    (side : Bool) (i) (x) := (X x).view side (cut W (P++V) side (trace s i))

abbrev Input (w : PositiveWord c) (d a : Nat) := Fin (w.length+1) × Fin d × Fin a × Fin a

def bits (X : Fin r → Scene W d T Y) (P V : PositiveWord b) (s : Stops w)
    (side : Bool) (x : Fin r) (z : Input w d a) :=
  decide ((frame X P V s side z.1 x).read T Y z.2.1 z.2.2.1 = Y z.2.2.2)

def Offered (Γ : Board O q N) (place : Place O T) (X : Fin r → Scene W d T Y)
    (P V : PositiveWord b) (s : Stops w) (side : Bool) :=
  ∀ i j z, ∃ f, Spell Γ 1 f ∧
    Confined Γ place f (fun x => (frame X P V s side i x).read T Y j z)

theorem signals {s : Stops w} (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (fit : a ≤ 2^k)
    (const : Constants Γ place Y 1) (raw : Offered Γ place X P V s side) :
    Signals Γ place Y (base C v k) (bits X P V s side) := by
  rintro ⟨i,j,z,y⟩
  obtain ⟨f,s,h⟩ := raw i j z
  exact (signal simple data ore width fit const s h
    (fun _ => reading_mem data _ _ _) y).congr (fun _ _ => ⟨fun e => decide_eq_true e,fun e => of_decide_eq_true e⟩)

end

section
open SWP.ControlGate (Board Place Values Spell Gated Confined Constants Masks Signals
  readCost price)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {X : Fin r → Scene W d T Y} {u₀ : Fin r → Fin m}
  {f₀ : Values O}
open CosetReader (Wire)
variable {o : Fin c} {s₀ : Stops w}

/-! ## Each spacer table bit can gate a complete probe list -/

theorem raw (X : Fin r → Scene W d T Y) (P V : PositiveWord b) (s : Stops w)
    (side : Bool) (empty : W o = []) (pre : Prefix w₁ w) :
    Read (bits X P V s side) 0 T Y
      (fun x => ((X x).network empty (P++V) side).view w₁) := by
  obtain ⟨t,rfl⟩ := listed s pre
  intro i j y
  apply (Wire.bit (bits X P V s side) (t,i,j,y)).congr
  intro x
  have e : ((X x).network empty (P++V) side).view (trace s t) = frame X P V s side t x := by
    cases side
    · exact (X x).backward empty _ _
    exact (X x).forward empty _ _
  change decide ((frame X P V s side t x).read T Y i j = Y y) = true ↔
    (((X x).network empty (P++V) side).view (trace s t)).read T Y i j = Y y
  rw [e]
  exact ⟨fun e => of_decide_eq_true e,fun e => decide_eq_true e⟩

theorem wires (X : Fin r → Scene W d T Y) (P V : PositiveWord b)
    (s : Stops w) (side : Bool) (empty : W o = []) (tour : Universal K w)
    (le : d ≤ K) (size : d ≤ 2^k) (few : a ≤ 2^k) (short : w.length ≤ 2^k)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) (l) :
    Known (bits X P V s side) (cost 0 k) (fun x => (X x).table l) ∧
    Known (bits X P V s side) (cost 0 k) (fun x => (X x).back l) := by
  obtain ⟨_,live⟩ := Boundary.live simple data
  have all := Boundary.tables (fun x => (X x).network empty (P++V) side)
    s tour le size few short live data.distinct
    (fun t => raw X P V s side empty (stops s t).1) (fun t => raw X P V s side empty (stops s t).2)
  exact recover empty (P++V) side all size few l

def gateCost (C v k : Nat) := price (base C v k) (cost 0 k)

theorem mask {E : Fin r → Prop} (simple : SimpleQuotients.NonabelianSimple T)
    (data : Mixed.Data T Y C) (ore : Mixed.Ore T) (width : ClassWidth v)
    (few : a ≤ 2^k) (const : Constants Γ place Y 1)
    (read : Offered Γ place X P V s₀ side) (e : Wire (bits X P V s₀ side) (cost 0 k) E) :
    Masks Γ place Y (gateCost C v k) E := by
  have u : 1 ≤ base C v k := by
    obtain ⟨i,h⟩ := Boundary.live simple data
    obtain ⟨w,len,p,_⟩ := lookup simple data ore width few i (Y i)
    have pos : 1 ≤ w.length := by
      cases w with
      | nil => exact (h p.symm).elim
      | cons => exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.le_trans (Nat.le_trans pos len) (Nat.le_mul_of_pos_right _ (by decide))
  exact ControlGate.compile data (fun i => (const i).mono u)
    (signals simple data ore width few const read) e

end

section
open SWP.ControlGate (Board Place Values Spell Gated Confined Constants Masks Signals
  readCost price)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {X : Fin r → Scene W d T Y} {u₀ : Fin r → Fin m}
  {f₀ : Values O}
open ControlGate (Supplied Stock)
open Extract (pack)
variable {st : Fin l → PositiveWord b} {D₀ : Gain.Pair l N}

/-! ## A virtual shift exposes the right-hand differences without changing the word -/

def go (G : FinGroup n) (S : Fin b → Fin n) (side : Bool)
    (J : PositiveWord b) (st : Fin l → PositiveWord b) :=
  fun u => offset G S side J (st u)

def expandBoard (Γ : Board O q N) (S : Fin b → Fin n) (side : Bool)
    (J : PositiveWord b) (st : Fin l → PositiveWord b) (D₀ : Gain.Pair l N) :
    Board O q (l*N) :=
  ControlGate.context S Γ.Z Γ.A (rows O Γ.req D₀ (go G S side J st)) J Γ.span

theorem address (h : Supplied Γ f₀) (S : Fin b → Fin n) (side : Bool)
    (J : PositiveWord b) (st : Fin l → PositiveWord b) (D₀ : Gain.Pair l N) (u) :
    Supplied (expandBoard Γ S side J st D₀) (moved O (go G S side J st u) f₀) := by
  obtain ⟨i,h,e⟩ := h
  refine ⟨pack u i,mobile D₀ _ h u,?_⟩
  intro x p
  change rows _ _ D₀ _ (pack u i) x = _
  rw [row,moved,e x p]
  rfl

theorem access (h : Supplied Γ f₀) (S : Fin b → Fin n) (side : Bool)
    (J : PositiveWord b) (st : Fin l → PositiveWord b) (D₀ : Gain.Pair l N) (u) :
    Spell (expandBoard Γ S side J st D₀) 1
      (moved O (orient G side (evalPositive G S (st u))) f₀) := by
  have s := address h S side J st D₀ u
  cases side
  · apply (s.shift (-1)).congr
    intro x _
    let A := (O x).A
    let ψ := (O x).ψ
    let g := evalPositive G S J
    let z := G.inv (evalPositive G S (st u))
    change conjugate A (A.inv (Affine.gp A (ψ g) 1))
      (conjugate A (ψ (G.mul g z)) (f₀ x)) = conjugate A (ψ z) (f₀ x)
    have e : ψ (G.mul g z) = A.mul (ψ g) (ψ z) := (O x).node.action.map_mul _ _
    rw [Affine.gp_one,e,← conjugate_mul,← A.mul_assoc,A.inv_mul,A.one_mul]
  exact s.direct

theorem unshifted (h : Supplied Γ f₀) (D₀ : Gain.Pair l N)
    {u} (e : st u = []) (S : Fin b → Fin n) (side : Bool) (J : PositiveWord b) :
    Spell (expandBoard Γ S side J st D₀) 1 f₀ := by
  apply (access h S side J st D₀ u).congr
  intro x _
  have a : orient G side (evalPositive G S (st u)) = G.one := by
    rw [e]
    cases side
    · exact inv_one G
    rfl
  rw [moved,a,(O x).node.action.one,conjugate_one]

theorem original (h : ∀ i, Supplied Γ (place.constant (Y i))) (D₀ : Gain.Pair l N)
    {u} (e : st u = []) (S : Fin b → Fin n) (side : Bool) (J : PositiveWord b) :
    Constants (expandBoard Γ S side J st D₀) place Y 1 :=
  fun i => unshifted (h i) D₀ e S side J

theorem record {input : Fin r → ι → Bool} (h : Stock Γ place Y input) (D₀ : Gain.Pair l N)
    {u} (e : st u = []) (S : Fin b → Fin n) (side : Bool) (J : PositiveWord b) :
    Signals (expandBoard Γ S side J st D₀) place Y 1 input :=
  fun i j => (unshifted (h.record i j) D₀ e S side J).bit

end

section
open SWP.ControlGate (Board Place Values Spell Gated Confined Constants Masks Signals
  readCost price)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {X : Fin r → Scene W d T Y} {u₀ : Fin r → Fin m}
  {f₀ : Values O}
open ControlGate (Supplied Stock)
open CosetReader (Wire)
variable {s₀ : Stops w} {o : Fin c} {input : Fin r → ι → Bool} {D₀ : Gain.Pair (w.length+1) N}
  {E F : Fin r → Prop}

/-! ## The same request positions work for all outputs and all record copies -/

def paths (W : Fin c → PositiveWord b) (P V : PositiveWord b) (s : Stops w) (side : Bool) :=
  fun i => cut W (P++V) side (trace s i)

theorem start (W : Fin c → PositiveWord b) (P V : PositiveWord b) (s : Stops w) (side : Bool) :
    ∃ i, paths W P V s side i = [] := by
  obtain ⟨i,e⟩ := listed s (w₁:=[]) ⟨w,rfl⟩
  refine ⟨i,?_⟩
  rw [paths,e]
  cases side <;> rfl

def board (Γ : Board O q N) (S : Fin b → Fin n) (W : Fin c → PositiveWord b)
    (P V : PositiveWord b) (s : Stops w) (side : Bool) (D₀ : Gain.Pair (w.length+1) N) :=
  expandBoard Γ S side (block W (P++V) w) (paths W P V s side) D₀

theorem ready (h : Served S U Γ.Z Γ.A Γ.req (refAt P V side) side)
    (unit : Identity Γ.Z Γ.A Γ.req) (W : Fin c → PositiveWord b)
    (s : Stops w) (D₀ : Gain.Pair (w.length+1) N) :
    Solution S U Γ.Z Γ.A (board Γ S W P V s side D₀).req (block W (P++V) w) ∧
      Identity Γ.Z Γ.A (board Γ S W P V s side D₀).req :=
  ⟨copy (st:=paths W P V s side) D₀ h (actual W P V s side),
    identity D₀ _ unit (Fin.last _)⟩

/-- Physical interpretation of the original requests at one point. For each
    singleton, transporting it by an actual prefix (or inverse suffix) gives
    precisely the frame action on that singleton. No Boolean tests are assumed. -/
def Source (Γ : Board O q N) (S : Fin b → Fin n) (place : Place O T)
    (X : Fin r → Scene W d T Y) (side : Bool) :=
  ∀ j z, ∃ f, Supplied Γ f ∧ ∀ u : PositiveWord b,
    Confined Γ place (moved O (orient G side (evalPositive G S u)) f)
      (fun x => ((X x).view side u).read T Y j z)

theorem point (src : Source Γ S place X side) (P V : PositiveWord b)
    (s : Stops w) (D₀ : Gain.Pair (w.length+1) N) :
    Offered (board Γ S W P V s side D₀) place X P V s side := by
  intro i j z
  obtain ⟨f,h,p⟩ := src j z
  exact ⟨_,access h S side _ (paths W P V s side) D₀ i,p _⟩

theorem from_record (data : Mixed.Data T Y C) (stock : Stock Γ place Y input) (S : Fin b → Fin n)
    (W : Fin c → PositiveWord b) (P V : PositiveWord b)
    (s : Stops w) (D₀ : Gain.Pair (w.length+1) N) (side : Bool) (t : Wire input h E) :
    Masks (board Γ S W P V s side D₀) place Y (price 1 h) E := by
  obtain ⟨_,e⟩ := start W P V s side
  exact ControlGate.compile data (original stock.full D₀ e S side _)
    (record stock D₀ e S side _) t

def amount (C v k h : Nat) := C*(4*(price 1 h + gateCost C v k))

theorem gated (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (few : a ≤ 2^k)
    (stock : Stock Γ place Y input) (src : Source Γ S place X side)
    (test : Wire input h E) (edge : Wire (bits X P V s₀ side) (cost 0 k) F)
    (D₀ : Gain.Pair (w.length+1) N) (z) :
    Gated (board Γ S W P V s₀ side D₀) (amount C v k h)
      (fun x => E x ∧ F x) (place.constant z) := by
  have recs := from_record data stock S W P V s₀ D₀ side test
  obtain ⟨_,e⟩ := start W P V s₀ side
  have tables := mask simple data ore width few (original stock.full D₀ e S side _)
    (point src P V s₀ D₀) edge
  exact (((recs.mono (Nat.le_add_right _ _)).both
    (tables.mono (Nat.le_add_left _ _)) data).constant data z)

/-! ## Each point and each forward or inverse probe bit controls an entry -/

set_option genInjectivity false in
inductive Bit (X : Fin r → Scene W d T Y) : (Fin r → Prop) → Prop
  | all : Bit X (fun _ => True)
  | point (l : Fin c) (i j : Fin d) : Bit X (fun x => ((X x).table l).toPoint i = j)
  | label (l : Fin c) (i : Fin d) (j z : Fin a) : Bit X (fun x => ((X x).table l).turn i j = z)
  | inversePoint (l : Fin c) (i j : Fin d) : Bit X (fun x => ((X x).back l).toPoint i = j)
  | inverseLabel (l : Fin c) (i : Fin d) (j z : Fin a) : Bit X (fun x => ((X x).back l).turn i j = z)

theorem Bit.wire (bit : Bit X F) (P V : PositiveWord b) (s : Stops w) (side : Bool)
    (empty : W o = []) (tour : Universal K w) (le : d ≤ K) (size : d ≤ 2^k)
    (few : a ≤ 2^k) (short : w.length ≤ 2^k)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) :
    Wire (bits X P V s side) (cost 0 k) F := by
  have u := wires X P V s side empty tour le size few short simple data
  cases bit with
  | all => exact Wire.constant _ _ True
  | point l i j => exact (u l).1.point i j
  | label l i j z => exact (u l).1.turn i j z
  | inversePoint l i j => exact (u l).2.point i j
  | inverseLabel l i j z => exact (u l).2.turn i j z

def Matches (Γ : Board O q N) (place : Place O T) (z : Fin m)
    (E F : Fin r → Prop) (f : Values O) :=
  ∀ x, Γ.top x → ((E x ∧ F x) → f x = place.put x z) ∧
    (¬(E x ∧ F x) → f x = (O x).A.one)

theorem switch (empty : W o = []) (tour : Universal K w) (le : d ≤ K)
    (size : d ≤ 2^k) (few : a ≤ 2^k) (short : w.length ≤ 2^k)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v)
    (stock : Stock Γ place Y input) (src : Source Γ S place X side)
    (test : Wire input h E) (bit : Bit X F) (s : Stops w) (D₀ : Gain.Pair (w.length+1) N)
    {z : Fin m} (pattern : Matches Γ place z E F f₀) :
    Spell (board Γ S W P V s side D₀) (amount C v k h) f₀ := by
  obtain ⟨_,p,q⟩ := gated simple data ore width few stock src test
    (bit.wire P V s side empty tour le size few short simple data) D₀ z
  apply p.congr
  intro x top
  rcases q x top with ⟨yes,e⟩ | ⟨no,e⟩
  · exact e.trans ((pattern x top).1 yes).symm
  exact e.trans ((pattern x top).2 no).symm

end

end SWP.TwoEnds
