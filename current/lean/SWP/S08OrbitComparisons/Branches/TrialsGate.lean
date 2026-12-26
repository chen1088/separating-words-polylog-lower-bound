import SWP.S07OrbitRouting.Routing.TrialsWord

/-! # Transporting the prepared probes at the starts and the end of a trial unit -/

namespace SWP.Trials
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target)
open SWP.TwoEnds (Scene)
open SWP.CosetReader (Wire)
open SWP.WordMerge (copies)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h k l m n p q r s t u v B C K H L M N Q R : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n}
  {ι Ω : Type} {i j y : Fin d} {W : Fin c → PositiveWord b} {P V J Z : PositiveWord b}
variable {f₀ : Ω → Fin d}
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Variant diff)
open SWP.LastTree (Top Response Solution)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Identity compareAt copiesFor)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}
open SWP.ControlGate (Board Place Values Spell Gated Confined Constants Masks Signals)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N} {place : Place O T} {D : Fin r → Scene W d T Y} {f₀ : Values O}
open ControlGate (Stock stack)
open TwoEnds (Served Source Changed)
variable {D₀ : Gain.Pair (p+1) N} {input : Fin r → ι → Bool} {E : Fin r → Prop} {Δ : Board O Q M}
  {f₂ : Values O}

def paths (P V : PositiveWord b) (l p : Nat) (side : Bool) (j : Fin (p+1)) :=
  if side then boundary P V l j.val else []

def board (Γ : Board O q N) (S : Fin b → Fin n) (P V : PositiveWord b)
    (l : Nat) (side : Bool) (D₀ : Gain.Pair (p+1) N) :=
  TwoEnds.expandBoard Γ S side (unit P V l p) (paths P V l p side) D₀

theorem at_zero (P V : PositiveWord b) (l p side) :
    paths P V l p side ⟨0,Nat.succ_pos _⟩ = [] := by cases side <;> rfl

theorem ready {side : Bool} (origin : Served S U Γ.Z Γ.A Γ.req P side)
    (identity : Identity Γ.Z Γ.A Γ.req) (V : PositiveWord b)
    (pl : 0 < l) (D₀ : Gain.Pair (p+1) N) :
    Solution S U Γ.Z Γ.A (board Γ S P V l side D₀).req (unit P V l p) ∧
    Identity Γ.Z Γ.A (board Γ S P V l side D₀).req := by
  have slots (i) : TwoEnds.Slot side (unit P V l p) P (paths P V l p side i) := by
    cases side
    · exact last P V pl p
    exact slot P V pl (Nat.le_of_lt_succ i.isLt)
  exact ⟨TwoEnds.copy D₀ origin slots,TwoEnds.identity D₀ _ identity (Fin.last _)⟩

abbrev Query (d p : Nat) := Fin (p+1) × Fin d × Fin d

def table (D : Fin r → Scene W d T Y) (V : PositiveWord b) (p : Nat)
    (x : Fin r) (q : Query d p) := mapped (D x) V q.1 q.2.1 q.2.2

theorem constants (stock : Stock Γ place Y input) (S : Fin b → Fin n)
    (P V : PositiveWord b) (l side) (D₀ : Gain.Pair (p+1) N) :
    Constants (board Γ S P V l side D₀) place Y 1 :=
  TwoEnds.original stock.full D₀ (at_zero P V l p side) S side _

theorem signals (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (few : a ≤ 2^k)
    (stock : Stock Γ place Y (table D V p)) (src : Source Γ S place D true)
    (P : PositiveWord b) (l) (D₀ : Gain.Pair (p+1) N) (pos : 1 ≤ TwoEnds.base C v k) :
    Signals (board Γ S P V l true D₀) place Y (TwoEnds.base C v k) (bits D P V l p) := by
  intro pin
  cases pin with
  | table t i j =>
    have q := TwoEnds.record stock D₀ (at_zero P V l p true) S true (unit P V l p) (t,i,j)
    exact q.mono pos
  | visit t i x y =>
    obtain ⟨f,h,ok⟩ := src i x
    have word := TwoEnds.access h S true (unit P V l p) (paths P V l p true) D₀ t
    have hit : Confined (board Γ S P V l true D₀) place
        (TwoEnds.moved O (evalPositive G S (boundary P V l t.val)) f)
        (fun q => (seen (D q) P V l t).read T Y i x) := ok _
    exact (TwoEnds.signal simple data ore width few (constants stock S P V l true D₀)
      word hit (fun _ => TwoEnds.reading_mem data _ _ _) y).congr
      (fun _ _ => ⟨fun e => decide_eq_true e,fun e => of_decide_eq_true e⟩)

theorem positive (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (few : a ≤ 2^k) :
    1 ≤ TwoEnds.base C v k := by
  obtain ⟨i,h⟩ := Boundary.live simple data
  obtain ⟨w,len,e,_⟩ := TwoEnds.lookup simple data ore width few i (Y i)
  have pos : 1 ≤ w.length := by
    cases w with
    | nil => exact (h e.symm).elim
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.le_trans (Nat.le_trans pos len) (Nat.le_mul_of_pos_right _ (by decide))

/-! ## The table tests and record test select the requested cycle entry -/

theorem level_eq (k) : levels k k = 4*(k+1)+3 := by
  unfold levels row checkDepth
  rw [Nat.add_right_comm (k+1+k+1+k+1) 1 k,Nat.succ_mul 3,Nat.succ_mul 2,
    Nat.succ_mul 1,Nat.one_mul]
  repeat rw [Nat.add_assoc]

theorem budget (k) : levels k k ≤ TwoEnds.cost 0 k := by
  rw [level_eq,TwoEnds.cost_eq,Nat.zero_add,show 8 = 4+4 from rfl,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 4)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _

theorem select (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (few : a ≤ 2^k)
    (le : d ≤ 2^k) (fit : p+1 ≤ 2^k)
    (stock : Stock Γ place Y (table D V p)) (src : Source Γ S place D true)
    (P : PositiveWord b) (l) (D₀ : Gain.Pair (p+1) N) (y) (t : Fin p) :
    Masks (board Γ S P V l true D₀) place Y (TwoEnds.gateCost C v k)
      (fun x => tagged (D x) P V l y t) := by
  have u := positive simple data ore width few
  have gate := signals simple data ore width few stock src P l D₀ u
  have const := constants stock S P V l true D₀
  exact ControlGate.compile data (fun i => (const i).mono u) gate
    ((index D P V l few le fit simple data y t).mono (budget k))

theorem trigger (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ore : Mixed.Ore T) (width : ClassWidth v) (few : a ≤ 2^k)
    (le : d ≤ 2^k) (fit : p+1 ≤ 2^k)
    (stock : Stock Γ place Y (table D V p)) (src : Source Γ S place D true)
    (records : Stock Γ place Y input) (test : Wire input h E)
    (P : PositiveWord b) (l) (D₀ : Gain.Pair (p+1) N) (y) (t : Fin p) (z) :
    Gated (board Γ S P V l true D₀) (TwoEnds.amount C v k h)
      (fun x => E x ∧ tagged (D x) P V l y t) (place.constant z) := by
  have recs := ControlGate.compile data (constants records S P V l true D₀)
    (TwoEnds.record records D₀ (at_zero P V l p true) S true (unit P V l p)) test
  have bit := select simple data ore width few le fit stock src P l D₀ y t
  exact (((recs.mono (Nat.le_add_right _ _)).both
    (bit.mono (Nat.le_add_left _ _)) data).constant data _)

/-! ## Assembling a tuple in successor order, including rejection and missing models -/

def Partial (Γ : Board O q N) (F : Fin p → Fin r → Prop)
    (value : Fin p → Values O) (l : Nat) (z : Values O) :=
  ∀ x, Γ.top x →
    (∀ t : Fin p, t.val < l → F t x → z x = value t x) ∧
      ((∀ t : Fin p, t.val < l → ¬F t x) → z x = (O x).A.one)

theorem partial_list {F : Fin p → Fin r → Prop} {value : Fin p → Values O}
    (a : ∀ t, Gated Γ L (F t) (value t))
    (one : ∀ x i j, F i x → F j x → i = j) (l) (le : l ≤ p) :
    ∃ z, Spell Γ (l*L) z ∧ Partial Γ F value l z := by
  induction l with
  | zero =>
    exact ⟨_,Spell.one _ _,fun _ _ => ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim,fun _ => rfl⟩⟩
  | succ l ih =>
    obtain ⟨z,w,h⟩ := ih (Nat.le_trans (Nat.le_succ _) le)
    let t : Fin p := ⟨l,le⟩
    obtain ⟨f,v,b⟩ := a t
    rw [Nat.succ_mul]
    refine ⟨_,w.mul v,?_⟩
    intro x top
    have e := h x top
    have u := b x top
    constructor
    · intro i lt fi
      change (O x).A.mul (z x) (f x) = _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | prev
      · have r : i = t := Fin.ext eq
        rw [r] at fi ⊢
        have on := u.elim And.right (fun off => (off.1 fi).elim)
        have empty (j : Fin p) (lt : j.val < l) : ¬ F j x := fun fj =>
          Nat.ne_of_lt lt (congrArg Fin.val (one x _ _ fj fi))
        rw [e.2 empty,(O x).A.one_mul,on]
      have off : f x = (O x).A.one := u.elim
        (fun on => (Nat.ne_of_lt prev (congrArg Fin.val (one x _ _ fi on.1))).elim) And.right
      rw [off,(O x).A.mul_one,e.1 _ prev fi]
    intro no
    change (O x).A.mul (z x) (f x) = _
    have off := u.elim (fun on => (no t (Nat.lt_succ_self _) on.1).elim) And.right
    rw [off,(O x).A.mul_one]
    exact e.2 (fun i lt => no i (Nat.lt_succ_of_lt lt))

def Tuple (Γ : Board O q N) (place : Place O T) (D : Fin r → Scene W d T Y)
    (P V : PositiveWord b) (l : Nat) (y : Fin d) (E : Fin r → Prop)
    (z : Fin p → Fin m) (f : Values O) :=
  ∀ x, Γ.top x →
    (∀ t, E x → tagged (D x) P V l y t → f x = place.put x (z t)) ∧
      (¬(E x ∧ tested (D x) P V l y p) → f x = (O x).A.one)

theorem collect {z : Fin p → Fin m}
    (a : ∀ t, Gated Γ L (fun x => E x ∧ tagged (D x) P V l y t) (place.constant (z t)))
    (goal : Tuple Γ place D P V l y E z f₀) : Spell Γ (p*L) f₀ := by
  have distinct (x) (s t : Fin p) (b : E x ∧ tagged (D x) P V l y s)
      (c : E x ∧ tagged (D x) P V l y t) : s = t := unique b.2 c.2
  obtain ⟨w,h,e⟩ := partial_list (F:=fun t x => E x ∧ tagged (D x) P V l y t)
    (value:=fun t => place.constant (z t)) a distinct p (Nat.le_refl _)
  apply h.congr
  intro x top
  have dec (t : Fin p) : (E x ∧ tagged (D x) P V l y t) ∨ ¬(E x ∧ tagged (D x) P V l y t) := by
    obtain ⟨_,_,ok⟩ := a t
    exact (ok x top).imp And.left And.left
  rcases ExtraCalls.either dec with ⟨t,b⟩|no
  · exact ((e x top).1 _ t.isLt b).trans ((goal x top).1 _ b.1 b.2).symm
  have fail : ¬(E x ∧ tested (D x) P V l y p) := by
    intro u
    obtain ⟨j,b⟩ := locate u.2
    exact no ⟨j,u.1,b⟩
  exact ((e x top).2 (fun i _ b => no ⟨i,b⟩)).trans ((goal x top).2 fail).symm

/-! ## Polynomial length for a list of output positions across models and records -/

def depth (s K : Nat) := s*ceilLog K

def powerCost (s v : Nat) := s+TwoEnds.amountPower s v s

def Line (Γ : Board O q N) (S : Fin b → Fin n) (W : Fin c → PositiveWord b)
    (P V : PositiveWord b) (l p K s : Nat) (f : Values O) :=
  ∃ d a m C, ∃ T : FinGroup m, ∃ Y : Fin a → Fin m, ∃ D : Fin r → Scene W d T Y,
    ∃ place : Place O T, ∃ ι : Type, ∃ input : Fin r → ι → Bool, ∃ E y z,
    d ≤ K^s ∧ C ≤ K^s ∧ SimpleQuotients.NonabelianSimple T ∧ Mixed.Data T Y C ∧ Mixed.Ore T ∧
      Stock Γ place Y (table D V p) ∧ Source Γ S place D true ∧ Stock Γ place Y input ∧
      Wire input (depth s K) E ∧ Tuple Γ place D P V l y E (p:=p) z f

theorem Line.spell (a : Line Γ S W P V l p K s f₀) (big : 2 ≤ K)
    (width : ClassWidth v) (period : p+1 ≤ K^s) (D₀ : Gain.Pair (p+1) N) :
    Spell (board Γ S P V l true D₀) (K^(powerCost s v)) f₀ := by
  obtain ⟨d,a,m,C,T,Y,D,place,ι,input,E,y,z,le,len,simple,data,ore,stock,src,rec₀,test,h⟩ := a
  have bound : K^s ≤ 2^(depth s K) := Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 s
  have masks (t) := trigger simple data ore width
    (Nat.le_trans (Nat.le_trans data.count len) bound) (Nat.le_trans le bound)
    (Nat.le_trans period bound) stock src rec₀ test P l D₀ y t (z t)
  have e := collect (Γ:=board Γ S P V l true D₀) (z:=z) masks h
  have cost := TwoEnds.price_bound big len (TwoEnds.constant big v)
    (Nat.le_refl (s*ceilLog K)) (Nat.le_refl (s*ceilLog K))
  rw [powerCost,Nat.pow_add]
  exact e.mono (Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) period) cost)

def Listed (Γ : Board O q N) (S : Fin b → Fin n) (W : Fin c → PositiveWord b)
    (P V : PositiveWord b) (l p K s : Nat) (f : Values O) :=
  ∃ xs : List (Values O), xs.length ≤ K^s ∧ (∀ g ∈ xs, Line Γ S W P V l p K s g) ∧
    ∀ x, Γ.top x → stack O xs x = f x

theorem Listed.spell (a : Listed Γ S W P V l p K s f₀) (big : 2 ≤ K)
    (width : ClassWidth v) (period : p+1 ≤ K^s) (D₀ : Gain.Pair (p+1) N) :
    Spell (board Γ S P V l true D₀) (K^(s+powerCost s v)) f₀ := by
  obtain ⟨xs,len,e,h⟩ := a
  have w := TwoEnds.sequence (xs:=xs) (fun g m => (e g m).spell big width period D₀)
  rw [Nat.pow_add]
  exact (w.mono (Nat.mul_le_mul_right _ len)).congr h

def count (K s v H : Nat) := copiesFor H (K^(s+powerCost s v))

theorem realize (a : Listed Γ S W P V l p K s f₀) (big : 2 ≤ K)
    (width : ClassWidth v) (period : p+1 ≤ K^s) (pl : 0 < l)
    (origin : Served S U Γ.Z Γ.A Γ.req P true) (identity : Identity Γ.Z Γ.A Γ.req) :
    Changed Γ S U true (copies (unit P V l p) (count K s v Γ.span)) f₀ := by
  obtain ⟨D₀⟩ := Gain.pairs (p+1) N
  obtain ⟨sol,e⟩ := ready origin identity V pl D₀
  obtain ⟨w,valid,len,h⟩ := a.spell big width period D₀
  obtain ⟨D,v,p⟩ := Prepare.realize (H:=Γ.span) sol e valid len .left
  exact ⟨D,v,Prepare.again p h⟩

/-! ## Taking the left and right requests from the previous tour -/

theorem append_right (a : Changed Γ S U false P f₀) (Z : PositiveWord b) :
    Changed Γ S U false (Z++P) f₀ := by
  obtain ⟨D,v,h⟩ := a
  refine ⟨Z++D,TwoEnds.prepend Z v,?_⟩
  change Response _ _ _ _ (compareAt G S _ _ .right)
  rw [show compareAt G S (Z++D) (Z++P) .right = compareAt G S D P .right from
    TwoEnds.right G S Z [] D P]
  exact h

theorem append_left (a : Changed Γ S U true P f₀) (Z : PositiveWord b) :
    Changed Γ S U true (P++Z) f₀ := by
  obtain ⟨D,v,h⟩ := a
  refine ⟨D++Z,Prepare.distinct v (fun _ => rfl),?_⟩
  change Response _ _ _ _ (diff G S _ _)
  rw [TwoEnds.tail]
  exact h

theorem final (a : Changed Γ S U false P f₀) (pl : 0 < l) (pt : 0 < t) (V p) :
    Changed Γ S U false (copies (unit P V l p) t) f₀ := by
  cases t with
  | zero => exact (Nat.lt_irrefl _ pt).elim
  | succ t =>
    cases l with
    | zero => exact (Nat.lt_irrefl _ pl).elim
    | succ l =>
      rw [copies,unit,copies]
      exact append_right (append_right (append_right a _) _) _

theorem return_left {req : Fin R → Values O} (p : TwoEnds.Paired Γ Δ S U W K e s u J)
    (h : ∀ i, TwoEnds.Menu Γ S W true K e s u (req i)) (Z) :
    Served S U Γ.Z Γ.A req (TwoEnds.around J Z J) true :=
  fun i => append_left (p.1 _ (h i)) _

theorem return_right {req : Fin R → Values O} (p : TwoEnds.Paired Γ Δ S U W K e s u J)
    (h : ∀ i, TwoEnds.Menu Δ S W false K e s u (req i)) (Z) :
    Served S U Δ.Z Δ.A req (TwoEnds.around J Z J) false :=
  fun i => append_right (append_right (p.2.1 _ (h i)) _) _

def Powers (W : Fin c → PositiveWord b) (V : PositiveWord b) (p : Nat) :=
  ∀ j : Fin (p+1), ∃ i, W i = copies V j.val

theorem stored (h : Powers W V p) (D : Fin r → Scene W d T Y)
    (t : Fin (p+1)) (i j : Fin d) :
    ∃ F, TwoEnds.Bit D F ∧ ∀ x, F x ↔ power (D x) V t.val i = j := by
  obtain ⟨u,e⟩ := h t
  have bit : TwoEnds.Bit D (fun x => ((D x).table u).toPoint i = j) :=
    TwoEnds.Bit.point u i j
  refine ⟨_,bit,?_⟩
  intro x
  change target (D x).act (evalPositive (D x).G (D x).S (W u)) i = j ↔ _
  rw [e,Prepare.value]
  exact Iff.rfl

/-! ## A single left choice with every possible right probe -/

def Pair (Γ : Board O q N) (Δ : Board O Q M) (S : Fin b → Fin n)
    (U : Dictionary 2 b) (P V : PositiveWord b) (l p t : Nat) (f g : Values O) :=
  ∃ A B x y, Variant U A (copies (unit P V l p) t) ∧ Variant U B (copies (unit P V l p) t) ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) f x ∧ Response Δ.Z Δ.A (Top Δ.Z Δ.A) g y ∧
    Variant U (A++B) (trial P V l p t) ∧
    diff G S (A++copies (unit P V l p) t) (trial P V l p t) = x ∧
    compareAt G S (copies (unit P V l p) t++B) (trial P V l p t) .right = y ∧
    evalPositive G S (A++B) = G.mul x (G.mul (evalPositive G S (trial P V l p t)) y)

theorem combine (a : Changed Γ S U true (copies (unit P V l p) t) f₀)
    (b : Changed Δ S U false P f₂) (pl : 0 < l) (pt : 0 < t) :
    Pair Γ Δ S U P V l p t f₀ f₂ := by
  obtain ⟨A,B,x,y,v,w,h,u,j⟩ := TwoEnds.independent a (final b pl pt V p)
  refine ⟨A,B,x,y,v,w,h,u,?_⟩
  rw [halves]
  exact j []

def Flexible (Γ : Board O q N) (Δ : Board O Q M) (S : Fin b → Fin n)
    (U : Dictionary 2 b) (P V : PositiveWord b) (l p t : Nat) (f : Values O) :=
  ∃ A x, Variant U A (copies (unit P V l p) t) ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) f x ∧
    Variant U (A++copies (unit P V l p) t) (trial P V l p t) ∧
    evalPositive G S (A++copies (unit P V l p) t) =
      G.mul x (evalPositive G S (trial P V l p t)) ∧
    ∀ g, Changed Δ S U false P g → ∃ B y, Variant U B (copies (unit P V l p) t) ∧
      Response Δ.Z Δ.A (Top Δ.Z Δ.A) g y ∧ Variant U (A++B) (trial P V l p t) ∧
      evalPositive G S (A++B) = G.mul x (G.mul (evalPositive G S (trial P V l p t)) y)

theorem mixed (a : Changed Γ S U true (copies (unit P V l p) t) f₀)
    (pl : 0 < l) (pt : 0 < t) : Flexible Γ Δ S U P V l p t f₀ := by
  obtain ⟨A,v,h⟩ := a
  let R := copies (unit P V l p) t
  refine ⟨A,_,v,h,?_,?_,?_⟩
  · rw [halves]
    exact Prepare.distinct v (fun _ => rfl)
  · rw [halves]
    change evalPositive G S (A++R) = G.mul (diff G S A R) (evalPositive G S (R++R))
    rw [word_eval_append,word_eval_append,diff,G.mul_assoc,← G.mul_assoc (G.inv _),
      G.inv_mul,G.one_mul]
  intro g b
  obtain ⟨B,w,u⟩ := final b pl pt V p
  refine ⟨B,_,w,u,?_,?_⟩
  · rw [halves]
    exact Prepare.distinct v w.1
  rw [halves]
  exact TwoEnds.joint G S A R [] B R

end SWP.Trials
