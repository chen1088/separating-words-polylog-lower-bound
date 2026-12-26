import SWP.S08OrbitComparisons.Assembly.TempLabelsCost

/-! # The same positive reference for all requests and all active coordinates -/

namespace SWP.TempLabels
open SWP.PositiveWalk SWP.Counting
open SWP.Boundary (Stops)
open SWP.CosetReader (Wire)
open SWP.MatrixReader (firstDepth)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h k l m n p q r s t u v C K H L N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {i j : Fin d} {g : Fin n} {Ω : Type} {w : PositiveWord c}
variable {A : FinGroup p} {P : FinGroup r} {ψ : Fin n → Fin p} {V : Fin b → Fin a → Fin n}
variable {X : Ω → World b c T Y z₀}
variable {S : Ω → Fin q → Fin m} {ok : Ω → Prop} {U : Fin q → Fin m}
variable {J : Fin b → Fin a → Fin q}
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Presents)
open SWP.AtRows (projection tail Mobile)
open SWP.ExtraCalls (Balanced)
open SWP.WordMerge (copies)
variable {steps : List Step} {O : Fin r → Orbit G steps} {s₀ : Stops w} {Z : Columns b a s₀ q}
  {W : Fin l → Fin n} {U₀ : Dictionary l c} {R₀ : PositiveWord l} {E : Dictionary l q}
  {here away : Fin r → Prop}
variable {idx : Fin q → Fin (w.length+1)} {loc : ∀ x, Fin (O x).node.b → Ω}
  {send : ∀ x, Fin (O x).node.b → Fin m → Fin (O x).node.d} {both : Fin r → Prop}

structure Ready (T : FinGroup m) (S : Ω → Fin q → Fin m)
    (O : Fin r → Orbit G steps) (both here away : Fin r → Prop)
    (W : Fin l → Fin n) (U : Dictionary l c) (R : PositiveWord l) (s : Stops w)
    (idx : Fin q → Fin (w.length+1)) (E : Dictionary l q) (H : Nat)
    (loc : ∀ x, Fin (O x).node.b → Ω)
    (send : ∀ x, Fin (O x).node.b → Fin m → Fin (O x).node.d) : Prop where
  mobile : ∀ j, Mobile O both W R H (E j)
  keep : ∀ x, here x → both x
  rest : ∀ x, away x → both x
  off : ∀ x, away x → ∀ j, projection (O x) W R (E j) = (O x).A.one
  on : ∀ x, here x → Link T S (O x) W U R s idx E (loc x) (send x)

def realizes (X : Ω → World b c T Y z₀)
    (O : Fin r → Orbit G steps) (here away : Fin r → Prop)
    (W : Fin l → Fin n) (V P : PositiveWord l)
    (loc : ∀ x, Fin (O x).node.b → Ω)
    (send : ∀ x, Fin (O x).node.b → Fin m → Fin (O x).node.d)
    (f : Ω → Fin m) :=
  ExtraCalls.Balanced P V ∧
  (∀ x, here x → Presents (O x) (fun i => send x i
    ((X (loc x i)).chart.encode (X (loc x i)).origin (f (loc x i)))) (projection (O x) W V P)) ∧
  ∀ x, away x → (O x).ψ (evalPositive G W P) = (O x).ψ (evalPositive G W V)

theorem Ready.positive (p : Ready T S O both here away W U₀ R₀ s₀ idx E H loc send)
    {f : Fin t → Ω → Fin m} (h : ∀ i, Emits X S L (f i)) (room : L*H ≤ N) :
    ∃ P : Dictionary l t, ∀ i,
      realizes X O here away W (copies (tail U₀ R₀ w) N) (P i) loc send (f i) := by
  obtain ⟨layout⟩ := AtRows.layout U₀ R₀ s₀
  obtain ⟨v,u⟩ := CosetWords.finite_selection (fun i (v : SignedWord q) =>
    v.length ≤ L ∧ ∀ ω, evalWord T (S ω) v =
      (X ω).chart.encode (X ω).origin (f i ω)) h
  obtain ⟨P,g⟩ := AtRows.realize_all layout idx v
    (fun _ _ _ => p.mobile _) (fun i => Nat.le_trans (Nat.mul_le_mul_right H (u i).1) room)
    p.rest (fun x a _ _ _ => p.off x a _)
  refine ⟨P,fun i => ⟨(g i).1,?_,(g i).2.2⟩⟩
  intro x a
  rw [(g i).2.1 x (p.keep x a)]
  exact (p.on x a).read _ (u i).2

section

/-! ## The alphabet of row-table and record queries -/

set_option genInjectivity false in
inductive Entry (b c a d : Nat) where
  | origin (i : Fin b)
  | used (i : Fin b)
  | point (l : Fin c) (i j : Fin b)
  | turn (l : Fin c) (i : Fin b) (x y : Fin a)
  | inversePoint (l : Fin c) (i j : Fin b)
  | inverseTurn (l : Fin c) (i : Fin b) (x y : Fin a)
  | record (i : Fin d)

def Entry.holds (X : World b c T Y z₀) (R : Fin d → Prop) : Entry b c a d → Prop
  | .origin i => X.chart.name X.origin = i
  | .used i => X.used i
  | .point l i j => (X.table (X.letter l)).toPoint i = j
  | .turn l i x y => (X.table (X.letter l)).turn i x = y
  | .inversePoint l i j => (X.table (X.G.inv (X.letter l))).toPoint i = j
  | .inverseTurn l i x y => (X.table (X.G.inv (X.letter l))).turn i x = y
  | .record i => R i

def Entry.dec (X : World b c T Y z₀) (R : Fin d → Prop) [DecidablePred R]
    (e : Entry b c a d) : Decidable (e.holds X R) := by
  cases e <;> unfold holds <;> first | exact inferInstance | unfold World.used real; exact inferInstance

def Entry.value (X : World b c T Y z₀) (R : Fin d → Prop) [DecidablePred R]
    (e : Entry b c a d) : Fin m :=
  letI := e.dec X R
  if e.holds X R then Y z₀ else T.one

variable {R₁ : Ω → Fin d → Prop}

theorem Bank.entry (p : Bank X S J) (model : Model T Y C v k) (fit : b ≤ 2^k)
    (data : Tables (input X S) (height k) X) (records : RecordPorts X S J R₁)
    (e : Entry b c a d) :
    Wire (input X S) (height k) (fun ω => e.holds (X ω) (R₁ ω)) := by
  cases e with
  | origin i => exact data.origin i
  | used i => exact data.used i
  | point l i j => exact (data.forward l).point i j
  | turn l i x y => exact (data.forward l).turn i x y
  | inversePoint l i j => exact (data.backward l).point i j
  | inverseTurn l i x y => exact (data.backward l).turn i x y
  | record i =>
    have ge : 1 ≤ visibility 0 k := by
      unfold visibility MatrixReader.selectDepth firstDepth
      repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact (p.record model fit records i).mono
      (Nat.le_trans (Nat.add_le_add_right ge _) (height_ge k))

theorem Bank.entries (p : Bank X S J) (model : Model T Y C v k) (fit : b ≤ 2^k)
    (data : Tables (input X S) (height k) X) (records : RecordPorts X S J R₁)
    [∀ ω, DecidablePred (R₁ ω)] (e : Entry b c a d) :
    Emits X S (gateCost b C v k (height k)) (fun ω => e.value (X ω) (R₁ ω)) := by
  obtain ⟨w,l,u⟩ := p.emit model fit (p.entry model fit data records e) (Y z₀)
  refine ⟨w,l,fun ω => ?_⟩
  dsimp only [Entry.value]
  let _ := e.dec (X ω) (R₁ ω)
  by_cases h : e.holds (X ω) (R₁ ω)
  · rw [ite_eq_left h]; exact (u ω).1 h
  rw [ite_eq_right h,Row.auto_one ((X ω).chart.auto _)]
  exact (u ω).2 h

end

/-! ## 8.19. Reading tables from a row with two reader gates and one positive reference -/

def repetitions (b C v k H : Nat) := (gateCost b C v k (height k)+1)*H+1

theorem reading (Z : Columns b a s₀ q) (model : Model T Y C v k) (fit : b ≤ 2^k)
    (short : w.length ≤ 2^k) (tour : Transport.Universal K w)
    (size : ∀ ω, (X ω).d ≤ K) (go : ∀ ω, (X ω).reaches)
    {empty} (base : ∀ ω, (X ω).letter empty = (X ω).G.one)
    {R : Ω → Fin d → Prop} [∀ ω, DecidablePred (R ω)]
    (records : RecordPorts X (Z.values X) Z.start R)
    (ok : Ready T (Z.values X) O both here away W U₀ R₀ s₀ Z.site E H loc send)
    (list : Fin t → Entry b c a d) :
    ∃ P : Dictionary l t, ∀ i, realizes X O here away W
      (copies (tail U₀ R₀ w) (repetitions b C v k H)) (P i) loc send
      (fun ω => (list i).value (X ω) (R ω)) := by
  have table := tables (Z.ports X) model fit short tour size go base
  have h := (Z.bank X model).entries model fit table records
  refine ok.positive (f:=fun i ω => (list i).value (X ω) (R ω)) (fun i => h (list i)) ?_
  exact Nat.le_trans (Nat.mul_le_mul_right H (Nat.le_succ _)) (Nat.le_succ _)

end SWP.TempLabels
