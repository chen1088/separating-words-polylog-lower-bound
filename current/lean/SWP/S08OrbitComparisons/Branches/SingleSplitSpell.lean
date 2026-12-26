import SWP.S08OrbitComparisons.Branches.SingleSplitLogic

/-! # Signed products on a candidate's valid inputs -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World Model Candidates Bank)
open SWP.EdgeRead (frame)
open SWP.LocalActions (ActsBy)
open SWP.Outer (Auto)
open SWP.CosetReader (Wire Value)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h k l m n p q r s t u v B C K H L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {Y : Fin a → Fin m} {z₀ x y : Fin a} {ι Ω : Type} {I : Ω → ι → Bool}
  {X : Ω → World b c T Y z₀} {γ : Fin m → Fin m} {V : World b c T Y z₀} {i j : Fin V.d}
  {g : Fin V.n} {z : Fin m} {D : Fin r → Fin c} {S : Ω → Fin q → Fin m} {J : Fin b → Fin a → Fin q}
variable {A : Directory X D B} {F : Ω → Fin b} {Z : Ω → Fin a}
open SWP.CosetReader (product)
variable {l₀ o₀ : Fin c} {χ : Ω → Fin B → Fin p → Fin a} {f₀ f₁ : Ω → Fin m} {ok : Ω → Prop}
  {idx : Fin a → Fin q}

def Spell (T : FinGroup m) (S : Ω → Fin q → Fin m) (ok : Ω → Prop)
    (L : Nat) (f : Ω → Fin m) :=
  ∃ w : SignedWord q, w.length ≤ L ∧ ∀ ω, ok ω → evalWord T (S ω) w = f ω

theorem Spell.mono (p : Spell T S ok L f₀) (e : L ≤ M) : Spell T S ok M f₀ := by
  obtain ⟨w,l,v⟩ := p
  exact ⟨w,Nat.le_trans l e,v⟩

theorem Spell.congr (p : Spell T S ok L f₀) (e : ∀ ω, f₀ ω = f₁ ω) :
    Spell T S ok L f₁ := by
  obtain ⟨w,l,v⟩ := p
  exact ⟨w,l,fun ω a => (v ω a).trans (e ω)⟩

theorem Spell.mul (p : Spell T S ok L f₀) (q : Spell T S ok M f₁) :
    Spell T S ok (L+M) (fun ω => T.mul (f₀ ω) (f₁ ω)) := by
  obtain ⟨w,l,v⟩ := p
  obtain ⟨u,m,g⟩ := q
  exact ⟨w++u,by rw [List.length_append];exact Nat.add_le_add l m,
    fun ω a => by rw [CosetWords.eval_append,v ω a,g ω a]⟩

theorem Spell.inv (p : Spell T S ok L f₀) : Spell T S ok L (fun ω => T.inv (f₀ ω)) := by
  obtain ⟨w,l,v⟩ := p
  exact ⟨CosetWords.inverse w,by rw [CosetWords.inverse_length]; exact l,
    fun ω a => by rw [CosetWords.eval_inverse,v ω a]⟩

theorem Spell.list {α : Type} {f : Ω → α → Fin m}
    (p : ∀ j, Spell T S ok L (fun ω => f ω j)) (l : List α) :
    Spell T S ok (l.length*L) (fun ω => product T (f ω) l) := by
  induction l with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | cons j l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (p j).mul ih

def queryCost (a C v k h) := a * (16^h * TempLabels.lookup C v k)

theorem Probe.spell (p : Probe T Y (TempLabels.bits Y S) h f₀)
    (d : Model T Y C v k) (basis : TempLabels.Basis T Y S ok idx) :
    Spell T S ok (queryCost a C v k h) f₀ := by
  obtain ⟨w,u⟩ := CosetWords.finite_selection (fun j (w : SignedWord q) =>
    w.length ≤ 16^h*TempLabels.lookup C v k ∧ ∀ ω, ok ω →
      (f₀ ω = Y j → evalWord T (S ω) w = Y j) ∧
      (f₀ ω ≠ Y j → evalWord T (S ω) w = T.one))
    (fun j => basis.compile d (p.wire j) (Y j))
  refine ⟨TempLabels.join a w,TempLabels.join_length (fun j => (u j).1),?_⟩
  intro ω h
  obtain ⟨j,e⟩ := p.range ω
  have other (i) (ne : j ≠ i) := ((u i).2 ω h).2
    (fun a => ne (d.data.distinct _ _ (e.symm.trans a)))
  rw [TempLabels.join_eval j other,((u j).2 ω h).1 e,e]

/-! ## Recovering the value of the inverse header followed by the reference header -/

theorem operand (d : Model T Y C v k) (basis : TempLabels.Basis T Y S ok idx)
    (read : ∀ x, Probe T Y (TempLabels.bits Y S) h
      (fun ω => conjugate T (f₀ ω) (Y x))) (e : Mixed.Letter a) :
    Spell T S ok (queryCost a C v k h+1) (fun ω => Mixed.readLetter T Y (f₀ ω) e) := by
  obtain ⟨x,b,t⟩ := e
  have plain : Spell T S ok (queryCost a C v k h+1) (fun _ => Y x) :=
    ⟨TempLabels.atom (idx x),Nat.le_add_left 1 _,
      fun ω u => (TempLabels.eval_atom _ _ _).trans (basis.fixed ω u x)⟩
  have mixed := ((read x).spell d basis).mono (Nat.le_succ _)
  cases b <;> cases t
  · exact plain.inv
  · exact plain
  · exact mixed.inv
  exact mixed

theorem mixed (d : Model T Y C v k) (basis : TempLabels.Basis T Y S ok idx)
    (read : ∀ x, Probe T Y (TempLabels.bits Y S) h
      (fun ω => conjugate T (f₀ ω) (Y x))) (r : Mixed.Word a) :
    Spell T S ok (r.length*(queryCost a C v k h+1))
      (fun ω => Mixed.eval T Y (f₀ ω) r) := by
  induction r with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | cons e r ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (operand d basis read e).mul ih

def correction (V : World b c T Y z₀) (z) := V.chart.decode V.origin z

def correctCost (a C v k h) := C * (queryCost a C v k (innerDepth h k)+1)

theorem read_correction (d : Model T Y C v k) (basis : TempLabels.Basis T Y S ok idx)
    (data : Data (TempLabels.bits Y S) h k A)
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin
      (diff (X ω) l₀ o₀) (f₀ ω)) :
    Spell T S ok (correctCost a C v k h) (fun ω => correction (X ω) (f₀ ω)) := by
  have read (x) : Probe T Y (TempLabels.bits Y S) (innerDepth h k)
      (fun ω => conjugate T (correction (X ω) (f₀ ω)) (Y x)) := by
    refine ⟨?_,inner_bit d data.tables data.fit acts x⟩
    intro ω
    obtain ⟨i,e⟩ := d.data.normal (correction (X ω) (f₀ ω)) x
    exact ⟨_,e.symm⟩
  obtain ⟨w,l,e⟩ := d.data.reads
  exact ((mixed d basis read w).mono (Nat.mul_le_mul_right _ l)).congr (fun ω => e _)

section
variable {wants : Ω → Fin B → Prop} [∀ ω, DecidablePred (wants ω)]

/-! ## Matching a record field and multiplying its decoded probe spelling -/

def gated (wants : Ω → Fin B → Prop) [∀ ω, DecidablePred (wants ω)]
    (χ : Ω → Fin B → Fin p → Fin a) (x : Fin a) (ω i t) :=
  if wants ω i then χ ω i t else x

theorem select_digit (flag : ∀ i, Wire I h (fun ω => wants ω i))
    (given : ∀ i t, Value I h (fun ω => χ ω i t)) (x i t) :
    Value I (h+1+1+1) (fun ω => gated wants χ x ω i t) := by
  intro j
  have a := ((flag i).both (given i t j)).mono (Nat.le_succ _)
  have b := (flag i).neg.both (Wire.constant I _ (x = j))
  apply (a.either b).congr
  intro ω
  dsimp only [gated]
  by_cases k : wants ω i
  · rw [ite_eq_left k]
    exact ⟨fun u => u.elim And.right (fun p => (p.1 k).elim),fun e => .inl ⟨k,e⟩⟩
  rw [ite_eq_right k]
  exact ⟨fun u => u.elim (fun p => (k p.1).elim) And.right,fun e => .inr ⟨k,e⟩⟩

def payload (A : Directory X D B)
    (χ : Ω → Fin B → Fin p → Fin a) (ω) (i : Fin (X ω).d) :=
  product T (fun j => Y (χ ω (A.rank ω i) j)) (Catalog.points p)

theorem mismatch (unit : Y x = T.one) (A : Directory X D B) (ω i)
    (no : ¬wants ω (A.rank ω i)) :
    payload A (gated wants χ x) ω i = T.one := by
  unfold payload
  generalize Catalog.points p = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [product,ih,T.mul_one]
    dsimp only [gated]
    rw [ite_eq_right no,unit]

theorem mapped {α : Type} (a : Auto T γ) (f : α → Fin m) (l) :
    product T (fun j => γ (f j)) l = γ (product T f l) := by
  induction l with
  | nil => exact (Row.auto_one a).symm
  | cons j l ih => rw [product,product,ih,a.mul]

def requestCost (a C v k h p) := p*queryCost a C v k (digitDepth h k)

theorem read_request (d : Model T Y C v k) (basis : TempLabels.Basis T Y S ok idx)
    (data : Data (TempLabels.bits Y S) h k A)
    (given : ∀ i t, Value (TempLabels.bits Y S) h (fun ω => χ ω i t)) (l) :
    Spell T S ok (requestCost a C v k h p)
      (fun ω => send (X ω) l (payload A χ ω (whereAt (X ω) l))) := by
  have t := Spell.list (f:=fun ω j => send (X ω) l (Y (digit A χ l ω j)))
    (fun j => (data.digit d l given j).spell d basis) (Catalog.points p)
  rw [catalog_points_length] at t
  exact t.congr (fun ω => mapped (send_auto (X ω) l)
    (fun j => Y (digit A χ l ω j)) _)

end

section
variable {L₀ : Fin N → Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
  {base : Fin N → Ω → Fin m}

/-! ## One program for the requested coordinate followed by the correction -/

def price (a C v k h p) := requestCost a C v k h p + correctCost a C v k h

def result (A : Directory X D B) (χ : Ω → Fin B → Fin p → Fin a)
    (l : Fin c) (f : Ω → Fin m) (ω) :=
  T.mul (send (X ω) l (payload A χ ω (whereAt (X ω) l))) (correction (X ω) (f ω))

theorem program (model : Model T Y C v k) (bank : Bank X S J)
    (data : Data (TempLabels.input X S) h k A)
    (given : ∀ i t, Value (TempLabels.input X S) h (fun ω => χ ω i t))
    (acts : ∀ ω, ActsBy (X ω).act (X ω).spin T (X ω).origin
      (diff (X ω) l₀ o₀) (f₀ ω)) :
    Candidates X S (price a C v k h p) (result A χ l₀ f₀) := by
  intro j
  have u := bank.start model j
  have a := read_request model u data given l₀
  have b := read_correction model u data acts
  exact a.mul b

theorem value (A : Directory X D B) (χ : Ω → Fin B → Fin p → Fin a)
    (l : Fin c) (f : Ω → Fin m) (ω) :
    (X ω).chart.encode (X ω).origin (result A χ l f ω) =
      T.mul (frame (X ω).act (X ω).spin (inv (X ω) l) (X ω).origin
        (payload A χ ω (whereAt (X ω) l))) (f ω) := by
  rw [result,((X ω).chart.auto _).mul,send,correction,
    (X ω).chart.right,(X ω).chart.right]

structure Plans (I : Ω → ι → Bool) (h k : Nat) (A : Directory X D B)
    (headers : Fin N → Fin c) (ref : Fin c)
    (slots : Fin N → Ω → Fin B → Fin p → Fin a) (base : Fin N → Ω → Fin m) : Prop where
  data : Data I h k A
  digits : ∀ j i t, Value I h (fun ω => slots j ω i t)
  acts : ∀ j ω, ActsBy (X ω).act (X ω).spin T (X ω).origin
    (diff (X ω) (headers j) ref) (base j ω)

def outputs (A : Directory X D B) (headers : Fin N → Fin c)
    (slots : Fin N → Ω → Fin B → Fin p → Fin a) (base : Fin N → Ω → Fin m) (j) :=
  result A (slots j) (headers j) (base j)

theorem Plans.all (p₀ : Plans (TempLabels.input X S) h k A L₀ o₀ slots base)
    (model : Model T Y C v k) (bank : Bank X S J) (j) :
    Candidates X S (price a C v k h p) (outputs A L₀ slots base j) :=
  program model bank p₀.data (p₀.digits j) (p₀.acts j)

end

section
variable {L₀ : Fin N → Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
  {base : Fin N → Ω → Fin m}
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Section (NormalIn)
open SWP.CosetWords (Whole)
open SWP.WordMerge (copies)
open SWP.ExtraCalls (Keys AuxAt Selection)
open SWP.TwoLeaves (Ordinary Active Rest)
open SWP.LastTree (Response)
variable {steps : List Step} {O : Fin s → Orbit G steps} {Z₀ : Keys O u} {fam : Fin u → Prop}
  {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m}
  {want : ∀ x, Fin (O x).m} {g₀ : Fin n} {W : Fin l → Fin n} {H₀ : Fin n → Prop}
  {P V₀ P₂ V₂ : PositiveWord l}

/-! ## Shared simple and auxiliary tests form a normal subgroup -/

def side (Z : Keys O u) (A : Fin u → Prop) (tag : Fin u → Nat)
    (cut : Periods.Test) (d : Bool) (i) := Active Z A i ∧ cut.answer (tag i) = d

theorem side_choice (sel : Selection Z₀ (Rest Z₀ fam) (Active Z₀ fam)) (tag cut d) :
    Selection Z₀ (Ordinary Z₀ tag fam cut d) (side Z₀ fam tag cut d) := by
  refine ⟨fun i => ExtraCalls.both (sel.cases i) (Decidable.em _),fun i h => h.1.1,?_⟩
  exact fun i p => ⟨⟨p.1.2.1,fun _ => p.2⟩,fun v h => p.1.2.2 _ h.1⟩

def branch (Z : Keys O u) (A : Fin u → Prop) (tag : Fin u → Nat)
    (cut : Periods.Test) (d : Bool) (x) := side Z A tag cut d (Z.key x)

def shared (Z : Keys O u) (A : Fin u → Prop) (g : Fin n) :=
  (∀ x, Rest Z A (Z.key x) → ¬Active Z A (Z.key x) → (O x).ψ g = (O x).A.one) ∧
  ∀ x i, AuxAt O x i → Rest Z A (Z.aux x i) →
    OrbitTests.Auxiliary (O x).A (O x).ψ steps i g

theorem subgroup (Z : Keys O u) (A : Fin u → Prop) : NormalIn G Whole (shared Z A) := by
  have simple (x) := (OrbitTests.test_normal (O x).node.action steps 0).2.1
  have aux (x i) := (OrbitTests.test_normal (O x).node.action steps i).2.2.2.1
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => trivial,?_⟩
  · exact ⟨fun x _ _ => (simple x).group.1,fun x i _ _ => (aux x i).group.1⟩
  · intro g h a b
    exact ⟨fun x r p => (simple x).group.2.1 _ _ (a.1 _ r p) (b.1 _ r p),
      fun x i r p => (aux x i).group.2.1 _ _ (a.2 _ _ r p) (b.2 _ _ r p)⟩
  · intro g a
    exact ⟨fun x r p => (simple x).group.2.2 _ (a.1 _ r p),
      fun x i r p => (aux x i).group.2.2 _ (a.2 _ _ r p)⟩
  intro g _ h a
  exact ⟨fun x r p => (simple x).stable _ trivial _ (a.1 _ r p),
    fun x i r p => (aux x i).stable _ trivial _ (a.2 _ _ r p)⟩

theorem passes {d} (h : Response Z₀ (Ordinary Z₀ tag fam cut d)
    (side Z₀ fam tag cut d) want g₀) : shared Z₀ fam g₀ := by
  refine ⟨fun x a n => h.rest _ ⟨a,fun p => (n p).elim⟩ (fun r => n r.1),?_⟩
  intro x i aux a
  apply h.auxiliary x i aux
  exact ⟨a,fun p => (TwoLeaves.Simple.disjoint p.1 ⟨x,i,aux,rfl⟩).elim⟩

def Keeps (G : FinGroup n) (W : Fin l → Fin n) (H : Fin n → Prop)
    (P V : PositiveWord l) := H (ExtraCalls.diff G W P V)

theorem unchanged (normal : NormalIn G Whole H₀) (W : Fin l → Fin n) (P) :
    Keeps G W H₀ P P := by
  rw [Keeps,Row.unchanged]
  exact normal.group.1

theorem Keeps.join (p : Keeps G W H₀ P V₀) (q : Keeps G W H₀ P₂ V₂)
    (normal : NormalIn G Whole H₀) : Keeps G W H₀ (P++P₂) (V₀++V₂) := by
  rw [Keeps,Prepare.difference]
  exact normal.group.2.1 _ _ p (normal.stable _ trivial _ q)

end

section
variable {L₀ : Fin N → Fin c} {slots : Fin N → Ω → Fin B → Fin p → Fin a}
  {base : Fin N → Ω → Fin m}
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Section (NormalIn)
open SWP.CosetWords (Whole)
open SWP.WordMerge (copies)
open SWP.ExtraCalls (Keys AuxAt Selection)
open SWP.TwoLeaves (Ordinary Active Rest)
open SWP.LastTree (Response)
variable {steps : List Step} {O : Fin s → Orbit G steps} {Z₀ : Keys O u} {fam : Fin u → Prop}
  {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m}
  {want : ∀ x, Fin (O x).m} {g₀ : Fin n} {W : Fin l → Fin n} {H₀ : Fin n → Prop}
  {P V₀ P₂ V₂ : PositiveWord l}
open SWP.AtRows (Executes projection reads answer tail Layout)
open SWP.Interval (power)
open SWP.Prepare (Requested sign atTime)
open SWP.ReadingInterval (Spells)
open SWP.Boundary (Stops)
variable {on : Fin s → Prop} {w : PositiveWord c} {st : Stops w} {U₁ : Dictionary l c}

/-! ## Maintaining every shared test during the signed row conversion -/

def Offered (O : Fin s → Orbit G steps) (on : Fin s → Prop) (W : Fin l → Fin n)
    (H₀ : Fin n → Prop) (V : PositiveWord l) (H : Nat) (P : PositiveWord l) :=
  ∃ m, ∃ T : FinGroup m, ∃ D : Fin m → Prop, ∃ z, ∃ F : Dictionary l m, ∃ K,
    0 < K ∧ FiniteSubgroup T D ∧ D z ∧ F z = P ∧ Spells T D K H ∧
    (∀ y, D y → ExtraCalls.Balanced (F y) V ∧ Keeps G W H₀ (F y) V) ∧
    ∀ x, on x → (O x).node.b ≤ K ∧ Requested T D (O x)
      (fun y => projection (O x) W V (F y))

theorem Offered.put (a : Offered O on W H₀ V₀ H P) (normal : NormalIn G Whole H₀)
    (L : Layout U₁ V₀ st) (i : Fin (w.length+1)) :
    Offered O on W H₀ (tail U₁ V₀ w) H (L.put i P) := by
  obtain ⟨m,T,D,u,F,K,k,g,d,rfl,sp,bal,req⟩ := a
  refine ⟨m,T,D,u,(fun y => L.put i (F y)),K,k,g,d,rfl,sp,?_,?_⟩
  · intro y hy
    constructor
    · rw [L.eq i]
      exact Prepare.join (fun _ => rfl) (Prepare.join (bal y hy).1 (fun _ => rfl))
    rw [Keeps,L.signal]
    exact normal.stable _ trivial _ (bal y hy).2
  intro x hx
  obtain ⟨le,q⟩ := req x hx
  exact ⟨le,AtRows.transported (g:=evalPositive G (AtRows.edges G W U₁ V₀)
    (AtRows.mark st i)) q (fun _ _ => L.projected _ _ _ _)⟩

theorem keep_run (normal : NormalIn G Whole H₀) {F : Dictionary l m}
    {ys : Fin t → Fin m} (p : ∀ j, Keeps G W H₀ (F (ys j)) V₀) :
    Keeps G W H₀ (AtRows.realize F t ys) (copies V₀ t) := by
  induction t with
  | zero => exact unchanged normal _ _
  | succ t ih =>
    rw [AtRows.realize,copies]
    exact (ih (fun j => p j.castSucc)).join (p _) normal

theorem Offered.emit (h : Offered O on W H₀ V₀ H P) (normal : NormalIn G Whole H₀)
    (i : Int) (b : Bool) :
    ∃ Q, Keeps G W H₀ Q (copies V₀ H) ∧
      Executes O on W V₀ i H Q (fun x => sign (O x).A b (projection (O x) W V₀ P)) := by
  obtain ⟨m,T,D,z,F,K,pos,group,dz,rfl,sp,bal,a⟩ := h
  obtain ⟨w,valid,eq⟩ := Prepare.common sp (Nat.le_refl _) i 0 _ (Prepare.sign_mem group dz b)
  refine ⟨AtRows.realize F H w,keep_run normal (fun j => (bal _ (valid j)).2),
    AtRows.balanced (fun j => (bal _ (valid j)).1),?_⟩
  intro x hx
  obtain ⟨le,req⟩ := a x hx
  obtain ⟨X,hX⟩ := req.coordinates pos le
  rw [AtRows.value,eq X _ hX,Prepare.signed_entry,atTime,
    show power (O x).A _ 0 = (O x).A.one from rfl,conjugate_one,← hX z dz]

end

end SWP.OneSplit
