import SWP.S08OrbitComparisons.Branches.ControlGateBase

/-! # Compiling bounded-depth record tests into simultaneous signed programs -/

namespace SWP.ControlGate
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Selection)
open SWP.LastTree (Family Solution)
open SWP.Earlier (Orbit Prior)
open SWP.Schedule (Step)
open SWP.Prepare (Mobile atTime virtual combine blank Prepared Control)
open SWP.CosetReader (Wire Formula)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h k l m n p q r s t u v w B C K H L N Q R : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {Z : Keys O q} {x y : Fin r} {A sel : Fin q → Prop} {U : Dictionary 2 b} {V : PositiveWord b}
  {g : Fin n} {i j : Int} {req : Fin N → ∀ x, Fin (O x).m} {Y : Fin a → Fin m} {ι : Type}

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P : Fin r → Prop} {I : Fin r → ι → Bool}
variable {p₀ : Place O T}

def Signals (Γ : Board O q N) (p : Place O T) (Y : Fin a → Fin m) (L : Nat)
    (I : Fin r → ι → Bool) := ∀ i, Masks Γ p Y L (fun x => I x i = true)

def price (L h : Nat) := 16^h * L

theorem room (L h : Nat) : L ≤ price L h :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem deeper (L h : Nat) (fit : k ≤ 16) : k*price L h ≤ price L (h+1) := by
  unfold price
  rw [Nat.pow_succ,Nat.mul_comm (16^h) 16,Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ fit

theorem raise (le : l ≤ h) (L : Nat) : price L l ≤ price L h :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)

theorem branches (i j : Nat) : i ≤ max i j ∧ j ≤ max i j := by
  rw [Nat.max_def]
  by_cases h : i ≤ j
  · rw [ite_eq_left h]; exact ⟨h,Nat.le_refl _⟩
  rw [ite_eq_right h]; exact ⟨Nat.le_refl _,Nat.le_of_not_le h⟩

theorem evaluate (data : Mixed.Data T Y C) (c : Constants Γ p₀ Y L)
    (bits : Signals Γ p₀ Y L I) (b : Formula ι) :
    Masks Γ p₀ Y (price L b.depth) (fun x => b.eval (I x)) := by
  induction b with
  | bit i => exact (bits i).mono (room _ _)
  | fixed v =>
    cases v with
    | true => exact (c.on.mono (room _ _)).congr (fun _ _ => ⟨fun _ => rfl,fun _ => trivial⟩)
    | false =>
      intro i
      exact ⟨_,Spell.one _ _,fun _ _ => .inr ⟨fun h => Bool.noConfusion h,rfl⟩⟩
  | neg b ih =>
    have on : Constants Γ p₀ Y (price L b.depth) := fun i => (c i).mono (room _ _)
    apply (ih.neg on).mono
    rw [← Nat.two_mul]
    exact deeper _ _ (by decide)
  | both b d left right =>
    obtain ⟨a,e⟩ := branches b.depth d.depth
    exact (((left.mono (raise a _)).both (right.mono (raise e _)) data).mono
      (deeper _ _ (by decide)))
  | either b d left right =>
    obtain ⟨a,e⟩ := branches b.depth d.depth
    exact (((left.mono (raise a _)).either (right.mono (raise e _)) data
      (fun i => (c i).mono (room _ _))).mono (deeper _ _ (by decide)))

theorem compile (data : Mixed.Data T Y C) (c : Constants Γ p₀ Y L)
    (bits : Signals Γ p₀ Y L I) (test : Wire I h P) :
    Masks Γ p₀ Y (price L h) P := by
  obtain ⟨f,le,e⟩ := test
  exact ((evaluate data c bits f).mono (raise le _)).congr (fun x _ => e x)

/-! ## Key comparison, subset membership and first matching row -/

def Record (Z : Keys O q) (I : Fin r → ι → Bool) (B : Nat) :=
  ∃ read : Fin B → ι, ∃ pattern : Fin q → Fin B → Bool,
    ∀ x j, Z.key x = j ↔ ∀ i, I x (read i) = pattern j i

theorem literal (I : Fin r → ι → Bool) (j) (b : Bool) :
    Wire I 1 (fun x => I x j = b) := by
  cases b with
  | true => exact (Wire.bit I j).mono (Nat.zero_le _)
  | false =>
    apply (Wire.bit I j).neg.congr
    intro x
    cases I x j with
    | true => exact ⟨fun p => (p rfl).elim,fun p => Bool.noConfusion p⟩
    | false => exact ⟨fun _ => rfl,fun _ q => Bool.noConfusion q⟩

theorem Record.key (record : Record Z I B) (j) :
    Wire I (1+ceilLog B) (fun x => Z.key x = j) := by
  obtain ⟨read,pattern,eq⟩ := record
  have p := CosetReader.all (F:=fun i x => I x (read i) = pattern j i)
    (DyadicCalendar.ceilLog_spec B).1 (fun i => literal I _ _)
  exact p.congr (fun x => (eq _ _).symm)

def testDepth (B q : Nat) := (1+ceilLog B+1)+ceilLog q

theorem Record.membership (record : Record Z I B) (cases : ∀ j, sel j ∨ ¬sel j) :
    Wire I (testDepth B q) (fun x => sel (Z.key x)) := by
  have row (j) : Wire I (1+ceilLog B+1) (fun x => Z.key x = j ∧ sel j) := by
    apply (record.key j).both
    rcases cases j with p | n
    · exact (Wire.constant _ _ True).congr (fun _ => ⟨fun _ => p,fun _ => trivial⟩)
    exact (Wire.constant _ _ False).congr (fun _ => ⟨False.elim,n⟩)
  have p := CosetReader.any (F:=fun j x => Z.key x = j ∧ sel j)
    (DyadicCalendar.ceilLog_spec q).1 row
  apply p.congr
  intro x
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  exact fun h => ⟨_,rfl,h⟩

/-! ## The fixed requests supply switched inputs even at negative virtual times -/

def Supplied (Γ : Board O q N) (f : Values O) :=
  ∃ t : Fin N, Mobile Γ.Z Γ.A Γ.req Γ.span t ∧
    ∀ x, Γ.top x → Γ.req t x = f x

def copy (O : Fin r → Orbit G steps) (bit : Fin r → Bool) (f : Values O) : Values O :=
  fun x => if bit x then f x else (O x).A.one

structure Stock (Γ : Board O q N) (p : Place O T) (Y : Fin a → Fin m)
    (I : Fin r → ι → Bool) : Prop where
  full : ∀ i, Supplied Γ (p.constant (Y i))
  record : ∀ j i, Supplied Γ (copy O (fun x => I x j) (p.constant (Y i)))

theorem Supplied.shift (p : Supplied Γ f₀) (j : Int) :
    Spell Γ 1 (virtual O Γ.ref j f₀) := by
  obtain ⟨t,h,e⟩ := p
  exact (Spell.atom (Γ:=Γ) h j).congr
    (fun x a => congrArg (atTime (O x).A ((O x).ψ Γ.ref) j) (e x a))

theorem Supplied.direct (p : Supplied Γ f₀) : Spell Γ 1 f₀ :=
  (p.shift 0).congr (fun x _ => conjugate_one (O x).A (f₀ x))

theorem Spell.bit {b : Fin r → Bool} (p : Spell Γ L (copy O b f₀)) :
    Gated Γ L (fun x => b x = true) f₀ := by
  refine ⟨_,p,?_⟩
  intro x _
  by_cases h : b x = true
  · exact .inl ⟨h,ite_eq_left h⟩
  exact .inr ⟨h,ite_eq_right h⟩

theorem Stock.constants (p : Stock Γ p₀ Y I) : Constants Γ p₀ Y 1 :=
  fun i => (p.full i).direct

theorem Stock.signals (p : Stock Γ p₀ Y I) : Signals Γ p₀ Y 1 I :=
  fun j i => (p.record j i).direct.bit

theorem Stock.mask (p : Stock Γ p₀ Y I) (data : Mixed.Data T Y C) (test : Wire I h P) :
    Masks Γ p₀ Y (price 1 h) P := compile data p.constants p.signals test

theorem Stock.move (p : Stock Γ p₀ Y I) (j : ι) (i : Fin a) (time : Int) :
    Gated Γ 1 (fun x => I x j = true) (virtual O Γ.ref time (p₀.constant (Y i))) := by
  refine ⟨_,(p.record j i).shift time,?_⟩
  intro x _
  by_cases h : I x j = true
  · exact .inl ⟨h,by unfold virtual copy; rw [ite_eq_left h]⟩
  exact .inr ⟨h,by unfold virtual copy atTime; rw [ite_eq_right h,conjugate_identity]⟩

/-! ## Gated constants, lookup and selection of the requested keys -/

theorem Masks.word (p : Masks Γ p₀ Y L P) (data : Mixed.Data T Y C) (w : PositiveWord a) :
    Gated Γ (w.length*L) P (p₀.constant (evalPositive T Y w)) := by
  induction w with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact (p.one data).change (fun _ _ => Iff.rfl) (fun x _ _ => (p₀.one x).symm)
  | cons i w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((p i).mul ih).change (fun _ _ => Iff.rfl) (fun x _ _ => (p₀.mul x _ _).symm)

theorem Masks.constant (p : Masks Γ p₀ Y L P) (data : Mixed.Data T Y C) (z : Fin m) :
    Gated Γ (C*L) P (p₀.constant z) := by
  obtain ⟨w,len,rfl⟩ := data.spell z
  exact (p.word data w).mono (Nat.mul_le_mul_right _ len)

theorem Gated.control (p : Gated Γ L (fun x => sel (Γ.Z.key x)) f₀)
    (pick : Selection Γ.Z Γ.A sel) :
    Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span L f₀ := by
  obtain ⟨z,⟨w,v,len,h⟩,e⟩ := p
  refine ⟨w,v,len,?_,?_⟩
  · intro x s
    have a : Γ.top x := by exact Prepare.use_selection pick x s
    exact (h x a).trans ((e x a).elim And.right (fun no => (no.1 s).elim))
  intro x a no
  exact (h x a).trans ((e x a).elim (fun yes => (no yes.1).elim) And.right)

theorem Gated.restrict (p : Gated Γ L (fun x => sel (Γ.Z.key x) ∧ P x) f₀)
    (yes : ∀ x, Γ.top x → P x → f₁ x = f₀ x)
    (no : ∀ x, Γ.top x → ¬P x → f₁ x = (O x).A.one)
    (pick : Selection Γ.Z Γ.A sel) : Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span L f₁ := by
  obtain ⟨z,w,e⟩ := p
  apply Gated.control _ pick
  refine ⟨_,w,?_⟩
  intro x h
  rcases e _ h with ⟨⟨s,t⟩,f⟩ | ⟨a,f⟩
  · exact .inl ⟨s,f.trans (yes _ h t).symm⟩
  rcases pick.cases (Γ.Z.key x) with s | n
  · exact .inl ⟨s,f.trans (no x h (fun t => a ⟨s,t⟩)).symm⟩
  exact .inr ⟨n,f⟩

end

/-! ## A polynomial bound in the key count, record width and model cost -/

theorem price_poly (big : 2 ≤ K) (levels : h ≤ d*ceilLog K) (cost : L ≤ K^c) :
    price L h ≤ K^(8*d+c) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have bits := Nat.le_trans (DyadicCalendar.ceilLog_upper pos) (Nat.mul_le_mul_right K big)
  rw [← Nat.pow_two] at bits
  have p := Nat.pow_le_pow_left bits 4
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,
    ← Nat.pow_mul K] at p
  have power : 16^(ceilLog K) ≤ K^8 := p
  have all := Nat.pow_le_pow_left power d
  rw [← Nat.pow_mul,Nat.mul_comm,← Nat.pow_mul] at all
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_right (by decide) levels) all) cost

def levels (s : Nat) := 1+s+1+s+1

theorem key_depth (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) :
    testDepth B q+1 ≤ levels s * ceilLog K := by
  have e := Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 s
  have a := (DyadicCalendar.ceilLog_spec B).2 _ (Nat.le_trans width e)
  have b := (DyadicCalendar.ceilLog_spec q).2 _ (Nat.le_trans keys e)
  have c := DyadicCalendar.ceilLog_positive big
  unfold levels testDepth
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c a) c) b) c

def keyCost (c s : Nat) := c + (8*levels s + 0)

theorem key_bound (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) (cost : C ≤ K^c) :
    C * price 1 (testDepth B q+1) ≤ K^(keyCost c s) := by
  rw [keyCost,Nat.pow_add]
  exact Nat.mul_le_mul cost (price_poly big (key_depth big width keys) (Nat.le_refl 1))

section
variable {Γ : Board O q N} {f₀ f₁ : Values O} {P : Fin r → Prop} {I : Fin r → ι → Bool}
variable {p₀ : Place O T}

/-! ## From the requested list to arbitrary key selections and back through refinement -/

/-- Each fixed request is an identity or a constant at a model point,
possibly enabled by a record bit. This includes entries outside the probe
list itself because the mixed data include spellings for all constants. -/
def Shape (Γ : Board O q N) (K c s : Nat) (f : Values O) :=
  (∀ x, Γ.top x → f x = (O x).A.one) ∨
  ∃ m a C B, ∃ T : FinGroup m, ∃ Y : Fin a → Fin m, ∃ p : Place O T,
    ∃ ι : Type, ∃ I : Fin r → ι → Bool, ∃ P, ∃ z,
    Mixed.Data T Y C ∧ C ≤ K^c ∧ B ≤ K^s ∧ Stock Γ p Y I ∧ Record Γ.Z I B ∧
    Wire I 1 P ∧ (∀ x, Γ.top x → P x → f x = p.put x z) ∧
      (∀ x, Γ.top x → ¬P x → f x = (O x).A.one)

theorem Shape.control (shape : Shape Γ K c s f₀) (big : 2 ≤ K)
    (keys : q ≤ K^s) (pick : Selection Γ.Z Γ.A sel) :
    Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span (K^(keyCost c s)) f₀ := by
  rcases shape with off | ⟨m,a,C,B,T,Y,p,ι,I,P,z,data,cost,width,stock,record,test,on,off⟩
  · refine ⟨[],(fun _ h => nomatch h),Nat.zero_le _,?_,fun _ _ _ => rfl⟩
    exact fun x h => (off x (Prepare.use_selection pick x h)).symm
  have h := record.membership pick.cases
  have v := test.mono (show 1 ≤ testDepth B q from
    Nat.le_trans (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_succ _)) (Nat.le_add_right _ _))
  have p₁ := (stock.mask data (h.both v)).constant data z
  exact (p₁.mono (key_bound big width keys cost)).restrict on off pick

def context (S : Fin b → Fin n) (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → Values O)
    (V : PositiveWord b) (H : Nat) : Board O q N := ⟨Z,A,req,evalPositive G S V,H⟩

theorem key_control (big : 2 ≤ K) (keys : q ≤ K^s) (span : H ≤ K^e)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (unit : Prepare.Identity Z A req)
    (requests : ∀ i, Shape (context S Z A req V H) K c s (req i))
    (sol : Solution S U Z A req V) :
    LastTree.Restrict S U Z A req V (K^(keyCost c s+e+1)) :=
  Prepare.restrict big span (Nat.le_refl _) fam pr unit
    (fun _ pick i => (requests i).control big keys pick) sol

theorem forget {Y : Keys O Q} {F : Fin r → Nat}
    (X : LastTree.Refinement Z Y F R) (big : 2 ≤ K) (keys : Q ≤ K^s) (span : H ≤ K^e)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (unit : Prepare.Identity Y (X.Back A) req)
    (requests : ∀ i, Shape (context S Y (X.Back A) req V H) K c s (req i))
    (sol : Solution S U Y (X.Back A) req V) :
    ∃ W : PositiveWord b, W.length ≤ K^(keyCost c s+e+1)*V.length ∧ Solution S U Z A req W :=
  LastTree.forget X fam.closed fam.idx fam.cases pr
    (key_control big keys span (fam.back X) pr unit requests) sol

/-! ## Isolating a signed answer by key, model, index and a Boolean test -/

def maxDepth (K B q s : Nat) := testDepth B q + s*ceilLog K

def charge (s : Nat) := levels s + s + 1

theorem cap (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) :
    maxDepth K B q s + 1 + 1 ≤ charge s * ceilLog K := by
  unfold maxDepth charge
  rw [Nat.add_right_comm (testDepth B q) (s*ceilLog K) 1,
    Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (key_depth big width keys) (Nat.le_refl _))
    (DyadicCalendar.ceilLog_positive big)

theorem condition (record : Record Z I B) (pick : Selection Z A sel) (j : Fin q)
    (test : Wire I (s*ceilLog K) P) :
    Wire I (maxDepth K B q s + 1 + 1)
      (fun x => sel (Z.key x) ∧ (Z.key x = j ∧ P x)) := by
  have le := Nat.le_add_right (testDepth B q) (s*ceilLog K)
  have bit : 1+ceilLog B ≤ testDepth B q :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  exact ((record.membership pick.cases).mono (Nat.le_trans le (Nat.le_succ _))).both
    (((record.key j).mono (Nat.le_trans bit le)).both (test.mono (Nat.le_add_left _ _)))

def partCost (c s : Nat) := c + (c + (8*charge s + 0) + 1 + c + 1)

theorem part_bound (big : 2 ≤ K) (width : B ≤ K^s) (keys : q ≤ K^s) (cost : C ≤ K^c) :
    C*readCost (price 1 (maxDepth K B q s+1+1)) (K^c) ≤ K^(partCost c s) := by
  have a : Gate.Bound K c C := ⟨cost⟩
  have b : Gate.Bound K (8*charge s+0) (price 1 (maxDepth K B q s+1+1)) :=
    ⟨price_poly big (cap big width keys) (Nat.le_refl 1)⟩
  have w : Gate.Bound K c (K^c) := ⟨Nat.le_refl _⟩
  exact (a.prod (((w.plus b big).plus w big))).le

/-- One output position at one key and model. Outside this position the
specified contribution vanishes, even if a lookup there is out of range. -/
def Part (Γ : Board O q N) (K c s : Nat) (out : Values O) :=
  ∃ m a C B, ∃ T : FinGroup m, ∃ Y : Fin a → Fin m, ∃ p : Place O T,
    ∃ ι : Type, ∃ I : Fin r → ι → Bool, ∃ P, ∃ j : Fin q, ∃ f t,
    Mixed.Data T Y C ∧ C ≤ K^c ∧ B ≤ K^s ∧ Stock Γ p Y I ∧ Record Γ.Z I B ∧
    Wire I (s*ceilLog K) P ∧ Spell Γ (K^c) f ∧ Confined Γ p f t ∧
    (∀ x, Γ.top x → (Γ.Z.key x = j ∧ P x) → out x = p.put x (t x)) ∧
    (∀ x, Γ.top x → ¬(Γ.Z.key x = j ∧ P x) → out x = (O x).A.one)

theorem Part.switched (part : Part Γ K c s f₀) (big : 2 ≤ K)
    (keys : q ≤ K^s) (pick : Selection Γ.Z Γ.A sel) :
    Gated Γ (K^(partCost c s)) (fun x => sel (Γ.Z.key x)) f₀ := by
  obtain ⟨m,a,C,B,T,Y,p,ι,I,P,j,f,t,data,le,width,stock,record,test,word,loc,yes,no⟩ := part
  have mask := stock.mask data (condition record pick j test)
  have a := (confine data mask word loc).mono (part_bound big width keys le)
  obtain ⟨z,w,h⟩ := a
  refine ⟨_,w,?_⟩
  intro x u
  rcases h _ u with ⟨⟨s,t⟩,e⟩ | ⟨a,e⟩
  · exact .inl ⟨s,e.trans (yes _ u t).symm⟩
  rcases pick.cases (Γ.Z.key x) with g | off
  · exact .inl ⟨g,e.trans (no _ u (fun t => a ⟨g,t⟩)).symm⟩
  exact .inr ⟨off,e⟩

/-! ## All models, selected keys and output indices on the same reference -/

def stack (O : Fin r → Orbit G steps) : List (Values O) → Values O
  | [] => blank O
  | a::v => combine O a (stack O v)

theorem stacked (big : 2 ≤ K) (keys : q ≤ K^s) (pick : Selection Γ.Z Γ.A sel)
    (xs : List (Values O)) (parts : ∀ f ∈ xs, Part Γ K c s f) :
    Gated Γ (xs.length*K^(partCost c s)) (fun x => sel (Γ.Z.key x)) (stack O xs) := by
  induction xs with
  | nil =>
    refine ⟨_,Spell.one _ _,?_⟩
    intro x _
    exact (pick.cases _).imp (fun s => ⟨s,rfl⟩) (fun n => ⟨n,rfl⟩)
  | cons f xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((parts _ (.head _)).switched big keys pick).mul
      (ih (fun _ h => parts _ (.tail _ h)))

def Program (Γ : Board O q N) (K c s d : Nat) (f : Values O) :=
  ∃ xs : List (Values O), xs.length ≤ K^d ∧ (∀ z ∈ xs, Part Γ K c s z) ∧
    ∀ x, Γ.top x → stack O xs x = f x

theorem Program.control (a : Program Γ K c s d f₀) (big : 2 ≤ K) (keys : q ≤ K^s)
    (pick : Selection Γ.Z Γ.A sel) :
    Control Γ.Z Γ.A sel Γ.req Γ.ref Γ.span (K^(d+partCost c s)) f₀ := by
  obtain ⟨xs,len,parts,e⟩ := a
  have p := stacked big keys pick xs parts
  rw [Nat.pow_add]
  exact ((p.mono (Nat.mul_le_mul_right _ len)).change
    (fun _ _ => Iff.rfl) (fun x h _ => e x h)).control pick

theorem Program.pins {pin : ∀ x, ExtraCalls.Pin (O x)}
    (big : 2 ≤ K) (span : H ≤ K^e) (keys : q ≤ K^s)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution S U Z A req V) (unit : Prepare.Identity Z A req)
    (p : Program (context S Z A req V H) K c s d (fun x => (O x).ψ (pin x).lift)) :
    ExtraCalls.Prepared S U Z A pin V (K^(d+partCost c s+e+1)) :=
  Prepare.pins big span (Nat.le_refl _) fam pr unit sol
    (fun _ pick => p.control big keys pick)

end

end SWP.ControlGate
