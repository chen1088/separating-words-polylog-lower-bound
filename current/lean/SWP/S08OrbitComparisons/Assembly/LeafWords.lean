import SWP.S08OrbitComparisons.Assembly.LeafWordsInner

/-! # Verify the conditional names on the actual orbit coordinates -/

namespace SWP.LeafWords
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model term term_normal)
open SWP.Earlier (Orbit Prior)
open SWP.CosetWords (eval_append)
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Family Top Solution)
open SWP.ControlGate (Values)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h i j k l m n p q r t u v w B K L M N : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {o : Orbit G steps} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {D : Dictionary b b} {P V W : PositiveWord b}
  {F : Values O} {req : Fin N → Values O} {α β : Fin b} {U Z : SignedWord b}
open SWP.OrbitBudget (entry)
open SWP.LevelNames (Clean)
variable {ls : List Model}
variable {pol : Policy O} {ord : Fin c → Nat} {models : ∀ j, FinGroup (ord j)}
  {tests : ∀ j, (Fin n → Fin (ord j)) → Prop}
open SWP.LevelNames (Holds Short Readers Named)
variable {H₀ : Fin n → Prop}
variable {plan : Alternatives G S H₀ ord d t h}

def Labels (models : ∀ k, FinGroup (ord k)) (tests : ∀ k, (Fin n → Fin (ord k)) → Prop)
    (o : Orbit G steps) (j : Fin o.node.b) (k : Fin c)
    (π : Fin n → Fin (ord k)) (f : Fin o.node.d → Fin (ord k)) :=
  tests k π ∧ Readout.Iso o.node.T (models k) f ∧ ∀ x, term G steps o.level x → π x = f (o.node.π j x)

def Report (plan : Alternatives G S H₀ ord d t h) (models : ∀ k, FinGroup (ord k))
    (tests : ∀ k, (Fin n → Fin (ord k)) → Prop)
    (o : Orbit G steps) (j : Fin o.node.b) (z : Fin o.node.d) :=
  (∃ k π f, Labels models tests o j k π f ∧ f z = (models k).one ∧
    ∀ i, plan.index i = k → ¬Holds G S π (plan.cond i)) ∨
  ∃ i π f, Labels models tests o j (plan.index i) π f ∧ f z = plan.target i ∧
    Holds G S π (plan.cond i) ∧
    ∀ j, j ≠ i → plan.index j = plan.index i → ¬Holds G S π (plan.cond j)

theorem Report.value {j z} (p : Report plan models tests o j z)
    (w : Produces plan models tests U) (a : term G steps o.level (evalWord G S U)) :
    o.node.π j (evalWord G S U) = z := by
  rcases p with ⟨k,π,f,⟨ok,iso,eq⟩,e,no⟩|⟨i,π,f,⟨ok,iso,eq⟩,e,on,no⟩
  · exact iso.2 _ _ ((eq _ a).symm.trans ((w.1 k π ok no).trans e.symm))
  exact iso.2 _ _ ((eq _ a).symm.trans ((w.2 i π ok on no).trans e.symm))

def Table (plan : Alternatives G S H₀ ord d t h) (models : ∀ k, FinGroup (ord k))
    (tests : ∀ k, (Fin n → Fin (ord k)) → Prop) (o : Orbit G steps) (z : Fin o.m) :=
  ∃ v, Prepare.Presents o v z ∧ ∀ j, Report plan models tests o j (v j)

theorem Table.included {z} (p : Table plan models tests o z) : Included models tests o := by
  obtain ⟨v,_,r⟩ := p
  intro j
  rcases r j with ⟨k,π,f,h,_⟩|⟨i,π,f,h,_⟩
  · exact ⟨k,π,f,h⟩
  exact ⟨_,π,f,h⟩

theorem Table.value {z} (p : Table plan models tests o z) (w : Produces plan models tests U)
    (a : term G steps o.level (evalWord G S U)) : o.ψ (evalWord G S U) = z := by
  obtain ⟨v,b,r⟩ := p
  have e : Prepare.Presents o (fun j => o.node.π j (evalWord G S U)) (o.ψ (evalWord G S U)) :=
    ⟨_,a,rfl,fun _ => rfl⟩
  exact (e.equivalent b).mpr (fun j => (r j).value w a)

def Encodes (J : Keys O q) (A : Fin q → Prop) (i : Nat) (F : Values O)
    (plan : Alternatives G S H₀ ord d t h) (models : ∀ k, FinGroup (ord k))
    (tests : ∀ k, (Fin n → Fin (ord k)) → Prop) :=
  (∀ u, (O u).level = i → Top J A (J.key u) → Table plan models tests (O u) (F u)) ∧
  ∀ u, (O u).level = i → A (J.key u) → ¬Top J A (J.key u) →
    Table plan models tests (O u) (O u).A.one

theorem Encodes.level (p : Encodes J A i F plan models tests)
    (w : Produces plan models tests U) (a : term G steps i (evalWord G S U)) :
    Level J A i F (evalWord G S U) := by
  constructor
  · intro x l m
    exact (p.1 _ l m).value w (by rw [l];exact a)
  intro x l m no
  exact (p.2 _ l m no).value w (by rw [l];exact a)

theorem Encodes.covers (p : Encodes J A i F plan models tests)
    (pr : ∀ x y, Prior O x y ∨ ¬ Prior O x y) (fam : Family J A) :
    Covers J A i models tests := by
  intro x l m
  rcases (LastTree.top fam.closed fam.idx fam.cases pr).cases (J.key x) with a|no
  · exact (p.1 x l a).included
  exact (p.2 x l m no).included

section
open SWP.RecordRead (allowance spent)

/-! ## Construct the zero-count correction and prescription at one simple level -/

structure Data (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (pol : Policy O) (i : Nat) (models : ∀ j, FinGroup (ord j))
    (tests : ∀ j, (Fin n → Fin (ord j)) → Prop) (t h L M u B : Nat) : Prop where
  simple : ∀ j, NonabelianSimple (models j)
  names : Named G S (term G steps i) models tests u
  master : Source G S (term G steps i) models tests t h L
  readers : Readers models M
  small : u ≤ B
  cases : ∀ F, Allowed pol F → ∃ d, ∃ plan : Alternatives G S (term G steps i) ord d t h,
    d*(4*L) ≤ B ∧ Encodes J A i F plan models tests

theorem Data.write (p : Data S J A pol i models tests t h L M u B)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) (fam : Family J A)
    (ore : ModelProbes.SimpleInputs) (a : Allowed pol F) :
    Covers J A i models tests ∧ ∃ W,
      Clean G S (term G steps i) B W ∧ Level J A i F (evalWord G S W) := by
  obtain ⟨d,plan,le,ok⟩ := p.cases _ a
  obtain ⟨W,h,w⟩ := alternatives p.master p.simple ore
    (term_normal G steps i).group p.names.hom plan
  exact ⟨ok.covers pr fam,W,h.shorter le,ok.level w h.1.1⟩

theorem simple (p : Data S J A pol i models tests t h L M u B)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O)
    (fam : Family J A) (ore : ModelProbes.SimpleInputs)
    (stage : entry steps i = some (.simple ls))
    (fit : B ≤ l) (prev : Partial S J A pol i l) :
    Partial S J A pol (i+1) ((1+c*(M*6)+1)*l) := by
  intro F a
  obtain ⟨P,le,b,before⟩ := prev _ a
  obtain ⟨cover,W,w,final⟩ := p.write (cat.cases sch) fam ore a
  obtain ⟨Z,z,corr⟩ := LevelNames.correction p.names (term_normal G steps i) p.readers P
  have cleared := before.correct cat.covers fam cover z.1.1 corr
  have keep₀ := before.keep cat z.1.1
  have keep := keep₀.keep cat w.1.1
  refine ⟨(P++Z)++W,?_,(b.append z.2).append w.2,?_⟩
  · rw [List.length_append,List.length_append,Nat.succ_mul]
    have cost := RecordRead.factor u M le (Nat.le_trans p.small fit) c
    exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add_left z.1.2 _) cost)
      (Nat.le_trans w.1.2 fit)
  rw [eval_append,eval_append]
  exact keep.next stage (final.add cleared)

def Layer (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop) (pol : Policy O)
    (i B price : Nat) :=
  ∃ c, ∃ ord : Fin c → Nat, ∃ models : ∀ j, FinGroup (ord j),
    ∃ tests : ∀ j, (Fin n → Fin (ord j)) → Prop, ∃ t h L M u,
      Data S J A pol i models tests t h L M u B ∧ 1+c*(M*6)+1 ≤ 2^price

theorem increase (p : Partial S J A pol i L) (le : L ≤ M) :
    Partial S J A pol i M := by
  intro F a
  obtain ⟨U,l,b,r⟩ := p _ a
  exact ⟨U,Nat.le_trans l le,b,r⟩

theorem layer (p : Layer S J A pol i B j)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O)
    (fam : Family J A) (ore : ModelProbes.SimpleInputs)
    (stage : entry steps i = some (.simple ls))
    (fit : B ≤ l) (prev : Partial S J A pol i l) :
    Partial S J A pol (i+1) (2^j*l) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,src,cost⟩ := p
  exact increase (simple src sch cat fam ore stage fit prev) (Nat.mul_le_mul_right _ cost)

end

section
open SWP.RecordRead (allowance spent)
variable {price : Nat → Nat}

/-! ## Induction over the actual derived and simple schedule entries -/

structure Program (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (pol : Policy O) (B : Nat) (price : Nat → Nat) : Prop where
  derived : ∀ i, i < steps.length → entry steps i = some .derived → 4 ≤ 2^price i
  simple : ∀ i, i < steps.length → ∀ ls, entry steps i = some (.simple ls) →
    Layer S J A pol i B (price i)

theorem Program.run (p : Program S J A pol B price)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (ore : ModelProbes.SimpleInputs) (l) (fit : l ≤ steps.length) :
    Partial S J A pol l (allowance price l B) := by
  induction l with
  | zero => exact initial _ _ _ _ _
  | succ l ih =>
    have prev := ih (Nat.le_of_succ_le fit)
    obtain ⟨step,e⟩ := OrbitTests.exists_entry fit
    rw [RecordRead.recur]
    cases step with
    | derived =>
      exact increase (LeafWords.derived prev cat fam ore e)
        (Nat.mul_le_mul_right _ (p.derived _ fit e))
    | simple ls =>
      exact layer (p.simple _ fit _ e) sch cat fam ore e (RecordRead.initial _ _ _) prev

theorem Program.signed (p : Program S J A pol B price)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (ore : ModelProbes.SimpleInputs) (valid : ∀ j, Allowed pol (req j)) :
    Signed S J A req (allowance price steps.length B) := by
  intro j
  obtain ⟨U,le,b,t⟩ := p.run sch cat fam ore _ (Nat.le_refl _) _ (valid j)
  exact ⟨U,le,b,t.finish cat⟩

theorem extra (h : L ≤ 2^(v*k)) (pos : 0 < k) : L+1 ≤ 2^((v+1)*k) := by
  rw [Nat.succ_mul,Nat.pow_add]
  have e := Nat.mul_le_mul_left (2^(v*k))
    (show 2 ≤ 2^k from Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from pos))
  rw [Nat.mul_two] at e
  exact Nat.le_trans (Nat.add_le_add h (Nat.pow_pos (by decide))) e

theorem Program.positive (p : Program S J A pol B price)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (ore : ModelProbes.SimpleInputs) (valid : ∀ j, Allowed pol (req j))
    (inv : Inverses J A S D) (short : Successive.Short D (u*k)) (apart : Apart R α β)
    (pos : 0 < k) (letters : b ≤ 2^(h*k)) (base : B ≤ 2^(t*k))
    (cost : spent price steps.length ≤ v*k) :
    ∃ V, V.length ≤ 2^((h+(v+t+1)+u)*k) ∧ Solution S R J A req V :=
  logarithmic (p.signed sch cat fam ore valid) inv short apart letters
    (extra (RecordRead.total base cost) pos)

/-! ## Sum the actual dyadic prices using the proved orbit calendar -/

def charge (K t : Nat) := ceilLog K + (DyadicCalendar.scale K (t+1))^2

def Costs (K v : Nat) (price : Nat → Nat) :=
  ∀ l, l < DyadicCalendar.rounds K →
    price (3*l)+price (3*l+1)+price (3*l+2) ≤ v*charge K l

def runCost (K i : Nat) :=
  i*ceilLog K + DyadicCalendar.roundsSum (fun t => (DyadicCalendar.scale K t)^2) i

theorem more (K i) : runCost K (i+1) = runCost K i + charge K i := by
  rw [runCost,Nat.succ_mul,DyadicCalendar.roundsSum,runCost,charge,
    Nat.add_assoc,Nat.add_left_comm (ceilLog K),Nat.add_assoc]

theorem Costs.prefix (p : Costs K v price) (l) (le : l ≤ DyadicCalendar.rounds K) :
    spent price (3*l) ≤ v*runCost K l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [Nat.mul_succ,spent,spent,spent,more,Nat.mul_add,
      Nat.add_assoc (spent _ _),Nat.add_assoc (spent _ _)]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le le)) (p l le)

theorem total (big : 2 ≤ K) : runCost K (DyadicCalendar.rounds K) ≤ 50*(ceilLog K*ceilLog K) := by
  have a := Nat.mul_le_mul_right (ceilLog K) (DyadicCalendar.rounds_bound K)
  have e := DyadicCalendar.orbit_calendar big
  rw [Nat.mul_assoc] at a
  rw [Nat.pow_two] at e
  have h := Nat.add_le_add a e
  rw [← Nat.add_mul] at h
  exact h

theorem Costs.total (p : Costs K v price) (big : 2 ≤ K) :
    spent price (3*DyadicCalendar.rounds K) ≤ v*50*(ceilLog K*ceilLog K) := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans (p.prefix _ (Nat.le_refl _)) (Nat.mul_le_mul_left _ (LeafWords.total big))

theorem fee (a : c ≤ 2^(v*k)) (b : M ≤ 2^(u*k)) (pos : 1 ≤ k) :
    1+c*(M*6)+1 ≤ 2^((v+u+3)*k) := by
  let x := 2^((v+u)*k)
  have prod : c*M ≤ x := by
    unfold x
    rw [Nat.add_mul,Nat.pow_add]
    exact Nat.mul_le_mul a b
  have positive : 1 ≤ x := Nat.pow_pos (by decide)
  have cap : 8 ≤ 2^(3*k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 3 pos)
  rw [Nat.add_mul,Nat.pow_add,← Nat.mul_assoc,
    Nat.add_comm 1,Nat.add_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left x cap)
  change _ ≤ x*(6+2)
  rw [Nat.mul_add,Nat.mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ prod) (Nat.add_le_add positive positive)

/-! ## Derive every price and the whole calendar bound from the local model sizes -/

def index : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n+3 => index n+1

theorem index_round (l) : index (3*l) = l ∧ index (3*l+1) = l ∧ index (3*l+2) = l := by
  induction l with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ l ih =>
    rw [Nat.mul_succ]
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2.1,congrArg Nat.succ ih.2.2⟩

def rate (K u v i : Nat) := (u+v+3)*charge K (index i)

theorem charge_pos (big : 2 ≤ K) (i) : 1 ≤ charge K i :=
  Nat.le_trans (DyadicCalendar.ceilLog_positive big) (Nat.le_add_right _ _)

theorem rate_pos (big : 2 ≤ K) (u v i) : 4 ≤ 2^rate K u v i := by
  have le : 2 ≤ rate K u v i := Nat.le_trans
    (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 (u+v)))
    (Nat.le_mul_of_pos_right _ (charge_pos big _))
  exact Nat.pow_le_pow_right (by decide : 0 < 2) le

theorem rate_costs (K u v) : Costs K (3*(u+v+3)) (rate K u v) := by
  intro l _
  obtain ⟨p,q,t⟩ := index_round l
  unfold rate
  rw [p,q,t,Nat.mul_assoc,Nat.succ_mul 2,Nat.two_mul]

def Sized (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (pol : Policy O) (K B u v : Nat) :=
  ∀ i, i < steps.length → ∀ ls, entry steps i = some (.simple ls) →
    ∃ c, ∃ ord : Fin c → Nat, ∃ models : ∀ j, FinGroup (ord j),
      ∃ tests : ∀ j, (Fin n → Fin (ord j)) → Prop, ∃ t h L M w,
        Data S J A pol i models tests t h L M w B ∧
        c ≤ 2^(u*charge K (index i)) ∧ M ≤ 2^(v*charge K (index i))

theorem Sized.program (p : Sized S J A pol K B u v) (big : 2 ≤ K) :
    Program S J A pol B (rate K u v) := by
  refine ⟨fun i _ _ => rate_pos big _ _ _,?_⟩
  intro i l mods a
  obtain ⟨c,ord,models,tests,t,h,L,M,w,data,x,y⟩ := p i l mods a
  exact ⟨c,ord,models,tests,t,h,L,M,w,data,fee x y (charge_pos big _)⟩

/-! ## Positive solutions at terminal leaves with a squared-logarithm exponent -/

def exponent (h t u v w : Nat) := h+(3*(u+v+3)*50+t+1)+w

theorem leaf (big : 2 ≤ K) (rounds : steps.length = 3*DyadicCalendar.rounds K)
    (p : Sized S J A pol K B u v)
    (sch : Projective.Schreier) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (ore : ModelProbes.SimpleInputs) (valid : ∀ j, Allowed pol (req j))
    (inv : Inverses J A S D) (short : Successive.Short D (w*(ceilLog K*ceilLog K)))
    (apart : Apart R α β) (letters : b ≤ 2^(h*(ceilLog K*ceilLog K)))
    (base : B ≤ 2^(t*(ceilLog K*ceilLog K))) :
    ∃ V, V.length ≤ 2^(exponent h t u v w*(ceilLog K*ceilLog K)) ∧ Solution S R J A req V := by
  have pos := DyadicCalendar.ceilLog_positive big
  have price := (rate_costs K u v).total big
  rw [← rounds] at price
  exact (p.program big).positive sch cat fam ore valid inv short apart
    (Nat.mul_pos pos pos) letters base price

end

end SWP.LeafWords
