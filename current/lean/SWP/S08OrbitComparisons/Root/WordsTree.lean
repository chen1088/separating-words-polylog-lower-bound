import SWP.S07OrbitRouting.Routing.RootChunks

/-! # From both kinds of child calls to one restored solution -/

namespace SWP.RootWords
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Parent)
open SWP.LastTree (Family Refinement)
open SWP.TwoLeaves (Rest Ordinary Active)
open SWP.ControlGate (Values)
open SWP.DyadicCalendar (ceilLog)
open SWP.Periods (Tree Test)
variable {a b c d e h i j l n p q r s t u v w B C K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {gen : Fin 2 → Fin n} {S : Fin b → Fin n}
  {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop} {R : Dictionary 2 b}
  {I D : Dictionary b b} {P V W X : PositiveWord b} {tag : Fin q → Nat} {cut : Test}
  {req : Fin N → Values O} {tr tr₁ tr₂ tr₃ : Tree}
open SWP.ExtraCalls (both)
variable {F : Fin r → Nat}
open SWP.OneSplit (Both)

section
open SWP.Growth (QuasiBound)
open SWP.Successive (Short)
variable {Z : Keys O Q}

theorem active (fam : Family J A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    ExtraCalls.Selection J (Rest J A) (Active J A) :=
  LastTree.top (fam.rest pr).closed (fam.rest pr).idx (fam.rest pr).cases pr

theorem splice (h : Frame K s v gen lab O req) (keys : q ≤ K^s) (fam : Family J A)
    (neg : Done S R I J (Ordinary J tag A cut false) req L)
    (pos : Done S R I J (Ordinary J tag A cut true) req L)
    (shape : Shapes K c s S R J (Ordinary J tag A cut false) req)
    (column : Column K c s S R I J A tag cut req L) :
    Done S R I J (Rest J A) req (K^mixPower c s*L) := by
  obtain ⟨V,l,left⟩ := neg
  obtain ⟨W,r,right⟩ := pos
  have sel := OneSplit.side_choice (active fam h.prior) tag cut false
  obtain ⟨P,head⟩ := OneSplit.headers fam h.prior left (h.unitAt _ _)
    (fun i => (shape V left i).control h.big keys sel)
  obtain ⟨_,_,Z,rows,slots⟩ := column W r right V l left P head
  have paid := l.repeat (Nat.le_refl (header K c s))
  exact ⟨_,(paid.add slots.cost).mono (mix_price h.big _ _ _),
    (OneSplit.solve h.cat.covers fam.closed head rows).1⟩

end

/-! ## Branching induction with the maximum of the two subtree depths -/

def budget (K B e d : Nat) := B*(K^e)^d

theorem budget_zero (K B e) : budget K B e 0 = B := Nat.mul_one _

theorem budget_step (K B e d) : budget K B e (d+1) = K^e*budget K B e d := by
  rw [budget,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm]
  rfl

theorem budget_mono (pos : 0 < K) (le : i ≤ j) (B e) :
    budget K B e i ≤ budget K B e j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos pos) le)

theorem budget_base (pos : 0 < K) (B e d) : B ≤ budget K B e d :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos pos))

theorem budget_add (K B e i j) :
    budget K (budget K B e i) e j = budget K B e (i+j) := by
  unfold budget
  rw [Nat.pow_add,Nat.mul_assoc]

section
open SWP.Growth (QuasiBound)
open SWP.Successive (Short)
variable {Z : Keys O Q}

/-! ## Initialization with a common bound for the words and their earlier inverses -/

def limit (K a : Nat) := QuasiBound a (ceilLog K)

theorem limit_mono (h : i ≤ j) (K) : limit K i ≤ limit K j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ h)

theorem limit_add (K i j) : limit K (i+j) = limit K i * limit K j := by
  unfold limit QuasiBound
  rw [Nat.add_mul,Nat.pow_add]

theorem alphabet (big : 2 ≤ K) (letters : b ≤ K^h) : b ≤ limit K h :=
  Nat.le_trans letters (Nat.le_trans (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 _)
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (DyadicCalendar.ceilLog_positive big)))))

theorem two (big : 2 ≤ K) (a : Nat) : 2 ≤ limit K (a+1) :=
  Nat.le_trans big (Nat.le_trans (alphabet big (Nat.le_of_eq (Nat.pow_one K).symm))
    (limit_mono (Nat.le_add_left 1 a) K))

def plainPower (h w u : Nat) := LeafWords.exponent h u u u (LastTree.rate h w)
def initial (h w u : Nat) := plainPower h w u + 1 + w

def Levels (K u : Nat) (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (req : Fin N → Values O) :=
  ∃ pol B, LeafWords.Sized S J A pol K B u u ∧ B ≤ limit K u ∧
    ∀ j, LeafWords.Allowed pol (req j)

end

section
open SWP.Growth (QuasiBound)
open SWP.Successive (Short)
variable {Z : Keys O Q}

/-! ## Only the two ordinary children are needed at a third-tree split -/

/-- In the last tree the row programs use fixed error words. The inputs
only involve the two ordinary children. -/
structure Direct (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b) (I : Dictionary b b)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Test)
    (req : Fin N → Values O) (B : Nat) : Prop where
  restore : Reinstall K c s S R J A req
  left : Both J A tag cut → Shapes K c s S R J (Ordinary J tag A cut false) req
  rows : Both J A tag cut → ∀ L, B ≤ L → Column K c s S R I J A tag cut req L

theorem Direct.reduced (data : Direct K c s S R I J A tag cut req B)
    (h : Frame K s v gen lab O req) (keys : q ≤ K^s) (fam : Family J A)
    (cap : B ≤ L)
    (neg : Done S R I J (Ordinary J tag A cut false) req L)
    (pos : Done S R I J (Ordinary J tag A cut true) req L) :
    Done S R I J (Rest J A) req (K^mixPower c s*L) := by
  rcases OneSplit.dichotomy (active fam h.prior) tag cut with both|⟨dir,all⟩
  · exact splice h keys fam neg pos (data.left both) (data.rows both L cap)
  have child : Done S R I J (Ordinary J tag A cut dir) req L := by
    cases dir
    · exact neg
    exact pos
  obtain ⟨V,l,a⟩ := child
  exact ⟨V,l.mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos h.pos)),OneSplit.single all a⟩

theorem Direct.join (data : Direct K c s S R I J A tag cut req B)
    (h : Frame K s v gen lab O req) (keys : q ≤ K^s) (fam : Family J A)
    (cap : B ≤ L)
    (neg : Done S R I J (Ordinary J tag A cut false) req L)
    (pos : Done S R I J (Ordinary J tag A cut true) req L) :
    Done S R I J A req (K^factor c s v*L) := by
  rw [factor,Nat.pow_add,Nat.mul_assoc]
  exact reinstall h keys fam (data.reduced h keys fam cap neg pos) data.restore

inductive OrdinaryWork (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b) (I : Dictionary b b)
    (J : Keys O q) (tag : Fin q → Nat) (req : Fin N → Values O) (B : Nat) :
    Tree → (Fin q → Prop) → Prop where
  | leaf {A : Fin q → Prop} {d : Nat} : OrdinaryWork K c s S R I J tag req B (.leaf d) A
  | fork {T U : Tree} {A : Fin q → Prop} {cut : Test}
      (data : Direct K c s S R I J A tag cut req B)
      (left : OrdinaryWork K c s S R I J tag req B T (Ordinary J tag A cut false))
      (right : OrdinaryWork K c s S R I J tag req B U (Ordinary J tag A cut true)) :
      OrdinaryWork K c s S R I J tag req B (.fork cut T U) A

theorem OrdinaryWork.run (data : OrdinaryWork K c s S R I J tag req B tr A)
    (h : Frame K s v gen lab O req) (keys : q ≤ K^s) (fam : Family J A)
    (start : B ≤ L)
    (leaves : ∀ d C, Family J C → LastTree.Reach J tag tr A C d → Done S R I J C req L) :
    Done S R I J A req (budget K L (factor c s v) tr.depth) := by
  induction data with
  | leaf =>
    rw [Tree.depth,budget_zero]
    exact leaves _ _ fam .leaf
  | @fork T U A cut data _ _ il ir =>
    rw [Tree.depth,budget_step]
    have a := ControlGate.branches T.depth U.depth
    apply data.join h keys fam (Nat.le_trans start (budget_base h.pos _ _ _))
    · exact (il (fam.child h.prior) (fun d D g p => leaves d D g (.left p))).mono
        (budget_mono h.pos a.1 _ _)
    exact (ir (fam.child h.prior) (fun d D g p => leaves d D g (.right p))).mono
      (budget_mono h.pos a.2 _ _)

/-! ## The third period tree, including inverse companions at entry and exit -/

def EarlierKeys (J : Keys O q) (A : Fin q → Prop) (x : Fin r) :=
  ∃ z y, A z ∧ Parent J z y ∧ Prior O x y

def Saved (S : Fin b → Fin n) (I : Dictionary b b) (J : Keys O q) (A : Fin q → Prop) :=
  ∀ x, EarlierKeys J A x → (O x).good S I

def Inverters (K h w : Nat) (S : Fin b → Fin n) (I : Dictionary b b)
    (X : Refinement J Z F (K^10)) (A : Fin q → Prop) (tr : Tree) :=
  ∀ d C, LastTree.Reach Z X.color tr (X.Back A) C d →
    ∃ D t M, LastTree.Result K h w d S Z C F I D t M

theorem prefix_le (c s v) : prefixPower c s ≤ factor c s v :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) (Nat.le_add_left _ _)

/-! ## Entry inverses after ordinary or extra calls in the first two trees -/

structure Entry (K h w : Nat) (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (tr : Tree) (I : Dictionary b b) (F : Fin r → Nat) (Z : Keys O Q)
    (X : Refinement J Z F (K^10)) : Prop where
  saved : Saved S I J A
  short : Short I (w*(ceilLog K*ceilLog K))
  cap : ∀ u, A u → ∀ x, Parent J u x → F x ≤ K^10
  inv : Inverters K h w S I X A tr

end

section
open SWP.Growth (QuasiBound)
open SWP.Successive (Short)
variable {Z : Keys O Q}

/-! ## Run all three trees and account for one refinement -/

def depth (T U V : Tree) := T.depth + U.depth + V.depth + 1

theorem depth_le (big : 2 ≤ K) (trees : LastTree.Three K L e i j tr₁ tr₂ tr₃) :
    depth tr₁ tr₂ tr₃ ≤ (LastTree.depth i j + 1) * ceilLog K := by
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add trees.total (DyadicCalendar.ceilLog_positive big)

/-! ## A uniform squared-logarithm exponent at the root -/

theorem bound_one (K a) : Reduce.bound a (ceilLog K) 1 = limit K a := by
  have e : 1^a = (1 : Nat) := by
    induction a with
    | zero => rfl
    | succ a ih => rw [Nat.pow_succ,ih]
  rw [Reduce.bound,e,Nat.mul_one]
  rfl

theorem price (K a e : Nat) (fit : d ≤ t*ceilLog K) :
    budget K (limit K a) e d ≤ limit K (a+e*t) := by
  rw [← bound_one,← bound_one]
  exact Reduce.tree (DyadicCalendar.ceilLog_spec K).1 (Nat.le_refl 1)
    (Nat.le_refl _) (Nat.le_refl _) fit

def exponent (c s v h w u i j : Nat) := initial h w u + factor c s v*(LastTree.depth i j + 1)

end

end SWP.RootWords
