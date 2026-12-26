import SWP.S08OrbitComparisons.Assembly.EraseOuter

/-! # Accessible transports of the three letters and the original spacer -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target target_one target_mul)
open SWP.Affine (gp)
open SWP.Boundary (Known)
open SWP.CosetReader (Wire)
variable {a b c d e f h k l m n p q r s t u v C K H L M N : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type}
  {I : Ω → ι → Bool} {i j : Int} {y : Fin d} {P : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
open SWP.ControlGate (Board Place)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {R₀ : Plan Γ S U Θ l}
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {place : Place O T}
variable {P₀ : Θ × Fin r → Prop} {F₀ : Θ × Fin r → Fin m} {I₀ : Θ × Fin r → ι → Bool}
open SWP.ControlGate (price)
open SWP.CosetReader (Value)
variable {D : World d T Y p} {W₀ : Ω → World d T Y p} {E : Θ × Fin r → World d T Y p}
  {w₃ : PositiveWord 3}
open SWP.Boundary (Visible Table)
open SWP.CosetReader (any)

section

abbrev Element (E : Ω → World d T Y p) := ∀ ω, Fin (E ω).D.n

def times (E : Ω → World d T Y p) (f g : Element E) : Element E :=
  fun ω => (E ω).D.G.mul (f ω) (g ω)

structure Seen (I : Ω → ι → Bool) (h : Nat) (E : Ω → World d T Y p)
    (f : Element E) : Prop where
  known : Visible I h (fun ω => (E ω).photo (f ω))
  live : ∀ ω, (E ω).D.live (target (E ω).D.A (f ω) (E ω).D.origin)

structure Move (I : Ω → ι → Bool) (h : Nat) (E : Ω → World d T Y p)
    (f : Element E) : Prop where
  edge : Edges I h (fun ω => (E ω).D) (fun ω => (E ω).D.book.table (f ω))
  closed : ∀ ω i, (E ω).D.live i → (E ω).D.live (target (E ω).D.A (f ω) i)

variable {f₁ f₂ : Element W₀}

theorem Seen.same (a : Seen I h W₀ f₁) (e : ∀ ω, f₁ ω = f₂ ω) :
    Seen I h W₀ f₂ := by
  constructor
  · exact ⟨fun i => (a.known.point i).congr (fun ω => by rw [e]),
      fun z y => (a.known.turn z y).congr (fun ω => by rw [e])⟩
  intro ω
  rw [← e]
  exact a.live _

theorem Seen.step (obs : Seen I h W₀ f₁) (b : Move I u W₀ f₂) (le : u ≤ h)
    (size : d ≤ 2^k) (few : a ≤ 2^k) :
    Seen I (more h k) W₀ (times W₀ f₁ f₂) := by
  refine ⟨follow obs.known (b.edge.mono le) obs.live
    (fun ω => (W₀ ω).D.book.follow _ _ _) size few,?_⟩
  intro ω
  rw [times,target_mul]
  exact b.closed _ _ (obs.live _)

structure Moves (I : Ω → ι → Bool) (h : Nat) (E : Ω → World d T Y p) : Prop where
  go : ∀ i, Move I h E (fun ω => (E ω).D.S i)
  back : ∀ i, Move I h E (fun ω => (E ω).D.G.inv ((E ω).D.S i))
  spacer : Move I h E (fun ω => (E ω).K)
  reverse : Move I h E (fun ω => (E ω).D.G.inv (E ω).K)

theorem moves
    (a : ∀ i, Edges I h (fun ω => (W₀ ω).D) (fun ω => (W₀ ω).D.table i) ∧
      Edges I h (fun ω => (W₀ ω).D) (fun ω => (W₀ ω).D.back i))
    (b : Known I h (fun ω => (W₀ ω).D.book.table (W₀ ω).K))
    (c : Known I h (fun ω => (W₀ ω).D.book.table ((W₀ ω).D.G.inv (W₀ ω).K)))
    (size : d ≤ 2^k) :
    Moves I (h+k+1) W₀ := by
  have live (i) : Wire I (h+k) (fun ω => (W₀ ω).D.live i) := by
    apply (any (F:=fun j ω => (W₀ ω).D.live i ∧
      ((W₀ ω).D.table plain).toPoint i = j) size (fun j => (a plain).1.point i j)).congr
    exact fun _ => ⟨fun ⟨_,t,_⟩ => t,fun t => ⟨_,t,rfl⟩⟩
  have le := Nat.le_trans (Nat.le_add_right h k) (Nat.le_succ _)
  refine ⟨fun i => ⟨(a i).1.mono le,fun ω j => ((W₀ ω).D.closed i j).mpr⟩,
    fun i => ⟨(a i).2.mono le,fun ω j => ((W₀ ω).D.closed_inv i j).mpr⟩,
    ⟨full (b.mono (Nat.le_add_right _ _)) _ live,?_⟩,
    ⟨full (c.mono (Nat.le_add_right _ _)) _ live,?_⟩⟩
  · exact fun ω j => ((W₀ ω).D.extends_to (W₀ ω).step (W₀ ω).dest j).1.mpr
  exact fun ω j => ((W₀ ω).D.extends_to (W₀ ω).step (W₀ ω).dest j).2.mpr

end

section
variable {f₁ f₂ : Element W₀}

/-! ## Six transitions from the origin and two from an arbitrary prefix -/

def depth (h k : Nat) : Nat → Nat
  | 0 => h
  | t+1 => more (depth h k t) k

theorem floor (h k t) : h ≤ depth h k t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans ih (margin _ _)

theorem lift (h k) {i j : Nat} (le : i ≤ j) : depth h k i ≤ depth h k j := by
  obtain ⟨t,rfl⟩ := SWP.gap le
  clear le
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans ih (margin _ _)

theorem follow_one (obs : Seen I (depth h k t) W₀ f₁) (b : Move I h W₀ f₂)
    (sz : d ≤ 2^k) (few : a ≤ 2^k) :
    Seen I (depth h k (t+1)) W₀ (times W₀ f₁ f₂) :=
  obs.step b (floor _ _ _) sz few

theorem Moves.initial (m : Moves I h W₀)
    (start : Seen I h W₀ (fun ω => (W₀ ω).D.G.one)) (sz : d ≤ 2^k) (few : a ≤ 2^k) :
    Seen I (depth h k 6) W₀ (fun ω => (W₀ ω).startChange) := by
  have a₁ := follow_one (t:=0) start (m.back plain) sz few
  have a₂ := follow_one a₁ m.reverse sz few
  have a₃ := follow_one a₂ (m.back left) sz few
  have a₄ := follow_one a₃ (m.go plain) sz few
  have a₅ := follow_one a₄ m.spacer sz few
  have a₆ := follow_one a₅ (m.go plain) sz few
  apply a₆.same
  intro ω
  let G := (W₀ ω).D.G
  dsimp only [times,World.startChange]
  rw [six,G.one_mul,G.mul_assoc,G.mul_assoc,G.mul_assoc,G.mul_assoc,G.mul_assoc,G.mul_assoc,G.mul_assoc]

theorem Moves.pair (m : Moves I h W₀)
    (obs : Seen I h W₀ f₁) (sz : d ≤ 2^k) (few : a ≤ 2^k) :
    Seen I (depth h k 2) W₀ (fun ω => (W₀ ω).D.G.mul (f₁ ω) (W₀ ω).invChange) := by
  apply (follow_one (follow_one (t:=0) obs (m.go plain) sz few) (m.back left) sz few).same
  exact fun ω => (W₀ ω).D.G.mul_assoc _ _ _

def TableOf (I : Ω → ι → Bool) (h : Nat) (T : FinGroup m) (Y : Fin a → Fin m)
    (F : Ω → Fin m) :=
  ∀ i j, Wire I h (fun ω => conjugate T (F ω) (Y i) = Y j)

theorem Seen.read (v : Seen I h W₀ f₁) (mem : ∀ ω, (W₀ ω).H (f₁ ω)) :
    TableOf I h T Y (fun ω => (W₀ ω).project (f₁ ω)) := by
  intro i j
  apply (v.known.turn i j).congr
  intro ω
  let X := W₀ ω
  have e : Y ((X.photo (f₁ ω)).turn i) = conjugate T (X.project (f₁ ω)) (Y i) :=
    ((X.D.book.valid _).value _ _).trans (X.inner (mem ω) _)
  exact ⟨fun h => e.symm.trans (congrArg _ h),fun h => X.D.book.distinct _ _ (e.trans h)⟩

/-! ## Cancelling the incoming orientation at a moved frame -/

theorem World.rotate (X : World d T Y p) (g) {z} (hz : X.H z) (u) :
    Y ((X.photo (X.D.G.mul g z)).turn u) =
      conjugate T (X.project (conjugate X.D.G g z)) (Y ((X.photo g).turn u)) := by
  let v := conjugate X.D.G g z
  have hv := (X.normal g z).mpr hz
  have e : X.D.G.mul g z = X.D.G.mul v g := by
    unfold v conjugate
    rw [X.D.G.mul_assoc _ (X.D.G.inv g),X.D.G.inv_mul,X.D.G.mul_one]
  change Y (X.D.book.row _ X.D.origin u) = conjugate _ _ (Y (X.D.book.row g _ u))
  rw [e,X.D.book.turn,X.still hv,(X.D.book.valid _).value]
  exact X.inner hv _

theorem World.lookup (X : World d T Y p) (g) {z} (hz : X.H z) (i j) :
    (∃ u, (X.photo g).turn u = i ∧ (X.photo (X.D.G.mul g z)).turn u = j) ↔
      conjugate T (X.project (conjugate X.D.G g z)) (Y i) = Y j := by
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact (X.rotate g hz u).symm
  intro e
  obtain ⟨u,b⟩ := (X.photo g).onto i
  exact ⟨u,b,X.D.book.distinct _ _ (by rw [X.rotate g hz,b,e])⟩

theorem Moves.slot (m : Moves I h W₀) (obs : Seen I h W₀ f₁)
    (sz : d ≤ 2^k) (few : a ≤ 2^k) :
    TableOf I (depth h k 2+1+k) T Y (fun ω =>
      (W₀ ω).project (conjugate (W₀ ω).D.G (f₁ ω) (W₀ ω).invChange)) := by
  have e := m.pair obs sz few
  intro i j
  exact (relative (enlarge obs.known (floor _ _ _)) e.known few i j).congr
    (fun ω => (W₀ ω).lookup _ (W₀ ω).change _ _)

theorem Moves.opening (m : Moves I h W₀)
    (start : Seen I h W₀ (fun ω => (W₀ ω).D.G.one))
    (sz : d ≤ 2^k) (few : a ≤ 2^k) :
    TableOf I (depth h k 6) T Y (fun ω => (W₀ ω).project (W₀ ω).startChange) :=
  (m.initial start sz few).read (fun ω => (W₀ ω).point.first_mem (W₀ ω).change _)

/-! ## First-return comparisons from virtual boundaries -/

def travel (X : World d T Y p) (w : PositiveWord 3) (t) (u) :=
  X.D.G.mul (gp X.D.G (X.path w) t) (X.path u)

def Entry (X : World d T Y p) (w : PositiveWord 3) (s t : Nat) :=
  X.beta (gp X.D.G (X.path w) (t*s))

def Views (I : Ω → ι → Bool) (h : Nat) (E : Ω → World d T Y p)
    (w : PositiveWord 3) :=
  ∀ t u, TwoEnds.Prefix u w → Seen I h E (fun ω => travel (E ω) w t u)

theorem World.accessible (X : World d T Y p) (w t u) :
    X.D.live (target X.D.A (travel X w t u) X.D.origin) := by
  unfold travel World.path
  rw [← Prepare.value,← word_eval_append,Boundary.run]
  exact Transport.reachable _ _ _

theorem views (a : ∀ (t : Nat) u, TwoEnds.Prefix u w₃ →
    Visible I h (fun ω => atFrame (W₀ ω).D w₃ (.ofNat t) u)) : Views I h W₀ w₃ :=
  fun t u pre => ⟨a t u pre,fun ω => (W₀ ω).accessible w₃ t u⟩

theorem Views.copy (obs : Views I h W₀ w₃) (t) :
    Seen I h W₀ (fun ω => gp (W₀ ω).D.G ((W₀ ω).path w₃) t) :=
  (obs t [] ⟨w₃,rfl⟩).same (fun ω => (W₀ ω).D.G.mul_one _)

theorem Views.hit (obs : Views I h W₀ w₃) (sz : d ≤ 2^k) (t) :
    Wire I (h+1+k) (fun ω => (W₀ ω).hit w₃ t) := by
  have f : Value I h (fun ω => target (W₀ ω).D.A
      (gp (W₀ ω).D.G ((W₀ ω).path w₃) t) (W₀ ω).D.origin) := (obs.copy t).known.point
  have z : Value I h (fun ω => (W₀ ω).D.origin) := by
    apply Value.congr (F:=fun ω => target (W₀ ω).D.A (W₀ ω).D.G.one (W₀ ω).D.origin)
      (obs.copy 0).known.point
    exact fun _ => target_one _ _
  exact Trials.same f z sz

def testDepth (h k : Nat) := h+1+k+1+k+1

theorem Views.period (obs : Views I h W₀ w₃) (sz : d ≤ 2^k) (i : Fin d) :
    Wire I (testDepth h k) (fun ω => (W₀ ω).period w₃ i) := by
  have b := CosetReader.all (F:=fun j : Fin i.val => fun ω => ¬(W₀ ω).hit w₃ (j.val+1))
    (Nat.le_trans (Nat.le_of_lt i.isLt) sz) (fun j => (obs.hit sz _).neg)
  apply (((obs.hit sz (i.val+1)).mono
    (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))).both b).congr
  intro ω
  constructor
  · rintro ⟨e,n⟩
    refine ⟨Nat.succ_pos _,e,?_⟩
    intro t pt le
    cases t with
    | zero => exact (Nat.lt_irrefl _ pt).elim
    | succ t => exact n ⟨t,Nat.lt_of_succ_lt_succ le⟩
  exact fun b => ⟨b.2.1,fun j => b.2.2 _ (Nat.succ_pos _) (Nat.succ_lt_succ j.isLt)⟩

/-! ## One depth budget for comparisons, six steps and relative orientations -/

def levels (h k : Nat) := testDepth (depth h k 6) k

theorem fits (h k) :
    h ≤ levels h k ∧ testDepth h k ≤ levels h k ∧ depth h k 6 ≤ levels h k ∧
      depth h k 2+1+k ≤ levels h k := by
  let n := depth h k 6
  have le := floor h k 6
  have pad : n+1+k ≤ levels h k :=
    Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) (Nat.le_succ _)
  have f := Nat.le_trans (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)) pad
  exact ⟨Nat.le_trans le f,Nat.succ_le_succ (Nat.add_le_add_right
    (Nat.succ_le_succ (Nat.add_le_add_right (Nat.succ_le_succ le) _)) _),f,
    Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ
      (lift h k (by decide : 2 ≤ 6))) _) pad⟩

def GivenTable (I : Ω → ι → Bool) (h : Nat) (T : FinGroup m) (Y : Fin a → Fin m)
    (P : Ω → Prop) (F : Ω → Fin m) :=
  ∀ i j, Wire I h (fun ω => P ω ∧ conjugate T (F ω) (Y i) = Y j)

theorem TableOf.under {F : Ω → Fin m} {P : Ω → Prop}
    (t : TableOf I h T Y F) (p : Wire I k P) (le : h ≤ k) :
    GivenTable I (k+1) T Y P F := fun i j => p.both ((t i j).mono le)

theorem Views.beta (obs : Views I h W₀ w₃) (ex : Exponent T s) (sz : d ≤ 2^k)
    (j : Fin d) : GivenTable I (levels h k+1) T Y (fun ω => (W₀ ω).period w₃ j)
      (fun ω => Entry (W₀ ω) w₃ s (j.val+1)) := by
  intro z y
  have a := obs.copy ((j.val+1)*s)
  apply (((obs.period sz j).mono (fits h k).2.1).both
    ((a.known.turn z y).mono (fits h k).1)).congr
  intro ω
  let X := W₀ ω
  have e (b : X.period w₃ j) :
      Y ((X.photo (gp X.D.G (X.path w₃) ((j.val+1)*s))).turn z) =
        conjugate T (Entry X w₃ s (j.val+1)) (Y z) :=
    ((X.D.book.valid _).value _ _).trans
      (X.conjugator ex (w:=w₃) (t:=j.val+1) b.2.1 _)
  exact ⟨fun ⟨b,f⟩ => ⟨b,(e b).symm.trans (congrArg _ f)⟩,
    fun ⟨b,f⟩ => ⟨b,X.D.book.distinct _ _ ((e b).trans f)⟩⟩

def unitCost (C a L : Nat) := C*(L+a*L)

theorem Turns.mono (u : Turns R₀ place Y L P₀ F₀) (le : L ≤ M) :
    Turns R₀ place Y M P₀ F₀ := fun i => (u i).mono le

theorem table (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always)
    (sig : Signals R₀ place Y L I₀) (p : Wire I₀ h P₀) (g : GivenTable I₀ h T Y P₀ F₀) :
    Gives R₀ place (unitCost C a (price L h)) P₀ F₀ :=
  read ((compile data c sig p).mono (Nat.le_add_right _ _))
    ((turns_from_tests data (fun i j => compile data c sig (g i j))).mono
      (Nat.le_add_left _ _)) data

end

end SWP.Erase
