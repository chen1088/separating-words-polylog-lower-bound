import SWP.S08OrbitComparisons.Branches.ControlGateTransfer

/-! # Boundary frames and the forward and inverse edge conventions -/

namespace SWP.Boundary
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target target_mul target_one frame frame_eq frame_mul frame_auto
  Response response)
open SWP.OrbitAction (Wreath Realizes)
open SWP.Support (Action)
open SWP.CosetReader (Wire)
variable {a b d e f h k l m n p q s t u v w K H : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {σ : Fin n → Fin d → Fin m → Fin m} {Y : Fin a → Fin m}
  {g z : Fin n} {ι Ω : Type} {I : Ω → ι → Bool} {i j : Fin d} {x y : Fin a}

section

set_option genInjectivity false in
structure Frame (d a : Nat) where
  point : Fin d
  turn : Fin a → Fin a
  inj : ∀ x y, turn x = turn y → x = y
  onto : ∀ y, ∃ x, turn x = y

set_option genInjectivity false in
structure Table (d a : Nat) where
  toPoint : Fin d → Fin d
  turn : Fin d → Fin a → Fin a

variable {F F₀ F₁ : Frame d a} {D E : Table d a}

def Frame.read (F : Frame d a) (T : FinGroup m) (Y : Fin a → Fin m) (i x) :=
  if i = F.point then Y (F.turn x) else T.one

def Follow (D : Table d a) (F₀ F₁ : Frame d a) :=
  F₁.point = D.toPoint F₀.point ∧ ∀ x, F₁.turn x = F₀.turn (D.turn F₀.point x)

def Back (D E : Table d a) :=
  (∀ i, E.toPoint (D.toPoint i) = i) ∧ ∀ i x, D.turn i (E.turn (D.toPoint i) x) = x

def Inverse (D E : Table d a) := Back D E ∧ Back E D

def compose (D E : Table d a) : Table d a :=
  ⟨fun i => E.toPoint (D.toPoint i),fun i x => D.turn i (E.turn (D.toPoint i) x)⟩

theorem Inverse.point (p : Inverse D E) : E.toPoint j = i ↔ D.toPoint i = j := by
  constructor
  · rintro rfl
    exact p.2.1 _
  rintro rfl
  exact p.1.1 _

theorem Inverse.probe (p : Inverse D E) :
    E.turn j x = y ↔ ∃ i, D.toPoint i = j ∧ D.turn i y = x := by
  constructor
  · rintro rfl
    refine ⟨E.toPoint j,p.2.1 _,?_⟩
    have h := p.1.2 (E.toPoint j) x
    rw [p.2.1] at h
    exact h
  rintro ⟨i,rfl,e⟩
  rw [← e]
  have h := p.2.2 (D.toPoint i) y
  rw [p.1.1] at h
  exact h

theorem Follow.turn (h : Follow D F₀ F₁) (x y) :
    D.turn F₀.point x = y ↔ ∃ z, F₀.turn y = z ∧ F₁.turn x = z := by
  rw [h.2]
  constructor
  · rintro rfl; exact ⟨_,rfl,rfl⟩
  rintro ⟨_,rfl,e⟩
  exact F₀.inj _ _ e

end

section

/-! ## The observed probe table from a wreath action and singleton lifts -/

set_option genInjectivity false in
structure Book (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m)
    (T : FinGroup m) (Y : Fin a → Fin m) where
  wreath : Wreath G T A σ
  distinct : ∀ i j, Y i = Y j → i = j
  row : Fin n → Fin d → Fin a → Fin a
  valid : ∀ g, Response A σ Y g (row g)

theorem book (p : Wreath G T A σ) (distinct : ∀ i j, Y i = Y j → i = j)
    (inv : ClassicalData.Invariant T Y) : Nonempty (Book A σ T Y) := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun g f => Response A σ Y g f)
    (response p distinct inv)
  exact ⟨⟨p,distinct,f,h⟩⟩

namespace Book
variable (b : Book A σ T Y)

def table (g : Fin n) : Table d a := ⟨target A g,b.row g⟩

def view (g : Fin n) (i : Fin d) : Frame d a :=
  ⟨target A g i,b.row g i,(b.valid g).inj i,(b.valid g).onto i⟩

theorem turn (g z i x) :
    b.row (G.mul g z) i x = b.row g i (b.row z (target A g i) x) := by
  apply b.distinct
  rw [(b.valid _).value,(b.valid _).value,(b.valid _).value,frame_mul b.wreath]

theorem unit (i x) : b.row G.one i x = x := by
  apply b.distinct
  rw [(b.valid _).value,frame,b.wreath.one]

theorem follow (g z i) : Follow (b.table z) (b.view g i) (b.view (G.mul g z) i) :=
  ⟨target_mul _ _ _ _,b.turn _ _ _⟩

theorem cancel (g z : Fin n) (h : G.mul g z = G.one) :
    Back (b.table g) (b.table z) := by
  constructor
  · intro i
    change target A _ (target A _ _) = _
    rw [← target_mul,h,target_one]
  intro i x
  change b.row g i (b.row z (target A g i) x) = x
  rw [← b.turn,h,b.unit]

theorem inverse (g) : Inverse (b.table g) (b.table (G.inv g)) :=
  ⟨b.cancel _ _ (G.mul_inv _),b.cancel _ _ (G.inv_mul _)⟩

theorem read {H : Fin n → Prop} {π : Fin d → Fin n → Fin m}
    (law : Realizes G H T π A σ) {z : Fin n} (hz : H z)
    (e : ∀ j, π j z = ReadingShift.singleton T i (Y x) j) (g u) :
    π u (conjugate G g z) = (b.view g u).read T Y i x := by
  rw [frame_eq law _ _ _ hz,e]
  unfold Frame.read ReadingShift.singleton view
  by_cases h : target A g u = i
  · rw [ite_eq_left h,ite_eq_left h.symm]
    exact ((b.valid _).value _ _).symm
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  exact (show KernelTests.Hom T T (frame A σ g u) from (frame_auto b.wreath g u).mul).one

end Book

end

section
variable {F F₀ F₁ : Ω → Frame d a} {D E : Ω → Table d a}

/-! ## An ungated list locates the source and its permutation of probe labels -/

def Read (I : Ω → ι → Bool) (h : Nat) (T : FinGroup m) (Y : Fin a → Fin m)
    (F : Ω → Frame d a) :=
  ∀ i x y, Wire I h (fun ω => (F ω).read T Y i x = Y y)

structure Visible (I : Ω → ι → Bool) (h : Nat) (F : Ω → Frame d a) : Prop where
  point : ∀ i, Wire I h (fun ω => (F ω).point = i)
  turn : ∀ x y, Wire I h (fun ω => (F ω).turn x = y)

theorem Frame.detect (F : Frame d a) (T : FinGroup m) (h : Y y ≠ T.one) (i) :
    F.point = i ↔ ∃ z, F.read T Y i z = Y y := by
  constructor
  · rintro rfl
    obtain ⟨z,e⟩ := F.onto y
    exact ⟨z,by rw [Frame.read,ite_eq_left rfl,e]⟩
  rintro ⟨z,e⟩
  by_cases a : i = F.point
  · exact a.symm
  rw [Frame.read,ite_eq_right a] at e
  exact (h e.symm).elim

theorem Frame.label (F : Frame d a) (T : FinGroup m)
    (dist : ∀ i j, Y i = Y j → i = j) (x y) :
    F.turn x = y ↔ ∃ i, F.point = i ∧ F.read T Y i x = Y y := by
  constructor
  · rintro rfl
    exact ⟨_,rfl,ite_eq_left rfl⟩
  rintro ⟨_,rfl,e⟩
  rw [Frame.read,ite_eq_left rfl] at e
  exact dist _ _ e

def see (h k : Nat) := h+k+1+k

theorem Read.visible (v : Read I h T Y F) (live : Y y ≠ T.one)
    (dist : ∀ i j, Y i = Y j → i = j) (few : a ≤ 2^k) (size : d ≤ 2^k) :
    Visible I (see h k) F := by
  have point (i) : Wire I (h+k) (fun ω => (F ω).point = i) := by
    have p := CosetReader.any (F:=fun z ω => (F ω).read T Y i z = Y y)
      few (fun z => v i z y)
    exact p.congr (fun ω => ((F ω).detect T live _).symm)
  refine ⟨fun i => (point i).mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),?_⟩
  intro x z
  have p := CosetReader.any
    (F:=fun i ω => (F ω).point = i ∧ (F ω).read T Y i x = Y z)
    size (fun i => (point i).both ((v i x z).mono (Nat.le_add_right _ _)))
  exact p.congr (fun ω => ((F ω).label T dist _ _).symm)

/-! ## Recover inverse tables and compose two known permutations in logarithmic depth -/

structure Known (I : Ω → ι → Bool) (h : Nat) (D : Ω → Table d a) : Prop where
  point : ∀ i j, Wire I h (fun ω => (D ω).toPoint i = j)
  turn : ∀ i x y, Wire I h (fun ω => (D ω).turn i x = y)

theorem Known.mono (p : Known I h D) (le : h ≤ k) : Known I k D :=
  ⟨fun i j => (p.point i j).mono le,fun i x y => (p.turn i x y).mono le⟩

theorem Known.same (p : Known I h D)
    (dest : ∀ ω i, (D ω).toPoint i = (E ω).toPoint i)
    (map : ∀ ω i x, (D ω).turn i x = (E ω).turn i x) : Known I h E := by
  constructor
  · intro i j
    exact (p.point i j).congr (fun ω => by rw [dest])
  intro i x y
  exact (p.turn i x y).congr (fun ω => by rw [map])

theorem Known.inverse (p : Known I h D) (e : ∀ ω, Inverse (D ω) (E ω)) (size : d ≤ 2^k) :
    Known I (h+1+k) E := by
  constructor
  · intro j i
    exact ((p.point i j).congr (fun ω => (e ω).point.symm)).mono
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  intro j x y
  have q := CosetReader.any
    (F:=fun i ω => (D ω).toPoint i = j ∧ (D ω).turn i y = x)
    size (fun i => (p.point i j).both (p.turn i y x))
  exact q.congr (fun ω => (e ω).probe.symm)

theorem Known.compose (p : Known I h D) (v : Known I h E)
    (size : d ≤ 2^k) (few : a ≤ 2^k) :
    Known I (h+1+k+1+k) (fun ω => Boundary.compose (D ω) (E ω)) := by
  constructor
  · intro i j
    have u := CosetReader.any (F:=fun z ω =>
      (D ω).toPoint i = z ∧ (E ω).toPoint z = j)
      size (fun z => (p.point i z).both (v.point z j))
    apply (u.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))).congr
    intro ω
    constructor
    · rintro ⟨_,rfl,t⟩; exact t
    exact fun t => ⟨_,rfl,t⟩
  intro i x y
  have t (j) := CosetReader.any
    (F:=fun z ω => (E ω).turn j x = z ∧ (D ω).turn i z = y)
    few (fun z => (v.turn j x z).both (p.turn i z y))
  have u := CosetReader.any (F:=fun j ω => (D ω).toPoint i = j ∧
      ∃ z, (E ω).turn j x = z ∧ (D ω).turn i z = y) size
    (fun j => ((p.point _ j).mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))).both (t j))
  apply u.congr
  intro ω
  constructor
  · rintro ⟨_,rfl,_,rfl,e⟩; exact e
  exact fun e => ⟨_,rfl,_,rfl,e⟩

end

section
variable {F F₀ F₁ : Ω → Frame d a} {D E : Ω → Table d a}
variable {label : Fin l → Fin b} {before after : Fin l → Ω → Frame d a}
  {table back : Fin b → Ω → Table d a}

/-! ## Decode each labelled edge from a covering tour without a tie convention -/

structure Tour (label : Fin l → Fin b) (before after : Fin l → Ω → Frame d a)
    (table : Fin b → Ω → Table d a) : Prop where
  step : ∀ t ω, Follow (table (label t) ω) (before t ω) (after t ω)
  cover : ∀ ω i s, ∃ t, label t = s ∧ (before t ω).point = i

theorem Tour.dest (p : Tour label before after table) (ω i j s) :
    (table s ω).toPoint i = j ↔ ∃ t, label t = s ∧
      (before t ω).point = i ∧ (after t ω).point = j := by
  constructor
  · obtain ⟨t,rfl,rfl⟩ := p.cover ω i s
    intro e
    exact ⟨_,rfl,rfl,(p.step _ _).1.trans e⟩
  rintro ⟨_,rfl,rfl,rfl⟩
  exact (p.step _ _).1.symm

theorem Tour.probe (p : Tour label before after table) (ω i s x y) :
    (table s ω).turn i x = y ↔ ∃ t, label t = s ∧
      (before t ω).point = i ∧ ∃ z, (before t ω).turn y = z ∧ (after t ω).turn x = z := by
  constructor
  · obtain ⟨t,rfl,rfl⟩ := p.cover ω i s
    exact fun h => ⟨_,rfl,rfl,((p.step _ _).turn _ _).mp h⟩
  rintro ⟨_,rfl,rfl,e⟩
  exact ((p.step _ _).turn _ _).mpr e

def forward (h k : Nat) := h+1+k+1+1+k

theorem Tour.decode (p : Tour label before after table)
    (left : ∀ t, Visible I h (before t)) (right : ∀ t, Visible I h (after t))
    (few : a ≤ 2^k) (short : l ≤ 2^k) (s) : Known I (forward h k) (table s) := by
  have up : h ≤ h+1+k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  have start (t i) := ((left t).point i).mono up
  constructor
  · intro i j
    have bit := CosetReader.any (F:=fun t ω => label t = s ∧
        (before t ω).point = i ∧ (after t ω).point = j) short
      (fun t => (Wire.constant I _ (label t = s)).both
        ((start t i).both (((right t).point j).mono up)))
    exact bit.congr (fun ω => (p.dest ω i j s).symm)
  intro i x y
  have same (t) := CosetReader.any (F:=fun z ω =>
      (before t ω).turn y = z ∧ (after t ω).turn x = z)
    few (fun z => ((left t).turn y z).both ((right t).turn x z))
  have bit := CosetReader.any (F:=fun t ω => label t = s ∧
      (before t ω).point = i ∧ ∃ z, (before t ω).turn y = z ∧ (after t ω).turn x = z)
    short (fun t => (Wire.constant I _ (label t = s)).both ((start t i).both (same t)))
  exact bit.congr (fun ω => (p.probe ω i s x y).symm)

end

section
open Coord (extend extend_last extend_old split)

/-! ## All actual boundaries of a single universal traversal word -/

set_option genInjectivity false in
structure Stops (w : PositiveWord b) where
  label : Fin w.length → Fin b
  left : Fin w.length → PositiveWord b
  actual : ∀ i, ∃ z, w = left i ++ (label i :: z)
  covers : ∀ p j z, w = p ++ (j::z) → ∃ i, left i = p ∧ label i = j

theorem stops (w : PositiveWord b) : Nonempty (Stops w) := by
  induction w with
  | nil =>
    refine ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩⟩
    intro p j z h
    cases p <;> exact (nomatch h)
  | cons i w ih =>
    obtain ⟨s⟩ := ih
    refine ⟨⟨extend s.label i,extend (fun j => i::s.left j) [],?_,?_⟩⟩
    · intro j
      rcases Coord.split j with e | ⟨t,e⟩
      · rw [e,extend_last,extend_last]
        exact ⟨w,rfl⟩
      rw [e,extend_old,extend_old]
      obtain ⟨z,h⟩ := s.actual t
      exact ⟨z,congrArg (List.cons i) h⟩
    intro p j z e
    cases p with
    | nil =>
      have h := (List.cons.inj e).1
      exact ⟨Fin.last _,extend_last _ _,(extend_last _ _).trans h⟩
    | cons x p =>
      obtain ⟨f,h⟩ := List.cons.inj e
      obtain ⟨t,m,n⟩ := s.covers p j z h
      refine ⟨t.castSucc,?_,(extend_old _ _ _).trans n⟩
      rw [extend_old,m,f]

variable {w : PositiveWord b}

theorem run (A : Action G d) (S : Fin b → Fin n) (p : PositiveWord b) (i) :
    target A (evalPositive G S p) i = Transport.run (EdgeRead.arrows A S) i p := by
  induction p generalizing i with
  | nil => exact target_one A i
  | cons x p ih =>
    change target A (G.mul (S x) (evalPositive G S p)) i = _
    rw [target_mul,ih]
    rfl

theorem Stops.cover (s : Stops w) (p : Transport.Universal K w) (le : d ≤ K)
    (path : Transport.Reach (EdgeRead.arrows A S) i j) (t) :
    ∃ u, s.label u = t ∧ target A (evalPositive G S (s.left u)) i = j := by
  obtain ⟨v,z,e,h⟩ := p d _ le (fun x => EdgeRead.target_perm A (S x)) i j path t
  obtain ⟨u,a,b⟩ := s.covers v t z e
  exact ⟨u,b,by rw [a,run]; exact h⟩

end

section

/-! ## Before and after readings at the actual positions of a fixed tour -/

set_option genInjectivity false in
structure Network (b d : Nat) (T : FinGroup m) (Y : Fin a → Fin m) where
  n : Nat
  G : FinGroup n
  act : Action G d
  σ : Fin n → Fin d → Fin m → Fin m
  book : Book act σ T Y
  S : Fin b → Fin n
  origin : Fin d
  reaches : ∀ j, Transport.Reach (EdgeRead.arrows act S) origin j

variable {w : PositiveWord b}

namespace Network
variable (X : Network b d T Y)

def table (u) := X.book.table (X.S u)

def back (u) := X.book.table (X.G.inv (X.S u))

def view (w) := X.book.view (evalPositive X.G X.S w) X.origin

def start (s : Stops w) (i) := X.view (s.left i)

def finish (s : Stops w) (i) := X.view (s.left i ++ [s.label i])

theorem step (s : Stops w) (i) :
    Follow (X.table (s.label i)) (X.start s i) (X.finish s i) := by
  unfold table start finish view
  rw [word_eval_append,show evalPositive X.G X.S [s.label i] = X.S (s.label i)
    from X.G.mul_one _]
  exact X.book.follow _ _ _

theorem actual (data : Ω → Network b d T Y) (s : Stops w)
    (p : Transport.Universal K w) (le : d ≤ K) :
    Tour s.label (fun t ω => (data ω).start s t) (fun t ω => (data ω).finish s t)
      (fun i ω => (data ω).table i) := by
  refine ⟨fun t ω => (data ω).step s t,?_⟩
  intro ω i x
  exact s.cover p le ((data ω).reaches i) x

theorem inverse (i) : Inverse (X.table i) (X.back i) := X.book.inverse _

end Network

end

end SWP.Boundary
