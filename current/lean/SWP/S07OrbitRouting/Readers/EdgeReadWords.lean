import SWP.S07OrbitRouting.Readers.EdgeReadLex

/-! # A common list of transported operands, including every extra letter -/

namespace SWP.EdgeRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Wires (Wire Env)
open SWP.Signature (Vec)
open SWP.OrbitCodes (EqBits)
open SWP.Support (Action)
open SWP.Gate (Test Bounded)
open SWP.CosetWords (Whole)
variable {a b c d e f h i j k l m n q r s t u v w C L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {H : Fin n → Prop} {Ω : Type} {E : Ω → Env l}

section

def Listed {α : Type} (R : α → Prop) := ∃ xs : List α, ∀ z, z ∈ xs ↔ R z

theorem listed_eq {α : Type} (x : α) : Listed (fun z => z = x) := by
  refine ⟨[x],fun z => ⟨?_,?_⟩⟩
  · intro m
    cases m with
    | head => rfl
    | tail _ h => nomatch h
  rintro rfl
  exact .head _

theorem Listed.union {α : Type} {R S : α → Prop} (p : Listed R) (q : Listed S) :
    Listed (fun z => R z ∨ S z) := by
  obtain ⟨xs,h⟩ := p
  obtain ⟨ys,g⟩ := q
  refine ⟨xs ++ ys,fun z => ⟨fun m => ?_,fun m => ?_⟩⟩
  · exact (List.mem_append.mp m).elim (fun p => .inl ((h z).mp p))
      (fun p => .inr ((g z).mp p))
  exact m.elim (fun p => Sampling.mem_append_left ((h z).mpr p) _)
    (fun p => Sampling.mem_append_right _ ((g z).mpr p))

theorem listed_any {α : Type} {R : Fin q → α → Prop} (p : ∀ i, Listed (R i)) :
    Listed (fun z => ∃ i, R i z) := by
  induction q with
  | zero =>
    exact ⟨[],fun _ => ⟨(fun m => nomatch m),fun ⟨i,_⟩ => Fin.elim0 i⟩⟩
  | succ q ih =>
    obtain ⟨xs,h⟩ := (ih (R:=fun i => R i.castSucc) (fun _ => p _)).union (p (Fin.last q))
    refine ⟨xs,fun z => (h z).trans ⟨?_,?_⟩⟩
    · exact fun t => t.elim (fun ⟨i,r⟩ => ⟨i.castSucc,r⟩) (fun r => ⟨_,r⟩)
    rintro ⟨i,r⟩
    rcases Coord.split i with e | ⟨j,e⟩
    · subst i
      exact .inr r
    subst i
    exact .inl ⟨j,r⟩

open LevelNames (conjugator reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}

def Need (W : Fin q → SignedWord b) (V : SignedWord b) (Z : Fin r → SignedWord b)
    (Y : Fin c → SignedWord b) (D : Fin a → SignedWord b) (z : SignedWord b) :=
  ∃ i, (∃ j, z = conjugator (W i) (Z j)) ∨ (∃ j, z = conjugator (W i ++ V) (Z j)) ∨
    (∃ j, z = conjugator (W i) (Y j)) ∨ (∃ j, z = conjugator (W i ++ V) (Y j)) ∨
    (∃ j, z = conjugator (W i ++ V) (D j))

def Supply (W : Fin q → SignedWord b) (V : SignedWord b) (Z : Fin r → SignedWord b)
    (Y : Fin c → SignedWord b) (D : Fin a → SignedWord b) (U : Fin l → SignedWord b) :=
  ∀ z, Need W V Z Y D z ↔ ∃ j, U j = z

theorem supply (W : Fin q → SignedWord b) (V : SignedWord b) (Z : Fin r → SignedWord b)
    (Y : Fin c → SignedWord b) (D : Fin a → SignedWord b) :
    ∃ l, ∃ U : Fin l → SignedWord b, Supply W V Z Y D U := by
  have ls : Listed (Need W V Z Y D) := by
    unfold Need
    apply listed_any
    intro i
    repeat' first | apply Listed.union | apply listed_any | intro j | exact listed_eq _
  obtain ⟨xs,e⟩ := ls
  obtain ⟨U,h,p⟩ := AltInvert.index xs rfl
  refine ⟨_,U,fun z => ⟨fun m => p _ ((e z).mpr m),?_⟩⟩
  rintro ⟨j,rfl⟩
  exact (e _).mp (h j)

def price (u v t : Nat) := u+v+t+(u+v)

theorem Supply.short (s : Supply W V Z Y D U) (norm : NormalIn G Whole H)
    (walk : ∀ i, (W i).length ≤ u) (step : V.length ≤ v)
    (list : ∀ i, Short G S H t (Z i)) (sig : ∀ i, Short G S H t (Y i))
    (constants : ∀ i, Short G S H t (D i)) (j) : Short G S H (price u v t) (U j) := by
  obtain ⟨i,h⟩ := (s _).mpr ⟨j,rfl⟩
  have orig := Nat.le_trans (walk i) (Nat.le_add_right u v)
  have dest : (W i ++ V).length ≤ u+v := by
    rw [List.length_append]
    exact Nat.add_le_add (walk i) step
  rcases h with ⟨r,e⟩ | ⟨r,e⟩ | ⟨r,e⟩ | ⟨r,e⟩ | ⟨r,e⟩ <;> rw [e]
  · exact carry_short norm (list r) orig
  · exact carry_short norm (list r) dest
  · exact carry_short norm (sig r) orig
  · exact carry_short norm (sig r) dest
  exact carry_short norm (constants r) dest

end

section
open LevelNames (conjugator reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}

/-! ## Applying signed tests to an entire transported list in one frame -/

def Query (E : Ω → Env l) (T : FinGroup m) (F : Ω → Fin r → Fin m) (y : Ω → Fin m) :=
  ∀ {t h} (B : Test (r+1)), Bounded t h B →
    Wire E t h (fun x => B.Holds T (Coord.extend (F x) (y x)))

def bank (X : Ω → View G S H T W V D P) (U : Fin l → SignedWord b) (x : Ω) :=
  (X x).env U

theorem query (X : Ω → View G S H T W V D P) (y : Ω → Fin m)
    (list : ∀ j, Inside G S H (Z j))
    (refs : ∀ j, ∃ i, U i = conjugator v (Z j)) (extra : ∃ i, U i = z)
    (eq : ∀ x, (X x).label (X x).origin (evalWord G S z) = (X x).twist v (y x)) :
    Query (bank X U) T (fun x => (X x).list Z v) y := by
  obtain ⟨I,e⟩ := CosetWords.finite_selection (fun j i => U i = conjugator v (Z j)) refs
  obtain ⟨p,f⟩ := extra
  let D := fun i => Readout.letter (Coord.extend I p i)
  intro t h B b
  refine ⟨Readout.pull D B,Readout.pull_one b (fun _ => Nat.le_refl _),?_⟩
  intro x
  let L := fun j => (X x).read v (Z j)
  have matchY (i) : (X x).twist v ((X x).list Z v i) = L i :=
    ((X x).at_source v (list i)).symm
  have ev (i) : evalWord T (reading G S ((X x).label (X x).origin) U) (D i) =
      Coord.extend L ((X x).twist v (y x)) i := by
    unfold D
    rw [Readout.letter_eval]
    unfold reading
    rcases Coord.split i with h | ⟨j,h⟩
    · rw [h,Coord.extend_last,Coord.extend_last,f,eq]
    rw [h,Coord.extend_old,Coord.extend_old,e]
    rfl
  exact (Readout.pull_eval ev B).trans
    (Points.holds ((X x).auto v).mul ((X x).auto v).inj matchY (y x) B).symm

variable (X)

theorem Supply.source (s : Supply W V Z Y D U)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j)) (i j) :
    Query (bank X U) T (fun x => (X x).list Z (W i)) (fun x => (X x).list Y (W i) j) :=
  query X _ list (fun r => (s _).mp ⟨i,.inl ⟨r,rfl⟩⟩)
    ((s _).mp ⟨i,.inr (.inr (.inl ⟨j,rfl⟩))⟩) (fun x => (X x).at_source _ (sig j))

theorem Supply.destination (s : Supply W V Z Y D U)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j)) (i j) :
    Query (bank X U) T (fun x => (X x).list Z (W i ++ V))
      (fun x => (X x).list Y (W i ++ V) j) :=
  query X _ list (fun r => (s _).mp ⟨i,.inr (.inl ⟨r,rfl⟩)⟩)
    ((s _).mp ⟨i,.inr (.inr (.inr (.inl ⟨j,rfl⟩)))⟩)
    (fun x => (X x).at_source _ (sig j))

theorem Supply.probe (s : Supply W V Z Y D U)
    (list : ∀ j, Inside G S H (Z j)) (names : ∀ j, Inside G S H (D j)) (i j) :
    Query (bank X U) T (fun x => (X x).list Z (W i))
      (fun x => P ((X x).probe ((X x).src (W i)) j)) :=
  query X _ list (fun r => (s _).mp ⟨i,.inl ⟨r,rfl⟩⟩)
    ((s _).mp ⟨i,.inr (.inr (.inr (.inr ⟨j,rfl⟩)))⟩)
    (fun x => (X x).probe_read _ _ (names j))

end

section
open OrbitCodes (stack stack_iff pad pad_iff cat lift)
open CosetReader (Separates)

/-! ## Binary and padded permutation encodings with faithful comparison -/

theorem Bits.cat {F : Ω → Vec w} {Y : Ω → Vec u} (p : Bits E t h F) (q : Bits E t h Y) :
    Bits E t h (fun x => cat (F x) (Y x)) := by
  intro i
  by_cases a : i.val < w
  · apply (p ⟨i.val,a⟩).congr
    intro x
    dsimp only [OrbitCodes.cat]
    rw [dite_eq_left a]
  apply (q (OrbitCodes.rest a)).congr
  intro x
  dsimp only [OrbitCodes.cat]
  rw [dite_eq_right a]

theorem Bits.pack {Y : Ω → Fin a → Vec w} (p : ∀ i, Bits E t h (fun x => Y x i)) :
    Bits E t h (fun x => stack w a (Y x)) := by
  induction a with
  | zero => exact fun i => Fin.elim0 i
  | succ a ih => exact (ih (Y:=fun x i => Y x i.castSucc) (fun i => p i.castSucc)).cat (p (Fin.last a))

theorem Bits.constant (E : Ω → Env l) (t h) (z : Vec u) :
    Bits E t (h+1) (fun _ => z) := fun i => Wires.fixed E t h (z i = true)

def Reads (E : Ω → Env l) (t h : Nat) (T : FinGroup m) (code : Fin m → Vec w)
    (F : Ω → Fin r → Fin m) :=
  ∀ y, Query E T F y → Bits E t h (fun x => code (y x))

variable {F : Ω → Fin r → Fin m} {code : Fin m → Vec w}

theorem order_reads {ord : Fin c → Nat} {M : ∀ i, FinGroup (ord i)}
    {j : Fin c} {T : FinGroup (ord j)} {F : Ω → Fin r → Fin (ord j)}
    {C : Readout.Circuit r c Q} (small : C.Small h)
    (labels : ∀ x, C.Labels M T (F x) j id) (le : ord j ≤ Q)
    (bits : Fin (ord j) → Vec w) (fit : Q ≤ 2^k) :
    Reads E (Q+Q) (h+1+1+k+2) T bits F := by
  intro y query z
  have test (i : Fin (ord j)) : Wire E (Q+Q) h (fun x => y x = i) := by
    apply (query _ (small.2 (lift le i))).congr
    intro x
    exact (((labels x).2.2 (y x)).2 _).trans ⟨Fin.ext,fun e => congrArg Fin.val e⟩
  apply (Wires.any (Nat.le_trans le fit) (fun i => ((test i).bump 1).both
    (Wires.fixed E (Q+Q) h (bits i z = true)))).congr
  intro x
  constructor
  · rintro ⟨i,e,p⟩
    change bits (y x) z = true
    rwa [e]
  exact fun e => ⟨_,rfl,e⟩

def matrix (A : Action T d) (le : d ≤ Q) (y : Fin m) : Vec (Q*Q) :=
  stack Q Q (pad le (A.act y))

theorem matrix_exact {A : Action T d} (alt : Pure.Alternating A) (le : d ≤ Q) :
    Separates (matrix A le) := fun x y p =>
  alt.faithful x y ((pad_iff le).mp (stack_iff.mp p))

theorem entry (A : Action T d) (le : d ≤ Q) (y) (i j : Fin Q) :
    Points.Entry A y i.val j.val ↔ pad le (A.act y) i j = true := by
  unfold pad
  by_cases p : i.val < d
  · rw [dite_eq_left p]
    constructor
    · rintro ⟨u,v,e,f,g⟩
      have h : (⟨i.val,p⟩ : Fin d) = u := Fin.ext e.symm
      rw [h,g]
      exact decide_eq_true f
    intro h
    exact ⟨_,_,rfl,of_decide_eq_true h,rfl⟩
  rw [dite_eq_right p]
  constructor
  · rintro ⟨u,_,e,_⟩
    exact (p (e ▸ u.isLt)).elim
  exact fun h => Bool.noConfusion h

end

section
open LevelNames (conjugator reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}
open OrbitCodes (stack stack_iff)
open CosetReader (Separates)
variable (x : View G S H T W V D P)

/-! ## Signatures of generating lists and exact canonical numbering -/

def View.key (Y : Fin c → SignedWord b) (code : Fin m → Vec w) (i : Fin x.d) :=
  stack w c (fun j => code (reading G S (x.label i) Y j))

def View.distinguishes (Y : Fin c → SignedWord b) :=
  ∀ i j, (∀ p, reading G S (x.label i) Y p = reading G S (x.label j) Y p) → i = j

theorem View.unique (sep : Separates code) (ys : x.distinguishes Y) : Exact (x.key Y code) :=
  fun i j p => ys i j (fun u => sep _ _ (stack_iff.mp p u))

def View.table (sep : Separates code) (ys : x.distinguishes Y) : Scene q (w*c) a :=
  ⟨x.d,x.key Y code,x.unique sep ys,fun i => x.src (W i),x.reach,x.dst,x.probe⟩

def tables (X : Ω → View G S H T W V D P) (sep : Separates code)
    (ys : ∀ x, (X x).distinguishes Y) (x : Ω) := (X x).table sep (ys x)

theorem View.moves_at (sep : Separates code) (ys : x.distinguishes Y) (i y z) :
    (x.table sep ys).moves (rank (x.key Y code) i) y z ↔ x.probe i y = z := by
  constructor
  · rintro ⟨j,e,p⟩
    have h := (x.unique sep ys).inj j i e
    subst j
    exact p
  exact fun e => ⟨i,rfl,e⟩

end

section
open LevelNames (conjugator reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}
open OrbitCodes (stack stack_iff)
open CosetReader (Separates)

/-! ## All table entries from a single input coordinate -/

def Decode (X : Ω → View G S H T W V D P) (U : Fin l → SignedWord b)
    (Z : Fin r → SignedWord b) (code : Fin m → Vec w) (t h : Nat) :=
  ∀ v, Reads (bank X U) t h T code (fun x => (X x).list Z v)

theorem source_key (s : Supply W V Z Y D U) (p : Decode X U Z code t h)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j)) (i) :
    Bits (bank X U) t h (fun x => (X x).key Y code ((X x).src (W i))) :=
  Bits.pack (Y:=fun x j => code ((X x).list Y (W i) j))
    (fun j => p _ _ (s.source X list sig i j))

theorem target_key (s : Supply W V Z Y D U) (p : Decode X U Z code t h)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j)) (i) :
    Bits (bank X U) t h (fun x => (X x).key Y code ((X x).dst ((X x).src (W i)))) := by
  have a := Bits.pack (Y:=fun x j => code ((X x).list Y (W i ++ V) j))
    (fun j => p _ _ (s.destination X list sig i j))
  apply a.congr
  intro x
  change EqBits ((X x).key Y code ((X x).src (W i ++ V))) _
  rw [(X x).append]
  exact fun _ => rfl

theorem probe_bit (s : Supply W V Z Y D U) (p : Decode X U Z code t h)
    (list : ∀ j, Inside G S H (Z j)) (names : ∀ j, Inside G S H (D j))
    (sep : Separates code) (hp : ∀ i j, P i = P j → i = j)
    (width : w ≤ 2^k) (i y z) :
    Wire (bank X U) t (h+1+4+k) (fun x => (X x).probe ((X x).src (W i)) y = z) := by
  have a := p _ _ (s.probe X list names i y)
  apply ((a.bump 1).same (Bits.constant _ _ _ (code (P z))) width).congr
  intro x
  constructor
  · exact fun e => hp _ _ (sep _ _ e)
  intro e j
  exact congrArg (fun i => code (P i) j) e

theorem assemble (s : Supply W V Z Y D U) (p : Decode X U Z code t h)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j))
    (names : ∀ j, Inside G S H (D j)) (sep : Separates code)
    (hp : ∀ i j, P i = P j → i = j) (width : w ≤ 2^k)
    (ys : ∀ x, (X x).distinguishes Y) :
    Input (bank X U) t (h+1+4+k) (tables X sep ys) :=
  ⟨fun i => (((source_key s p list sig i).bump 1).bump 4).bump _,
   fun i => (((target_key s p list sig i).bump 1).bump 4).bump _,
   probe_bit s p list names sep hp width⟩

def readDepth (h k : Nat) := depth (h+1+4+k) k

theorem table_read (s : Supply W V Z Y D U) (p : Decode X U Z code t h)
    (list : ∀ j, Inside G S H (Z j)) (sig : ∀ j, Inside G S H (Y j))
    (names : ∀ j, Inside G S H (D j)) (sep : Separates code)
    (hp : ∀ i j, P i = P j → i = j) (width : w ≤ 2^k) (fit : w*c ≤ 2^k)
    (few : q ≤ 2^k) (ys : ∀ x, (X x).distinguishes Y) :
    Output (bank X U) t (readDepth h k) (tables X sep ys) :=
  (assemble s p list sig names sep hp width ys).read fit few

end

section
open LevelNames (conjugator reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}
open OrbitCodes (stack stack_iff)
open CosetReader (Separates)
open LevelNames (inputs Holds)

/-! ## Signed tests with every operand in the original level -/

def FromOrigin (X : Ω → View G S H T W V D P) (t h : Nat) (R : Ω → Prop) :=
  ∃ B : Test b, Bounded t h B ∧ (∀ z ∈ inputs B, Inside G S H z) ∧
    ∀ x, Holds G S ((X x).label (X x).origin) B ↔ R x

theorem installed (group : FiniteSubgroup G H) (valid : ∀ i, Inside G S H (U i))
    (B : Test l) : ∀ z ∈ inputs (Readout.pull U B), Inside G S H z := by
  have ok (z) : Inside G S H (CosetWords.lift U z) := by
    rw [Inside,CosetWords.lift_eval]
    exact Powers.word_in group valid z
  induction B with
  | eq p q =>
    intro z m
    cases m with
    | head => exact ok p
    | tail _ t =>
      cases t with
      | head => exact ok q
      | tail _ t => nomatch t
  | neg _ ih => exact ih
  | both p q a b => exact fun z h => (List.mem_append.mp h).elim (a z) (b z)

theorem pull_back (x : View G S H T W V D P) (valid : ∀ i, Inside G S H (U i)) (B : Test l) :
    Holds G S (x.label x.origin) (Readout.pull U B) ↔ (x.env U).TrueAt B := by
  have ev (z) := (LevelNames.project x.coords.normal.group
    (x.coords.onto x.origin).mul valid z).2
  induction B with
  | eq p q =>
    rw [Readout.pull,Holds,ev,ev]
    exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | both _ _ a b => exact and_congr a b

theorem convert {R : Ω → Prop} (group : FiniteSubgroup G H)
    (short : ∀ i, Short G S H u (U i)) (p : Wire (bank X U) t h R) :
    FromOrigin X (t*u) h R := by
  obtain ⟨B,a,ok⟩ := p
  exact ⟨Readout.pull U B,Readout.pull_bound a (fun i => (short i).2),
    installed group (fun i => (short i).1) B,
    fun x => (pull_back (X x) (fun i => (short i).1) B).trans (ok x)⟩

structure Readable (X : Ω → View G S H T W V D P) (t h : Nat) (R : Ω → Scene q u a) : Prop where
  index : ∀ i j, FromOrigin X t h (fun x => rank (R x).key ((R x).point i) = j)
  edge : ∀ i j, FromOrigin X t h (fun x => (R x).edge i j)
  moves : ∀ i y z, FromOrigin X t h (fun x => (R x).moves i y z)

theorem signed {R : Ω → Scene q u a} (group : FiniteSubgroup G H)
    (short : ∀ i, Short G S H e (U i)) (p : Output (bank X U) t h R) :
    Readable X (t*e) h R :=
  ⟨fun i j => convert group short (p.index i j),
    fun i j => convert group short (p.edge i j),
    fun i y z => convert group short (p.moves i y z)⟩

end

end SWP.EdgeRead
