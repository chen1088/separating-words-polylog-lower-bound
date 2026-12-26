import SWP.S07OrbitRouting.Relations.RecordReadLift

/-! # Joining short conditional names, one for each model -/

namespace SWP.RecordRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model term term_normal)
open SWP.OrbitBudget (entry earlier)
open SWP.LevelNames (Inside Short)
open SWP.OrderAttr (Signal Observation)
variable {a b c d e f h i j k l m n q r s t u v w B L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {P : FinGroup f} {θ : Fin n → Fin f} {steps : List Step} {x y z : Fin n}
  {V W : SignedWord b}

section
variable {A : Frames G steps j} {R : A.Test}
open LevelNames (Holds inputs)
open Gate (Bounded Test)
variable {Z : Fin a → SignedWord b}

def Checks (A : Frames G steps j) (S : Fin b → Fin n) (R : A.Test) (t h : Nat) :=
  ∀ i, ∃ B : Test b, Bounded t h B ∧ (∀ z ∈ inputs B, Inside G S (term G steps j) z) ∧
    ∀ π, A.valid i π → (Holds G S π B ↔ R i π)

def Isolates (A : Frames G steps j) (S : Fin b → Fin n) (R : A.Test) (t : Nat) :=
  ∀ i (z : Fin (A.model i).size), ∃ W, Short G S (term G steps j) t W ∧
    (∀ π, A.valid i π → (R i π → π (evalWord G S W) = z) ∧
      (¬R i π → π (evalWord G S W) = (A.group i).one)) ∧
    ∀ u, u ≠ i → ∀ π, A.valid u π → π (evalWord G S W) = (A.group u).one

variable {H : Fin n → Prop} {π : Fin n → Fin m}
open CosetWords (eval_append)

theorem short_append (sub : FiniteSubgroup G H) (p : Short G S H u V) (q : Short G S H v W) :
    Short G S H (u+v) (V ++ W) := by
  refine ⟨?_,?_⟩
  · rw [Inside,eval_append]
    exact sub.2.1 _ _ p.1 q.1
  rw [List.length_append]
  exact Nat.add_le_add p.2 q.2

open SWP.Naming (join)
variable {L : Fin k → SignedWord b}

theorem short_join (sub : FiniteSubgroup G H) (h : ∀ i, Short G S H t (L i)) :
    Short G S H (k*t) (join k L) := by
  induction k with
  | zero => exact ⟨sub.1,Nat.zero_le _⟩
  | succ k ih =>
    rw [join,Nat.succ_mul]
    exact short_append sub (ih (fun i => h i.castSucc)) (h _)

theorem all_off (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Short G S H t (L i)) (e : ∀ i, π (evalWord G S (L i)) = T.one) :
    π (evalWord G S (join k L)) = T.one := by
  induction k with
  | zero => exact hom.one sub
  | succ k ih =>
    have init (i : Fin k) := ok i.castSucc
    rw [join,eval_append,hom _ _ (short_join sub init).1 (ok _).1,
      ih init (fun i => e i.castSucc),e,T.mul_one]

theorem one_active (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Short G S H t (L i)) (u : Fin k)
    (e : ∀ i, i ≠ u → π (evalWord G S (L i)) = T.one) :
    π (evalWord G S (join k L)) = π (evalWord G S (L u)) := by
  induction k with
  | zero => exact Fin.elim0 u
  | succ k ih =>
    have init (i : Fin k) := ok i.castSucc
    rw [join,eval_append,hom _ _ (short_join sub init).1 (ok _).1]
    have ne (i : Fin k) : i.castSucc ≠ Fin.last k :=
      fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
    rcases Coord.split u with rfl | ⟨u,rfl⟩
    · rw [all_off sub hom init (fun i => e _ (ne i)),T.one_mul]
    rw [e _ (Ne.symm (ne u)),T.mul_one]
    exact ih init u (fun i h => e _ (fun eq => h (Fin.ext (congrArg (@Fin.val (k+1)) eq))))

theorem Isolates.names (p : Isolates A S R t) : Prescribe A S R (A.count*t) := by
  intro a
  obtain ⟨W,h⟩ := CosetWords.finite_selection _ (fun i => p i (a i))
  have sub := (term_normal G steps j).group
  have ok (i) := (h i).1
  refine ⟨join _ W,short_join sub ok,?_⟩
  intro i π v
  rw [one_active sub (A.hom i π v) ok i (fun u ne => (h u).2.2 i (Ne.symm ne) π v)]
  exact (h i).2.1 π v

end

section
variable {A : Frames G steps j} {R : A.Test}
open Earlier (Orbit Prior)
variable {O : Fin r → Orbit G steps} {X : Fin r → Prop} {y₀ : Fin r}
open Earlier (Lcm Induced)
open OrderAttr (Model.attr observe)
variable {F D E : Fin r → Nat}
variable {price : Nat → Nat} {value : ∀ i, (Fin n → Fin (A.model i).size) → Nat}

/-! ## Converting witness words to divisibility tests at a fixed earlier level -/

def DividesAt (O : Fin r → Orbit G steps) (F : Fin r → Nat) (j u : Nat) (y : Fin r) :=
  ∀ z, (O z).level = j → Prior O z y → F z ∣ u

theorem no_bad (O : Fin r → Orbit G steps) (F : Fin r → Nat) (j u y) :
    ¬Found O y j (fun x => ¬F x ∣ u) ↔ DividesAt O F j u y := by
  constructor
  · intro p z eq pr
    exact (Decidable.em (F z ∣ u)).elim id (fun n => (p ⟨z,eq,pr,n⟩).elim)
  exact fun p ⟨z,e,pr,n⟩ => n (p z e pr)

def Witness (S : Fin b → Fin n) (O : Fin r → Orbit G steps)
    (F : Fin r → Nat) (j u t : Nat) :=
  ∃ V, Short G S (term G steps j) t V ∧ ∀ y, j < (O y).level →
    ((O y).θ (evalWord G S V) = (O y).P.one ↔ DividesAt O F j u y)

theorem no_simple (S : Fin b → Fin n) (O : Fin r → Orbit G steps)
    (F : Fin r → Nat) (j u t : Nat) (sch : Projective.Schreier)
    (no : ∀ ms, entry steps j ≠ some (.simple ms)) : Witness S O F j u t := by
  refine ⟨[],⟨(term_normal G steps j).group.1,Nat.zero_le _⟩,?_⟩
  intro y _
  refine ⟨?_,fun _ => (O y).node.point.one⟩
  rintro _ z e ⟨D,p,prior,_⟩
  obtain ⟨ms,eq,_⟩ := ((OrbitPull.strict_iff (O y).node sch).mp prior).2.1
  rw [e] at eq
  exact (no _ eq).elim

end

section
variable {A : Frames G steps j} {R : A.Test}
open Earlier (Orbit Prior)
variable {O : Fin r → Orbit G steps} {X : Fin r → Prop} {y₀ : Fin r}
open Earlier (Lcm Induced)
open OrderAttr (Model.attr observe)
variable {F D E : Fin r → Nat}
variable {Ω : Type} {env : Observation Ω b} {owner : Ω → Fin r} {tag : Fin r → Nat}

/-! ## Combining levels tests exact divisibility of the first and second tags -/

def Probes (env : Observation Ω b) (S : Fin b → Fin n) (O : Fin r → Orbit G steps)
    (owner : Ω → Fin r) (L t h : Nat) :=
  ∀ V : SignedWord b, V.length ≤ L →
    Signal env t h (fun x => (O (owner x)).θ (evalWord G S V) = (O (owner x)).P.one)

theorem probes {X : Ω → OrderAttr.Model b k} (tests : OrderAttr.Tests env t h L X)
    (same : ∀ x V, (X x).val V = (X x).G.one ↔
      (O (owner x)).θ (evalWord G S V) = (O (owner x)).P.one) : Probes env S O owner L t h :=
  fun V len => (tests V len).congr (fun x => same x V)

theorem divides (p : Lcm (Induced O F y₀) u) (level : (O y₀).level = i) (M) :
    (∀ j : Fin i, DividesAt O F j.val M y₀) ↔ u ∣ M := by
  constructor
  · intro ok
    apply p.least
    rintro _ ⟨z,pr,rfl⟩
    have earlier := pr.lt
    rw [level] at earlier
    exact ok ⟨_,earlier⟩ z rfl pr
  intro dv j z _ pr
  exact Nat.dvd_trans (p.multiple _ ⟨z,pr,rfl⟩) dv

def Detectors (S : Fin b → Fin n) (O : Fin r → Orbit G steps) (F : Fin r → Nat)
    (i M L : Nat) :=
  ∀ j : Fin i, ∀ u : Fin M, Witness S O F j.val (u.val+1) L

theorem all_steps (sch : Projective.Schreier)
    (data : ∀ j : Fin i, ∀ ms, entry steps j.val = some (.simple ms) →
      ∀ u : Fin M, Witness S O F j.val (u.val+1) L) : Detectors S O F i M L := by
  intro j u
  cases eq : entry steps j.val with
  | none => exact no_simple _ _ _ _ _ _ sch (fun _ h => by rw [eq] at h; cases h)
  | some a =>
    cases a with
    | derived => exact no_simple _ _ _ _ _ _ sch (fun _ h => by rw [eq] at h; cases h)
    | simple ms => exact data j ms eq u

theorem tags_divide (data : Detectors S O F i M L) (see : Probes env S O owner L t h)
    (level : ∀ x, (O (owner x)).level = i) (fit : i ≤ 2^l)
    (values : ∀ y, Lcm (Induced O F y) (tag y)) (u : Fin M) :
    Signal env t (h+l) (fun x => tag (owner x) ∣ u.val+1) := by
  have one (j : Fin i) : Signal env t h
      (fun x => DividesAt O F j.val (u.val+1) (owner x)) := by
    obtain ⟨V,len,p⟩ := data j u
    exact (see V len.2).congr (fun x =>
      p _ (by rw [level]; exact j.isLt))
  exact (OrderAttr.all fit one).congr (fun x => divides (values _) (level x) _)

end

section
variable {A : Frames G steps j} {R : A.Test}
open Earlier (Orbit Prior)
variable {O : Fin r → Orbit G steps} {X : Fin r → Prop} {y₀ : Fin r}
open Earlier (Lcm Induced)
open OrderAttr (Model.attr observe)
variable {F D E : Fin r → Nat}
variable {Ω : Type} {env : Observation Ω b} {owner : Ω → Fin r} {tag : Fin r → Nat}

/-! ## Recovering the least positive multiple and an overflow bit -/

def Number (env : Observation Ω b) (t h M : Nat) (z : Ω → Nat) :=
  ∀ u : Fin M, Signal env t h (fun x => z x = u.val+1)

def Multiples (env : Observation Ω b) (t h M : Nat) (z : Ω → Nat) :=
  ∀ u : Fin M, Signal env t h (fun x => z x ∣ u.val+1)

variable {value : Ω → Nat}

theorem Multiples.read (p : Multiples env t h M value) (pos : ∀ x, 0 < value x)
    (fit : M ≤ 2^v) : Number env t (h+4+v+1) M value := by
  intro u
  apply (OrderAttr.first fit p u).congr
  intro x
  constructor
  · rintro ⟨dv,no⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd (Nat.succ_pos _) dv) with e | lt
    · exact e
    obtain ⟨j,e⟩ := SWP.gap (pos x)
    rw [Nat.add_comm] at e
    rw [← e] at lt
    have l := Nat.lt_of_succ_lt_succ lt
    exact (no ⟨j,Nat.lt_trans l u.isLt⟩ l (by change value x ∣ j+1; rw [e])).elim
  intro e
  rw [e]
  exact ⟨Nat.dvd_refl _,fun i lt d => Nat.not_le_of_lt (Nat.succ_lt_succ lt)
    (Nat.le_of_dvd (Nat.succ_pos _) d)⟩

theorem Multiples.overflow (p : Multiples env t h M value) (pos : ∀ x, 0 < value x)
    (fit : M ≤ 2^v) : Signal env t (h+1+v) (fun x => M < value x) := by
  apply (OrderAttr.all fit (fun i => (p i).neg)).congr
  intro x
  constructor
  · intro none
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨i,e⟩ := SWP.gap (pos x)
    rw [Nat.add_comm] at e
    rw [← e] at le
    exact none ⟨i,le⟩ (by change value x ∣ i+1; rw [e])
  intro lt i dv
  exact Nat.not_le_of_lt lt (Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos _) dv) i.isLt)

theorem Number.raise (p : Number env t h M value) (le : h ≤ u) :
    Number env t u M value := fun i => (p i).mono le

theorem tag_number (data : Detectors S O F i M L) (see : Probes env S O owner L t h)
    (level : ∀ x, (O (owner x)).level = i) (few : i ≤ 2^l) (fit : M ≤ 2^v)
    (values : ∀ y, Lcm (Induced O F y) (tag y)) :
    Number env t (h+l+4+v+1) M (fun x => tag (owner x)) :=
  Multiples.read (tags_divide data see level few values) (fun x => (values (owner x)).pos) fit

end

section
variable {A : Frames G steps j} {R : A.Test}
open Earlier (Orbit Prior)
variable {O : Fin r → Orbit G steps} {X : Fin r → Prop} {y₀ : Fin r}
open Earlier (Lcm Induced)
open OrderAttr (Model.attr observe)
variable {F D E : Fin r → Nat}
variable {Ω : Type} {env : Observation Ω b} {owner : Ω → Fin r} {tag : Fin r → Nat}
open Earlier (Order Values)
open OrderAttr (Tests reset)
open Affine (gp)
open AltInvert (Dictionary)
variable {Y : Ω → OrderAttr.Model b k} {I : Dictionary b b} {value : Ω → Nat}

/-! ## Reading every residual tag, with a failure bit above the cutoff -/

def Third (U : OrderAttr.Model b k) (I : Dictionary b b) (u) :=
  Lcm (Values (Catalog.points b) (fun i => Order U.G (U.word (Loops.err I i)))) u

theorem third_exists (U : OrderAttr.Model b k) (I : Dictionary b b) : ∃ u, Third U I u := by
  apply Earlier.finite
  intro i
  obtain ⟨u,h⟩ := Earlier.order U.G (U.word (Loops.err I i))
  exact ⟨u,h.pos,fun v p => by rw [p.unique h],
    fun _ a => a u h⟩

theorem residual {U : OrderAttr.Model b k} (p : Third U I u) (a) :
    (∀ i, gp U.G (U.word (Loops.err I i)) (reset k a) = U.G.one) ↔ u ∣ a := by
  constructor
  · intro ok
    apply p.least
    rintro v ⟨i,_,ord⟩
    exact (OrderAttr.odd_iff U.point ord).mp (ok i)
  intro dv i
  obtain ⟨v,ord⟩ := Earlier.order U.G (U.word (Loops.err I i))
  exact (OrderAttr.odd_iff U.point ord).mpr
    (Nat.dvd_trans (p.multiple v ⟨i,Catalog.point i,ord⟩) dv)

theorem third_multiples (tests : Tests env t h L Y) (few : b ≤ 2^l)
    (len : ∀ i, reset k M*(Loops.err I i).length ≤ L) (data : ∀ x, Third (Y x) I (value x)) :
    Multiples env t (h+l) M value := by
  intro u
  have one (i : Fin b) : Signal env t h (fun x =>
      gp (Y x).G ((Y x).word (Loops.err I i)) (reset k (u.val+1)) = (Y x).G.one) := by
    let W := Gate.times (positiveToSigned (Loops.err I i)) (reset k (u.val+1))
    have cost : W.length ≤ L := by
      unfold W
      rw [Gate.times_length,positiveToSigned_length]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u.isLt)) (len i)
    apply (tests W cost).congr
    intro x
    unfold W
    rw [OrderAttr.Model.val,Gate.times_eval,evalPositive_asSigned]
    exact Iff.rfl
  exact (OrderAttr.all few one).congr (fun x => residual (data x) _)

structure Residual (env : Observation Ω b) (t h M : Nat) (value : Ω → Nat) : Prop where
  number : Number env t h M value
  failure : Signal env t h (fun x => M < value x)

theorem third (tests : Tests env t h L Y) (few : b ≤ 2^l) (fit : M ≤ 2^v)
    (len : ∀ i, reset k M*(Loops.err I i).length ≤ L) (data : ∀ x, Third (Y x) I (value x)) :
    Residual env t (h+l+4+v+1) M value := by
  have p := third_multiples tests few len data
  have pos (x) := (data x).pos
  exact ⟨p.read pos fit,((p.overflow pos fit).mono
    (Nat.add_le_add_right (Nat.add_le_add_left (by decide : 1 ≤ 4) _) _)).bump 1⟩

end

section
open Wires (Env Wire)
open EdgeRead (Scene Input rank depth countDepth below)
variable {Ω : Type} {E : Ω → Env l} {X : Ω → Scene q u a}

/-! ## Size and ordered signatures from a covering list of point names -/

def SignatureAt (R : Scene q u a) (i : Nat) (j : Fin u) :=
  ∃ z, rank R.key z = i ∧ R.key z j = true

theorem index_at (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k) (z i) :
    Wire E t (countDepth h k) (fun x => rank (X x).key ((X x).point z) = i) :=
  p.rank_at fit few (fun x => (X x).point z) (p.start z) i

theorem present (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k) (i : Nat) :
    Wire E t (countDepth h k+k+2) (fun x => i < (X x).d) := by
  apply (Wires.any few (fun z => index_at p fit few z i)).congr
  intro x
  constructor
  · rintro ⟨z,rfl⟩
    exact EdgeRead.rank_lt _ _
  intro h
  obtain ⟨z,e⟩ := (X x).exact.onto ⟨i,h⟩
  obtain ⟨y,rfl⟩ := (X x).cover z
  exact ⟨y,e⟩

theorem size (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k) (i : Nat) :
    Wire E t (depth h k+1) (fun x => (X x).d = i+1) := by
  unfold depth
  rw [Nat.add_right_comm (countDepth h k) 1 k,Nat.add_right_comm _ 1 2]
  apply (((present p fit few i).bump 1).both (present p fit few (i+1)).neg).congr
  intro x
  exact ⟨fun ⟨lt,no⟩ => Nat.le_antisymm (Nat.le_of_not_gt no) lt,fun eq => by
    rw [eq]
    exact ⟨Nat.lt_succ_self _,Nat.lt_irrefl _⟩⟩

theorem bit (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k) (i : Nat) (j : Fin u) :
    Wire E t (depth h k) (fun x => SignatureAt (X x) i j) := by
  apply (Wires.any few (fun z => (index_at p fit few z i).both
    ((p.start z j).mono (below h k)))).congr
  intro x
  constructor
  · exact fun ⟨z,h⟩ => ⟨_,h⟩
  rintro ⟨z,h⟩
  obtain ⟨y,rfl⟩ := (X x).cover z
  exact ⟨y,h⟩

end

section
open EdgeRead (Scene rank View tables Lists Fits Decode price readDepth)
open OrderAttr (observe)
variable {Ω : Type} {H : Fin n → Prop} {ρ : Ω → Fin n → Fin m} {W₀ : Fin q → SignedWord b}
  {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b} {D₀ : Fin a → SignedWord b}
  {P₀ : Fin a → Fin m} {code : Fin m → Signature.Vec w} {X : Ω → View G S H T W₀ V D₀ P₀}
  {env : Observation Ω b} {R : Ω → Scene q u a}

/-! ## Signed readings of a sorted table, its key columns and local row -/

structure Letter (env : Observation Ω b) (t h : Nat) (R : Ω → Scene q u a) : Prop where
  edge : ∀ i j, Signal env t h (fun x => (R x).edge i j)
  moves : ∀ i y z, Signal env t h (fun x => (R x).moves i y z)

structure Layout (env : Observation Ω b) (t h : Nat) (R : Ω → Scene q u a) : Prop where
  size : ∀ i, Signal env t h (fun x => (R x).d = i+1)
  bit : ∀ i j, Signal env t h (fun x => SignatureAt (R x) i j)
  index : ∀ z i, Signal env t h (fun x => rank (R x).key ((R x).point z) = i)
  table : Letter env t h R

theorem Letter.raise (p : Letter env t h R) (le : h ≤ j) : Letter env t j R :=
  ⟨fun i k => (p.edge i k).mono le,fun i y z => (p.moves i y z).mono le⟩

theorem Layout.raise (p : Layout env t h R) (le : h ≤ j) : Layout env t j R :=
  ⟨fun i => (p.size i).mono le,fun i k => (p.bit i k).mono le,
    fun z i => (p.index z i).mono le,p.table.raise le⟩

theorem signal (sub : FiniteSubgroup G H) (same : ∀ x, (X x).label (X x).origin = ρ x)
    {Q : Ω → Prop} (p : EdgeRead.FromOrigin X t h Q) :
    Signal (observe S sub ρ) t h Q := by
  obtain ⟨B,a,b,e⟩ := p
  refine ⟨B,a,b,?_⟩
  intro x
  change LevelNames.Holds G S (ρ x) B ↔ _
  rw [← same]
  exact e x

theorem letter (sub : FiniteSubgroup G H) (same : ∀ x, (X x).label (X x).origin = ρ x)
    (p : EdgeRead.Readable X t h R) : Letter (observe S sub ρ) t h R :=
  ⟨fun i j => signal sub same (p.edge i j),fun i y z => signal sub same (p.moves i y z)⟩

theorem layout (p : Lists G S H W₀ V Z Y D₀ P₀ u e t)
    (gen : ∀ x, EdgeRead.Joint (X x) Y) (sep : CosetReader.Separates code)
    (fit : Fits q w c k) (decode : ∀ {l} (U : Fin l → SignedWord b), Decode X U Z code s h)
    (same : ∀ x, (X x).label (X x).origin = ρ x) :
    Layout (observe S p.normal.group ρ) (s*price u e t) (readDepth h k+1)
      (tables X sep (p.unique X gen)) := by
  obtain ⟨l,U,all⟩ := EdgeRead.supply W₀ V Z Y D₀
  have short := all.short p.normal p.walk p.step p.list p.sig p.names
  have input := EdgeRead.assemble all (decode U) (fun i => (p.list i).1) (fun i => (p.sig i).1)
    (fun i => (p.names i).1) sep p.probes fit.2.1 (p.unique X gen)
  have read := EdgeRead.signed p.normal.group short (input.read fit.2.2 fit.1)
  exact ⟨fun i => signal p.normal.group same (EdgeRead.convert p.normal.group short
      (size input fit.2.2 fit.1 i)),
    fun i j => signal p.normal.group same (EdgeRead.convert p.normal.group short
      ((bit input fit.2.2 fit.1 i j).bump 1)),
    fun z i => (signal p.normal.group same (read.index z i)).bump 1,
    (letter p.normal.group same read).raise (Nat.le_succ _)⟩

end

end SWP.RecordRead
