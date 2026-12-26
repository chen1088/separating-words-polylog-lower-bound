import SWP.S07OrbitRouting.Relations.RootPositionPieces

/-! # Substituting a level generator and its model constants into a position test -/

namespace SWP.RootRelations.Context
open SWP.PositiveWalk

section
open SWP.Alt (Plain value assign)
open SWP.LevelNames (Short Inside reading)
open SWP.Coord (extend extend_old extend_last)
open SWP.Readout (letter letter_eval)
variable {X : Context} {a r l v U L M t u : Nat} {j : Fin X.s} {Y : SignedWord X.b}

def Named (X : Context) (t : Nat) :=
  LevelNames.Named X.G X.S X.H (fun j => (X.D j).group) X.valid t

theorem Named.substitute (p : X.Named t) (short : Short X.G X.S X.H t Y)
    {w : Plain (X.D j).size} (length : w.length ≤ u) :
    ∃ W, Short X.G X.S X.H (u*t) W ∧
      ∀ π, X.valid j π → π (evalWord X.G X.S W) =
        value (X.D j).group (π (evalWord X.G X.S Y)) w := by
  obtain ⟨C,ok⟩ := Classical.axiomOfChoice (p.get j)
  let Z := extend C Y
  have cost (i) : Short X.G X.S X.H t (Z i) := by
    rcases Coord.split i with rfl | ⟨k,rfl⟩
    · rw [show Z (Fin.last _) = Y from extend_last C Y]; exact short
    rw [show Z k.castSucc = C k from extend_old C Y k]
    exact (ok k).1
  refine ⟨CosetWords.lift Z w,⟨?_,Nat.le_trans (CosetWords.lift_length Z (fun i => (cost i).2) w)
    (Nat.mul_le_mul_right _ length)⟩,?_⟩
  · unfold Inside
    rw [CosetWords.lift_eval]
    exact Powers.word_in X.sub (fun i => (cost i).1) w
  intro π h
  have vals : reading X.G X.S π Z = assign (π (evalWord X.G X.S Y)) := by
    funext i
    rcases Coord.split i with rfl | ⟨k,rfl⟩
    · simp only [reading,Z,extend_last,assign,Interval.last]
    simp only [reading,Z,extend_old,assign,Interval.earlier]
    exact (ok k).2.1 _ h
  have e := (LevelNames.project X.sub (p.hom j π h) (fun i => (cost i).1) w).2
  rw [vals] at e
  exact e

theorem Named.test (p : X.Named t) (short : Short X.G X.S X.H t Y)
    {P : Fin (X.D j).size → Prop} (eq : EqualityTest (X.D j).group u P) :
    ∃ w z, Short X.G X.S X.H (u*t) w ∧ Short X.G X.S X.H (u*t) z ∧
      ∀ π, X.valid j π → (π (evalWord X.G X.S w) = π (evalWord X.G X.S z) ↔
        P (π (evalWord X.G X.S Y))) := by
  obtain ⟨v,w,b,c,e⟩ := eq
  obtain ⟨V,sv,ev⟩ := p.substitute short b
  obtain ⟨W,sw,ew⟩ := p.substitute short c
  refine ⟨V,W,sv,sw,?_⟩
  intro π h
  rw [ev _ h,ew _ h]
  exact e _

namespace Data
variable (D : Data X a r v U L)

theorem reads_of_pairs (words : ∀ j k u, ∃ w z, Short X.G X.S X.H t w ∧
    Short X.G X.S X.H t z ∧ ∀ π, X.valid j π →
      (π (evalWord X.G X.S w) = π (evalWord X.G X.S z) ↔ D.pos j π k = u)) :
    D.Reads t := by
  intro j
  let I := (Fin r × Fin v) × Bool
  let e := Fintype.equivFin I
  let A := fun k u => Classical.choose (words j k u)
  let B := fun k u => Classical.choose (Classical.choose_spec (words j k u))
  let pick (z : I) := if z.2 then A z.1.1 z.1.2 else B z.1.1 z.1.2
  let W := fun i => pick (e.symm i)
  have ok (k u) := Classical.choose_spec (Classical.choose_spec (words j k u))
  refine ⟨_,W,?_,?_⟩
  · intro i
    unfold W pick
    split
    · exact (ok _ _).1
    exact (ok _ _).2.1
  intro k u
  let left := e ((k,u),true)
  let right := e ((k,u),false)
  refine ⟨.eq (letter left) (letter right),.eq (Nat.le_refl _) (Nat.le_refl _),?_⟩
  intro π
  change evalWord (X.D j).group (reading X.G X.S π.val W) (letter left) =
    evalWord (X.D j).group (reading X.G X.S π.val W) (letter right) ↔ _
  rw [letter_eval,letter_eval]
  have vals (b) : W (e ((k,u),b)) = pick ((k,u),b) := congrArg pick (e.symm_apply_apply _)
  change π.val (evalWord X.G X.S (W (e ((k,u),true)))) =
    π.val (evalWord X.G X.S (W (e ((k,u),false)))) ↔ _
  rw [vals,vals]
  exact (ok k u).2.2 π.val π.property

end Data

set_option genInjectivity false in
structure Positions (X : Context) (Y : Fin a → SignedWord X.b) (l v u U : Nat) where
  pieces : ∀ j, Pieces (X.D j).group l v u
  pres : ∀ j, RootSchreier.Presentation (X.D j).group (pieces j).S U
  e : (Fin a × Fin l) ≃ Fin (a*l)

namespace Positions
variable {Z : Fin a → SignedWord X.b} (p : X.Positions Z l v u U)

def build (ys : ∀ i, Short X.G X.S X.H L (Z i)) : X.Data a (a*l) v U L where
  Y := Z
  small := ys
  letters j := (p.pieces j).S
  pres := p.pres
  pos j π k := (p.pieces j).part (p.e.symm k).2 (π (evalWord X.G X.S (Z (p.e.symm k).1)))
  len := l
  slot i s := p.e (i,s)
  spells j π _ w := by
    simp only [p.e.symm_apply_apply]
    exact (p.pieces j).spells _

theorem reads (ys : ∀ i, Short X.G X.S X.H L (Z i)) (given : X.Named t)
    (cost : ∀ i, Short X.G X.S X.H t (Z i)) :
    (p.build ys).Reads (u*t) := by
  apply Data.reads_of_pairs
  intro j k z
  exact given.test (j:=j) (cost (p.e.symm k).1) ((p.pieces j).reads (p.e.symm k).2 z)

end Positions

end

section
open SWP.LevelNames (Short)
open SWP.RootSchreier (Presentation)
open SWP.Gate (Bound)
open SWP.DyadicCalendar (ceilLog)
variable {X : Context} {K Q a h L u t e c : Nat}

/-! ## Simple-step relations from normalized level names

The coordinate system and bounds precede all joint images. Both a list
of small-order models and a list of natural alternating actions use the
same proof, including the empty model list.
-/

structure Names (X : Context) (Q L e : Nat) : Prop where
  fixed : X.Named (Q^e*L)
  tests : ∀ t, Q^e*L ≤ t → ∀ h, X.Source t h (Q^e*4^h*t)

theorem source_raise {M : Nat} (p : X.Source t h L) (le : L ≤ M) :
    X.Source t h M := by
  intro gate depth valid k z
  obtain ⟨w,short,ok⟩ := p gate depth valid k z
  exact ⟨w,⟨short.1,Nat.le_trans short.2 le⟩,ok⟩

theorem fixed_raise {M : Nat} (p : X.Named L) (le : L ≤ M) : X.Named M := by
  refine ⟨p.hom,?_⟩
  intro i z
  obtain ⟨w,short,ok⟩ := p.get i z
  exact ⟨w,⟨short.1,Nat.le_trans short.2 le⟩,ok⟩

def budget (e : Nat) := e+(Hashes.depth 7*4+2*1)+(Alt.readerCost+e)
def exponent (e : Nat) := 17*135+budget e

theorem Names.gates (p : X.Names Q L e) (big : 2 ≤ Q) :
    X.Source (Q^Alt.readerCost*(Q^e*L)) (Hashes.depth 7 * ceilLog Q+1) (Q^budget e*L) := by
  have pos : 0 < Q := by omega
  obtain ⟨k,le,d⟩ := Naming.ceiling big
  have depth : Naming.Depth Q 4 (ceilLog Q) := ⟨⟨Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 4) (DyadicCalendar.ceilLog_le.mpr le)) d.bound.le⟩⟩
  have extra := (depth.scale (Hashes.depth 7)).add (Naming.Depth.const big 1)
  apply source_raise (p.tests _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)) _)
  rw [← Nat.mul_assoc (Q^Alt.readerCost),← Nat.pow_add,
    ← Nat.mul_assoc (_*_),budget,Nat.pow_add Q (e+_),Nat.pow_add Q e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ extra.bound.le))

def Models (X : Context) (Q : Nat) :=
  X.s ≤ Q ∧ ∀ i, (∃ d, Section.Degree (X.D i).group d ∧ d ≤ Q) ∧
    ((X.D i).size ≤ Q ∨ ∃ d, 10 ≤ d ∧ d ≤ Q ∧ ModelList.Alt (X.D i) d)

theorem Models.positions (p : X.Models Q) (big : 2 ≤ Q)
    (Y : Fin a → SignedWord X.b) :
    Nonempty (X.Positions Y (Q^2) (Q^4) (Q^Alt.readerCost) (Q^17)) := by
  have each (i) : Nonempty (Pieces (X.D i).group (Q^2) (Q^4) (Q^Alt.readerCost)) := by
    rcases (p.2 i).2 with ord | ⟨d,lo,le,A,alt⟩
    · exact Pieces.order (X.D i).simple big ord
    exact Pieces.natural (X.D i).simple lo le alt
  let z i := Classical.choice (each i)
  let table i := Classical.choice (RootSchreier.model big (X.D i).simple
    (p.2 i).1 (Nat.le_refl _) (z i).S)
  exact ⟨⟨z,table,Fintype.equivFinOfCardEq (by simp)⟩⟩

theorem data_size (p : X.Models Q) (big : 2 ≤ Q) (count : a ≤ Q)
    {Y : Fin a → SignedWord X.b}
    (z : X.Positions Y (Q^2) (Q^4) (Q^Alt.readerCost) (Q^17))
    (words : ∀ i, Short X.G X.S X.H L (Y i)) :
    (z.build words).Small (Q^17) := by
  have pos : 0 < Q := by omega
  have le := Nat.le_self_pow (by decide : 17 ≠ 0) Q
  have width : Bound Q 1 a := ⟨by simpa using count⟩
  have sq : Bound Q 2 (Q^2) := ⟨Nat.le_refl _⟩
  exact ⟨Nat.le_trans big le,Nat.le_trans p.1 le,Nat.le_trans count le,
    Nat.le_trans (width.prod sq).le (Nat.pow_le_pow_right pos (by decide)),
    Nat.pow_le_pow_right pos (by decide),Nat.le_refl _,
    Nat.pow_le_pow_right pos (by decide)⟩

/-- Lemma 7.11 in the original signed alphabet. The whole-model,
position and hash partitions have simultaneous generator names, including
all one-position refinements. Their common length bound is Q^budget times
the old letter length. -/
theorem Names.cells (names : X.Names Q L e)
    (big : 2 ≤ Q) (ge : K ≤ Q) (p : X.Models Q)
    {Y : Fin a → SignedWord X.b} (count : a ≤ Q)
    (words : ∀ i, Short X.G X.S X.H L (Y i)) :
    ∃ D : X.Data a (a*Q^2) (Q^4) (Q^17) (Q^budget e*L),
      D.Y = Y ∧ D.Small (Q^17) ∧
      ∃ f ≤ Q^11, ∃ d ≤ Q^11, ∃ B : Hashes (a*Q^2) (Q^4) K f d, Nonempty (D.Family B) := by
  obtain ⟨z⟩ := p.positions big Y
  have pos : 0 < Q := by omega
  have small (i) (m) : Short X.G X.S X.H (Q^m*L) (Y i) :=
    ⟨(words i).1,Nat.le_trans (words i).2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))⟩
  have read := z.reads (fun i => small i (budget e)) names.fixed (fun i => small i e)
  have letters : Bound Q 1 a := ⟨by simpa using count⟩
  have sq : Bound Q 2 (Q^2) := ⟨Nat.le_refl _⟩
  have four : Bound Q 4 (Q^4) := ⟨Nat.le_refl _⟩
  obtain ⟨f,few,d,width,B,hash⟩ := Hashes.readable (b:=7) big ge ((letters.prod sq).prod four).le
  have depth : 1 ≤ Hashes.depth 7 * ceilLog Q :=
    Nat.mul_pos (by decide) (DyadicCalendar.ceilLog_positive big)
  let cells := read.partitions (names.gates big) depth hash
  have data := data_size p big count z (fun i => small i (budget e))
  exact ⟨_,rfl,data,_,few,_,width,B,⟨cells⟩⟩

theorem relations [DecidablePred X.H] {A : RootPairs.Family X.G K}
    (big : 2 ≤ Q) (ge : K ≤ Q) (p : X.Models Q)
    (y : RootPairs.ListAt A X.S X.H h L) (count : y.a ≤ Q)
    (names : X.Names Q L e) :
    RootPairs.Relations y X.sub X.mods (Q^exponent e) := by
  obtain ⟨D,h,data,f,few,d,width,B,⟨cells⟩⟩ := names.cells big ge p count y.words
  have pos : 0 < Q := by omega
  apply cells.relations data
    (Nat.le_trans few (Nat.pow_le_pow_right pos (by decide)))
    (Nat.le_trans width (Nat.pow_le_pow_right pos (by decide))) y rfl (fun i => congrFun h.symm i)
  rw [exponent,Nat.pow_add Q (17*135),Nat.pow_mul Q 17 135,Nat.mul_assoc ((Q^17)^135)]

end

end SWP.RootRelations.Context
