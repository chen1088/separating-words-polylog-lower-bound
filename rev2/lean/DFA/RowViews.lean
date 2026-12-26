import DFA.ExternalRows
import DFA.VisibleModel
import DFA.MapRows

/-!
# Model coordinates for every normalized window

A row plan has one index for each period, exponent, model and
twist. Its target need only be specified on that small table.
Transport through the isomorphism chosen at the window produces a
request of constant complexity, independently of the splitting depth.
-/
namespace DFA.Revision
noncomputable section
open Classical Uniform Uniform.Dictionary Sampling Physical Splitting Stream Rows Control

variable {X H K : Type} [Group H] [Fintype H] [Group K] [Fintype K] {h : ℕ}

lemma map_rotate (f : H →* K) (pos : 0<h) (v : H) (q : Space H h) :
    Deep.columns h f (rotate pos v q) = rotate pos (f v) (Deep.columns h f q) := by
  funext i
  change f (MulAut.conj (v^((i.val+1)/h)) (q (advance i 1))) =
    MulAut.conj ((f v)^((i.val+1)/h)) (f (q (advance i 1)))
  rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,map_pow]

lemma map_run (f : H →* K) (pos : 0<h) (v : H) (u : X → Space H h) (w : Tape X) :
    Physical.run (rotate pos (f v)) (fun x => Deep.columns h f (u x)) w =
      Deep.columns h f (Physical.run (rotate pos v) u w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons x w ih =>
    rw [Physical.run,Physical.run,ih,map_mul,map_rotate]
    cases x with
    | none => rw [slot,slot,map_one]
    | some x => rfl

namespace Reading

variable {I : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    {a b c r R : ℕ}

abbrev Cell (G : I → Type) (R b c : ℕ) := Label R b c × (Σ i, G i)

def desk (d : ∀ i, Deep.RowData (G i) a) (s : Cell G R b c) : Grid Unit where
  G := G s.2.1
  Y := Unit
  h := s.1.1.val
  pos := (candidate.mp s.1.1.property).1
  n := (d s.2.1).n
  e := (d s.2.1).e
  d := (d s.2.1).d
  model := (d s.2.1).model
  spell z := Classical.choose (spells_of_cost ((d s.2.1).model.diam z))
  spells z := Classical.choose_spec (spells_of_cost ((d s.2.1).model.diam z))
  s _ := rotate (candidate.mp s.1.1.property).1 s.2.2
  v _ _ := s.2.2
  shift _ := rotate_shift _ _
  period _ := rotate_period _ _
  a _ _ := 1

abbrev desks (d : ∀ i, Deep.RowData (G i) a) (R b c : ℕ) : Cell G R b c → Grid Unit := desk d

variable [∀ i, IsSimpleGroup (G i)]

theorem ready (d : ∀ i, Deep.RowData (G i) a) (cap : R≤2^r) (small : r≤a) (b c : ℕ) :
    ∃ L, 0<L ∧ L≤2^rowBits a ∧ Ready (desks d R b c) r (2^gapBits a) L := by
  have size : Size (desks d R b c) r a :=
    ⟨small,fun t => (candidate.mp t.1.1.property).2.1.trans cap,
      fun t => (d t.2.1).prime,fun t => (d t.2.1).index,fun t => (d t.2.1).pieces,
      fun t => (d t.2.1).read⟩
  obtain ⟨u,l,good⟩ := choose_ready size
  cases u with
  | zero =>
    have no (t : Cell G R b c) : False := by
      have m : 1<Fintype.card (G t.2.1) := Fintype.one_lt_card
      exact (Nat.ne_of_lt m) ((Nat.coprime_zero_right _).mp (good.card t)).symm
    exact ⟨1,by decide,Nat.one_le_two_pow,good.small,fun t => (no t).elim,
      fun t => (no t).elim,good.gaps,fun t => (no t).elim⟩
  | succ u => exact ⟨_,Nat.succ_pos _,l,good⟩

variable [Fintype X] (D : Dictionary X G R b)

abbrev Key (c : ℕ) := Σ t : Label R b c, D.Normalized t.1.val t.2

abbrev Atlas (c : ℕ) :=
  ∀ t : Label R b c, Visible (D.data t.1.val t.2) G b (fun y => y.v)

theorem atlas [Fintype I] (seeds : ∀ i, Seeds (G i))
    (few : Fintype.card I≤2^b) (c : ℕ) : Nonempty (Atlas D c) := by
  refine ⟨fun t => choice ?_⟩
  exact visible _ _ seeds few D.size (D.band t).ctx (D.band t).known
    (fun y => ⟨y.i,⟨MulEquiv.refl _⟩⟩)

variable {D} (B : Atlas D c) (d : ∀ i, Deep.RowData (G i) a)

def view : View X (Key D c) (desks d R b c) where
  t z := (z.1,⟨(B z.1).i z.2,((B z.1).e z.2).symm z.2.v⟩)
  y _ := ()
  a z x := Deep.columns _ ((B z.1).e z.2).symm.toMonoidHom (start z.2.a z.1.1.val x)

def goal (V : Task (desks d R b c)) : (D.sheet c).Goal :=
  fun t y j => (B t).e y (V ((view B d).t ⟨t,y⟩) () j)

lemma known (V : Task (desks d R b c)) : (D.sheet c).Known readPrice (goal B d V) := by
  intro t j
  exact (B t).known (fun i v => V (t,⟨i,v⟩) () j)

theorem deliver {S : Finset ℕ} {V : Task (desks d R b c)} {w : Tape X}
    (h : (D.sheet c).Delivers S (goal B d V) w) : (view B d).Output S V w := by
  rintro ⟨t,y⟩ ht
  let e := (B t).e y
  refine (map_run e.symm.toMonoidHom (D.band t).pos y.v (start y.a t.1.val) w).trans ?_
  funext j
  change e.symm ((D.sheet c).output w t y j)=_
  rw [h t ht]
  exact e.symm_apply_apply _

theorem covers {w : Tape X} (h : (view B d).Output (candidates R c) 1 w) :
    Covers G R c w := by
  apply D.covers
  funext t y j
  let e := (B t).e y
  have u := h ⟨t,y⟩ t.1.property
  have e₁ := (map_run e.symm.toMonoidHom (D.band t).pos y.v (start y.a t.1.val) w).symm.trans u
  apply e.symm.injective
  rw [Pi.one_apply,Pi.one_apply,Pi.one_apply,map_one]
  exact congrFun e₁ j

end Reading
end
end DFA.Revision
