import SWP.S07OrbitRouting.Readers.RecordReadJoin

/-! # Connecting signed and positive readings to a catalogue point group -/

namespace SWP.RecordRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrderAttr (Signal Observation)
variable {a b d e f h i j k l m n q r t u v w C K L M N : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {P : FinGroup f} {θ : Fin n → Fin f} {steps : List Step} {x y z : Fin n} {V : SignedWord b}
variable {A : Frames G steps j}
open Earlier (Orbit)
variable {O : Fin r → Orbit G steps}
open Earlier (Tags)
open OrderAttr (Model.attr)
variable {F D E : Fin r → Nat} {xs : List (PositiveWord b)}
variable {Ω : Type} {env : Observation Ω b} {owner : Ω → Fin r}
open OrderAttr (Tests reset)
open AltInvert (Dictionary)
variable {Y : Ω → OrderAttr.Model b k} {I : Dictionary b b} {value : Ω → Nat}

section

set_option genInjectivity false in
structure Point (o : Orbit G steps) (k : Nat) where
  d : Nat
  A : Support.Action o.P d
  small : OrderAttr.Point A k
  bound : o.f ≤ 2^(2*k^2)

variable {o : Orbit G steps} (p : Point o k) (gen : EdgeRead.Generated G S)

def Point.model (p : Point o k) (gen : EdgeRead.Generated G S) : OrderAttr.Model b k where
  n := o.f
  G := o.P
  S i := o.θ (S i)
  d := p.d
  A := p.A
  point := p.small
  gen := by
    intro x
    obtain ⟨y,rfl⟩ := o.node.point.onto x
    obtain ⟨V,rfl⟩ := gen y
    exact ⟨V,(CosetWords.map_eval _ _ _ o.node.point.map_mul S _ (fun _ => rfl) V).symm⟩
  bound := p.bound

theorem Point.signed (V) :
    (p.model gen).val V = o.θ (evalWord G S V) :=
  (CosetWords.map_eval _ _ _ o.node.point.map_mul S _ (fun _ => rfl) V).symm

include p gen in
theorem Point.positive (w) :
    evalPositive o.P (fun i => o.θ (S i)) w = o.image S w := by
  unfold Earlier.Orbit.image
  rw [← evalPositive_asSigned,← evalPositive_asSigned G]
  exact p.signed gen _

theorem Point.attribute (h : Earlier.Attribute o.P (o.image S) xs u) :
    (p.model gen).attr xs u := by
  change Earlier.Attribute o.P (evalPositive o.P (fun i => o.θ (S i))) xs u
  refine ⟨h.pos,?_,?_⟩
  · rintro v ⟨w,m,d⟩
    rw [p.positive gen] at d
    exact h.multiple v ⟨w,m,d⟩
  intro t all
  apply h.least
  rintro v ⟨w,m,d⟩
  apply all v
  rw [← p.positive gen] at d
  exact ⟨w,m,d⟩

theorem read_attr (read : OrderAttr.Reader env t h Y xs M)
    (val : ∀ x, (Y x).attr xs (value x)) : Number env t h M value := by
  intro i
  apply (read i).congr
  intro x
  exact ⟨fun p => (val x).unique p,fun e => by rw [← e]; exact val x⟩

end

section
open EdgeRead (Scene)
variable {R₀ : Ω → Scene q u a} {letters : Fin b → Ω → Scene q u a} {runs : Fin N → Dictionary b b}
  {finalTag : Fin N → Fin r → Nat} {classOf : Fin r → Nat}

/-! ## Reading all fields of the point record on each fixed level and model -/

def Same (env : Observation Ω b) (t h : Nat) (z : Ω → Nat) :=
  ∀ i, Signal env t h (fun x => z x = i)

theorem given (eq : ∀ x, value x = u) (env : Observation Ω b) (t h) :
    Same env t (h+1) value := by
  intro i
  apply (OrderAttr.fixed env t h (u = i)).congr
  intro x
  rw [eq]

def depth (h l v : Nat) := h+l+4+v+1

structure Record (env : Observation Ω b) (t h C M K : Nat)
    (O : Fin r → Orbit G steps) (owner : Ω → Fin r)
    (classOf D E F : Fin r → Nat) (finalTag : Fin N → Fin r → Nat)
    (R₀ : Ω → Scene q u a) (letters : Fin b → Ω → Scene q u a) : Prop where
  level : Same env t h (fun x => (O (owner x)).level)
  model : Same env t h (fun x => classOf (owner x))
  rows : Layout env t h R₀
  tables : ∀ i, Letter env t h (letters i)
  label : Same env t h (fun x => (O (owner x)).label C)
  order : Number env t h M (fun x => F (owner x))
  first : Number env t h K (fun x => D (owner x))
  second : Number env t h M (fun x => E (owner x))
  third : ∀ i, Residual env t h M (fun x => finalTag i (owner x))

theorem read (gen : EdgeRead.Generated G S) (pt : ∀ y, Point (O y) k)
    (level : ∀ x, (O (owner x)).level = i) (model : ∀ x, classOf (owner x) = j)
    (label : ∀ x, (O (owner x)).label C = w)
    (rows : Layout env t h R₀) (each : ∀ i, Letter env t h (letters i))
    (data : Tags C S O xs D E F)
    (reader : OrderAttr.Reader env t h (fun x => (pt (owner x)).model gen) xs M)
    (words : Tests env t h L (fun x => (pt (owner x)).model gen))
    (one : Detectors S O (fun y => (O y).label C) i K L) (two : Detectors S O F i M L)
    (len : ∀ j z, reset k M*(Loops.err (runs j) z).length ≤ L)
    (last : ∀ j y, Third ((pt y).model gen) (runs j) (finalTag j y))
    (few : i ≤ 2^l) (alphabet : b ≤ 2^l) (fit : M ≤ 2^v) (types : K ≤ 2^v) :
    Record env t (depth h l v) C M K O owner classOf D E F finalTag R₀ letters := by
  have see : Probes env S O owner L t h := by
    apply probes words
    intro x V
    change ((pt (owner x)).model gen).val V = (O (owner x)).P.one ↔ _
    rw [Point.signed]
    exact Iff.rfl
  have widen : h ≤ h+l+4+v :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)
  have le : h ≤ depth h l v := Nat.le_trans widen (Nat.le_succ _)
  exact ⟨given level _ _ _,given model _ _ _,rows.raise le,fun z => (each z).raise le,
    given label _ _ _,
    (read_attr reader (fun x => (pt (owner x)).attribute gen (data.attr _))).raise le,
    tag_number one see level few types data.first,tag_number two see level few fit data.second,
    fun j => third words alphabet fit (len j) (fun x => last j (owner x))⟩

theorem unique (pos : 0 < u) (le : u ≤ M) :
    ∃ i : Fin M, u = i.val+1 ∧ ∀ j : Fin M, u = j.val+1 → i = j := by
  obtain ⟨i,e⟩ := SWP.gap pos
  rw [Nat.add_comm] at e
  rw [← e] at le
  exact ⟨⟨i,le⟩,e.symm,fun _ eq => Fin.ext (Nat.succ.inj (e.trans eq))⟩

theorem one_or_failure {U : OrderAttr.Model b k} (p : Third U I u) (M) :
    (∃ i : Fin M, u = i.val+1 ∧ ∀ j : Fin M, u = j.val+1 → i = j) ↔ ¬ M < u := by
  constructor
  · rintro ⟨i,e,_⟩
    rw [e]
    exact Nat.not_lt_of_ge i.isLt
  exact fun no => unique p.pos (Nat.le_of_not_gt no)

end

end SWP.RecordRead
