import SWP.S08OrbitComparisons.Classical.ReadingIntervalGrid
import SWP.S03GroupWords.Classical.SimultaneousLinear

/-! # Descent from a lifted word to a tuple of projective readings -/

namespace SWP.ReadingInterval
open SWP.PositiveWalk SWP.Counting
open SWP.ReadingShift (Representatives System Reading SectionAt)
open SWP.Interval (move)
open SWP.Outer (Auto)
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.KernelTests (Hom)
variable {n m a b d e h t k q s u p l r v c : Nat} {T : FinGroup m} {G : FinGroup n}
  {F : FinGroup d} {L : FinGroup l} {P : Fin n → Prop} {K : Fin d → Prop} {π : Fin d → Fin m}
  {Y : Fin a → Fin m} {R : Fin s → Int → Fin a → Fin m} {E : Fin s → Fin n → Fin m}
  {B : Int → Fin a → Fin n} {x y : Fin n} {i j : Int}

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
variable {V : Gain.Pair b a} {ρ : Fin s → Fin l → Fin d} {S : Fin (b*a) → Fin l}
  {W : Fin s → Fin b → Fin a → Fin m}

def slots (R : Fin s → Int → Fin a → Fin m) (b : Nat) :=
  fun j (i : Fin b) => R j (move 1 i.val)

def letters (V : Gain.Pair b a) (B : Int → Fin a → Fin n) :=
  fun z => B (move 1 (V.left z).val) (V.right z)

theorem Grid.into (w : Grid A F C K π W L ρ S) (h : FiniteSubgroup F K)
    (j) (x) : K (ρ j x) := by
  obtain ⟨u,rfl⟩ := w.generated x
  rw [map_word (w.hom _) (U:=fun i => ρ j (S i)) (fun _ => rfl)]
  apply Powers.word_in h _ u
  intro z
  obtain ⟨i,y,rfl⟩ := Gain.decode z
  exact (w.column j i).into _

theorem Grid.position (w : Grid A F C K π W L ρ S) (i : Fin b) :
    Hom A L (fun z => S (Extract.pack i z)) := by
  intro x y
  apply w.sep
  intro j
  rw [w.hom j]
  exact (w.column j i).hom _ _

theorem Grid.row (w : Grid A F C K π W L ρ S) (p : Data F T C K π D)
    (j) : Hom L T (fun x => π (ρ j x)) := by
  intro x y
  exact (congrArg π (w.hom j x y)).trans
    (p.projection _ _ (w.into p.group j x) (w.into p.group j y))

theorem descends (w : Grid A F C K π (slots R b) L ρ S) (p : Data F T C K π D)
    (sys : System G T R E B) (x : Fin l) : ∃ y, ∀ j, π (ρ j x) = E j y := by
  obtain ⟨u,rfl⟩ := w.generated x
  obtain ⟨V⟩ := Gain.pairs b a
  refine ⟨evalWord G (letters V B) u,?_⟩
  intro j
  have eq (z) : π (ρ j (S z)) = E j (letters V B z) := by
    obtain ⟨i,y,rfl⟩ := Gain.decode z
    rw [letters,V.fst,V.snd,sys.at_time]
    exact (w.column j i).agree y
  exact (map_word (w.row p j) (S:=S) (U:=fun z => E j (letters V B z)) eq u).trans
    (map_word (sys.hom j) (S:=letters V B) (fun _ => rfl) u).symm

theorem projection (w : Grid A F C K π (slots R b) L ρ S) (p : Data F T C K π D)
    (sys : System G T R E B) (V : Gain.Pair b a) :
    ∃ f, Hom L G f ∧ (∀ x j, π (ρ j x) = E j (f x)) ∧
      ∀ z, f (S z) = letters V B z := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ (descends w p sys)
  refine ⟨f,?_,h,?_⟩
  · intro x y
    apply sys.sep
    intro j
    rw [sys.hom _,← h,← h,← h]
    exact w.row p _ _ _
  intro z
  obtain ⟨i,y,rfl⟩ := Gain.decode z
  apply sys.sep
  intro j
  rw [← h,letters,V.fst,V.snd,sys.at_time]
  exact (w.column j i).agree y

/-! ## Signed diameter descends along the exact list of projected generators -/

theorem on_generators (p : Representatives T Y k R) (sys : System G T R E B)
    (V : Gain.Pair (1+DyadicCalendar.ceilLog n) a) {S : Fin ((1+DyadicCalendar.ceilLog n)*a) → Fin l}
    {f : Fin l → Fin n} (hom : Hom L G f) (e : ∀ z, f (S z) = letters V B z) :
    ∀ y, ∃ x, f x = y := by
  have h : Section.Hom L CosetWords.Whole G f := fun x y _ _ => hom x y
  have sub := h.group (CosetWords.whole_subgroup _)
  have at_all (j : Nat) (lt : j < 1+DyadicCalendar.ceilLog n) (z : Fin a) :
      Image f CosetWords.Whole (B (move 1 j) z) := by
    refine ⟨S (Extract.pack ⟨j,lt⟩ z),trivial,?_⟩
    rw [e,letters,V.fst,V.snd]
  intro y
  obtain ⟨x,_,e⟩ := ReadingShift.all p sys 1 sub at_all y
  exact ⟨x,e⟩

theorem transfer {U : Fin b → Fin n} (P : Fin n → Prop) (mem : ∀ i, P (U i))
    (w : SignedWord b) : ∃ v : SignedWord n, v.length = w.length ∧
      (∀ j ∈ v, P j.1) ∧ evalWord G id v = evalWord G U w := by
  induction w with
  | nil => exact ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h),rfl⟩
  | cons j w ih =>
    obtain ⟨v,le,ok,e⟩ := ih
    obtain ⟨i,b⟩ := j
    refine ⟨(U i,b)::v,congrArg Nat.succ le,?_,?_⟩
    · intro a h
      cases h with
      | head => exact mem i
      | tail _ t => exact ok _ t
    rw [evalWord_cons,evalWord_cons,e]
    cases b <;> rfl

def cost (n : Nat) := 1+DyadicCalendar.ceilLog n

theorem width (p : Representatives T Y k R) (sys : System G T R E B)
    (data : Data F T C K π D) {S : Fin (cost n*a) → Fin l}
    (w : Grid A F C K π (slots R (cost n)) L ρ S)
    (diam : ∀ x, ∃ u : SignedWord (cost n*a), u.length ≤ v ∧ evalWord L S u = x) :
    Interval.Width G (Interval.Union (Interval.series (SectionAt B) 1) 0 (cost n)) v := by
  obtain ⟨V⟩ := Gain.pairs (cost n) a
  obtain ⟨f,hom,_,e⟩ := projection w data sys V
  have mem (i) : Interval.Union (Interval.series (SectionAt B) 1) 0 (cost n)
      (letters V B i) := by
    refine ⟨V.left i,?_⟩
    rw [Nat.zero_add]
    exact ⟨V.right i,rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := on_generators p sys V hom e y
  obtain ⟨u,le,rfl⟩ := diam x
  obtain ⟨t,eq,h,r⟩ := transfer (G:=G) _ mem u
  exact ⟨t,Nat.le_trans (Nat.le_of_eq eq) le,h,r.trans (map_word hom e u).symm⟩

end

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
variable {V : Gain.Pair b a} {ρ : Fin s → Fin l → Fin d} {S : Fin (b*a) → Fin l}
  {W : Fin s → Fin b → Fin a → Fin m}
open SWP.Pairing (Mat)
open SWP.SimultaneousLinear (Tables Alphabet Adapted Factor Embedding ClassWidth
  KernelDiameter numeral)
variable {M X : Type} [Field M] [Field X] {ι : M → X} {label : M → Fin q} {Z : Fin d → Mat M r}

/-! ## The faithful matrix representation of the lift and the projected order bound -/

structure MatrixGroup (F : FinGroup d) (Z : Fin d → Mat M r) : Prop where
  rep : Restriction.Rep F CosetWords.Whole Z
  faithful : ∀ x, (∀ i j, Z x i j = Pairing.unit i j) → x = F.one

theorem MatrixGroup.size (P : MatrixGroup F Z) (alpha : Alphabet M q label) :
    d ≤ q^(r*r) := by
  have t : Tables F (fun _ : Fin 1 => Z) := ⟨fun _ => P.rep,
    fun _ h => P.faithful _ (h point)⟩
  have e := SimultaneousLinear.size alpha t
  rwa [Nat.pow_one,← Nat.pow_mul] at e

theorem MatrixGroup.quotient (P : MatrixGroup F Z) (alpha : Alphabet M q label)
    (onto : ∀ y, ∃ x, K x ∧ π x = y) : m ≤ q^(r*r) := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun y x => K x ∧ π x = y) onto
  exact Nat.le_trans (SimultaneousLinear.count f
    (fun x y e => (h x).2.symm.trans ((congrArg π e).trans (h y).2))) (P.size alpha)

def tuple (Z : Fin d → Mat M r) (ρ : Fin s → Fin l → Fin d) :=
  fun j x => Z (ρ j x)

theorem Grid.tables (w : Grid A F C K π W L ρ S) (P : MatrixGroup F Z) :
    Tables L (tuple Z ρ) := by
  constructor
  · intro j
    refine ⟨CosetWords.whole_subgroup L,?_,?_⟩
    · intro x i
      unfold tuple
      rw [(w.hom j).one]
      exact P.rep.one x i
    intro x y _ _ z i
    unfold tuple
    rw [w.hom j]
    exact P.rep.mul trivial trivial _ _
  intro x h
  apply w.sep
  intro j
  exact (P.faithful _ (h j)).trans (w.hom j).one.symm

end

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
variable {V : Gain.Pair b a} {ρ : Fin s → Fin l → Fin d} {S : Fin (b*a) → Fin l}
  {W : Fin s → Fin b → Fin a → Fin m}
open SWP.Pairing (Mat)
open SWP.SimultaneousLinear (Tables Alphabet Adapted Factor Embedding ClassWidth
  KernelDiameter numeral)
variable {M X : Type} [Field M] [Field X] {ι : M → X} {label : M → Fin q} {Z : Fin d → Mat M r}

/-! ## Applying the simultaneous linear diameter estimate to the actual lift -/

/-- The remaining linear algebra inputs of 3.25. These are bases
adapted to the irreducible subquotients over the chosen splitting
field, for subgroups with exactly the indicated coordinate images. -/
def Splitting (F : FinGroup d) (C : Fin d → Prop) (Z : Fin d → Mat M r) (ι : M → X) :=
  ∀ {s a b l : Nat} (A : FinGroup a) (L : FinGroup l)
    (ρ : Fin s → Fin l → Fin d) (S : Fin (b*a) → Fin l),
    CosetWords.SignedGenerates L S → (∀ j, Hom L F (ρ j)) →
    (∀ x y, (∀ j, ρ j x = ρ j y) → x = y) →
    (∀ i : Fin b, Hom A L (fun z => S (Extract.pack i z))) →
    (∀ j (i : Fin b), Displays F C (fun z => ρ j (S (Extract.pack i z)))) →
    ∃ c, ∃ B : Fin c → Factor L S (tuple Z ρ) ι,
      ∃ U : Fin s → Fin l → Mat X r, Nonempty (Adapted B U)

structure Inputs (F : FinGroup d) (C : Fin d → Prop) (Z : Fin d → Mat M r)
    (ι : M → X) (label : M → Fin q) (u v : Nat) : Prop where
  width : ClassWidth u
  kernel : KernelDiameter v
  schreier : Projective.Schreier
  matrices : MatrixGroup F Z
  field : Embedding ι
  alpha : Alphabet M q label
  char : ∃ p, numeral X p = 0 ∧ 0 < p ∧ p ≤ q
  split : Splitting F C Z ι

variable [DecidableEq M] [DecidableEq X]

theorem bound (p : Inputs F C Z ι label u v) (w : Grid A F C K π W L ρ S) (x) :
    ∃ t : SignedWord (b*a), t.length ≤ (s*q^r)^(v+u+45) ∧ evalWord L S t = x := by
  obtain ⟨c,Y,U,⟨ad⟩⟩ := p.split A L ρ S w.generated w.hom w.sep w.position
    (fun j i => (w.column j i).form)
  obtain ⟨h,hp,pos,le⟩ := p.char
  exact SimultaneousLinear.diameter p.width p.kernel p.schreier w.generated p.field
    (w.tables p.matrices) p.alpha ad hp pos le x

theorem window_width (p : Inputs F C Z ι label u v) (simple : NonabelianSimple T)
    (data : Data F T C K π D) (hom : Hom A T Y) (all : ∀ x, (∃ z, Y z = x) ↔ D x)
    (reps : Representatives T Y k R) (sys : System G T R E B) :
    Interval.Width G (Interval.Union (Interval.series (SectionAt B) 1) 0 (cost n))
      ((s*q^r)^(v+u+45)+1) := by
  have lift (j) (i : Fin (cost n)) : ∃ J,
      Column A F C K π (slots R (cost n) j i) J :=
    column simple data hom all (reps.reads j) _
  obtain ⟨l,L,ρ,S,w⟩ := grid lift
  apply width reps sys data w
  intro x
  obtain ⟨t,le,e⟩ := bound p w x
  exact ⟨t,Nat.le_succ_of_le le,e⟩

end

section
set_option exponentiation.threshold 1000

/-! ## An absolute interval exponent on the natural number scale -/

def exponent (u v : Nat) := 2+(262*(v+u+45)+1)+265*2

theorem logarithm (mats : m ≤ q^(r*r)) (sz : n ≤ m^s) :
    DyadicCalendar.ceilLog n ≤ q*(r*r)*s := by
  apply (DyadicCalendar.ceilLog_spec n).2
  have b := Nat.pow_le_pow_left (Nat.le_trans mats (Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=q))) (r*r))) s
  rw [← Nat.pow_mul 2 q,← Nat.pow_mul] at b
  exact Nat.le_trans sz b

theorem plus_one {X : Nat} (big : 2 ≤ X) (h : n ≤ X^v) : n+1 ≤ X^(v+1) := by
  have pos : 0 < X^v := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big)
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ big)
  rw [Nat.mul_two]
  exact Nat.add_le_add h pos

theorem input_size (pos : 0 < k) (large : 2 ≤ q) (dim : 0 < r) :
    q ≤ k*q^r ∧ r ≤ k*q^r ∧ q^r ≤ k*q^r := by
  have le := Nat.le_mul_of_pos_left (q^r) pos
  have ql := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) large) dim
  rw [Nat.pow_one] at ql
  exact ⟨Nat.le_trans ql le,Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left large _) le),le⟩

theorem length_bound (pos : 0 < k) (large : 2 ≤ q) (dim : 0 < r)
    (mats : m ≤ q^(r*r)) (sz : n ≤ m^s) (le : s ≤ (k*q^r)^261) (u v : Nat) :
    4*((s*q^r)^(v+u+45)+1)*(1+DyadicCalendar.ceilLog n)^2 ≤ (k*q^r)^(exponent u v) := by
  let X := k*q^r
  obtain ⟨x,y,z⟩ := input_size pos large dim
  have big := Nat.le_trans large x
  have lim := Nat.le_trans (logarithm mats sz)
    (Nat.mul_le_mul (Nat.mul_le_mul x (Nat.mul_le_mul y y)) le)
  have log : DyadicCalendar.ceilLog n ≤ X^264 := by
    apply Nat.le_trans lim
    apply Nat.le_of_eq
    change X*(X*X)*X^261 = X^(3+261)
    rw [Nat.pow_add,Nat.mul_comm X (X*X),Nat.pow_succ X 2,Nat.pow_two]
  have times := Nat.pow_le_pow_left (Nat.mul_le_mul le z) (v+u+45)
  rw [← Nat.pow_succ,← Nat.pow_mul] at times
  have total := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left big 2) (plus_one big times))
    (Nat.pow_le_pow_left (plus_one big log) 2)
  rw [Nat.add_comm (DyadicCalendar.ceilLog n),← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at total
  exact total

end

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
variable {V : Gain.Pair b a} {ρ : Fin s → Fin l → Fin d} {S : Fin (b*a) → Fin l}
  {W : Fin s → Fin b → Fin a → Fin m}
open SWP.Pairing (Mat)
open SWP.SimultaneousLinear (Tables Alphabet Adapted Factor Embedding ClassWidth
  KernelDiameter numeral)
variable {M X : Type} [Field M] [Field X] {ι : M → X} {label : M → Fin q} {Z : Fin d → Mat M r}
set_option exponentiation.threshold 1000

/-! ## One interval and ordered list for all readings in the specified range -/

theorem constrain {r : Int → Fin m → Fin m} (read : Reading T id k r)
    (Y : Fin a → Fin m) : Reading T Y k (fun i x => r i (Y x)) := by
  obtain ⟨d,le,u,v,C,c,B,b,h,e⟩ := read
  exact ⟨d,le,u,v,C,c,B,b,h,fun i x => e i (Y x)⟩

theorem convert (T : FinGroup m) (r : Int → Fin m → Fin m) (Y : Fin a → Fin m)
    (i : Int) (w : Fin b → Fin a) :
    product T i r b (fun j => Y (w j)) = product T i (fun u x => r u (Y x)) b w := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [product,product]
    exact congrArg (fun z => T.mul z _) (ih (fun j => w j.castSucc))

def Spells (T : FinGroup m) (D : Fin m → Prop) (k h : Nat) :=
  ∀ b, h ≤ b → ∀ (i j : Int) (z : Fin m), D z → ∃ w : Fin b → Fin m,
    (∀ t, D (w t)) ∧ ∀ r, Reading T id k r → product T i r b w = r j z

variable [DecidableEq M] [DecidableEq X]

theorem uniform (input : Inputs F C Z ι label u v)
    (simple : NonabelianSimple T) (data : Data F T C K π D)
    (onto : ∀ y, ∃ x, K x ∧ π x = y)
    (hom : Hom A T Y) (all : ∀ x, (∃ z, Y z = x) ↔ D x)
    (dim : 0 < r) (reps : Representatives T Y k R)
    (small : s ≤ (k*q^r)^261) : Spells T D k ((k*q^r)^exponent u v) := by
  intro b long i j z hz
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · refine ⟨fun _ => z,fun _ => hz,?_⟩
    rintro _ ⟨d,le,u,_⟩
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le u.isLt le))
  obtain ⟨n,G,E,B,sys⟩ := system reps
  have len := length_bound pos input.alpha.two dim (input.matrices.quotient input.alpha onto)
    (size sys) small u v
  obtain ⟨x,rfl⟩ := (all _).mpr hz
  obtain ⟨w,e⟩ := ordered_list simple reps sys hom (Nat.succ_pos _)
    (window_width input simple data hom all reps sys) (Nat.le_trans len long) i j x
  refine ⟨fun i => Y (w i),fun t => (all _).mp ⟨w t,rfl⟩,?_⟩
  intro r read
  exact (convert T r Y i w).trans (e _ (constrain read _))

end

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
open SWP.Pairing (Mat Ambient)
open SWP.Offered (IsOffered)

/-! ## Reindexing the offered copy by its own group elements -/

theorem Data.subgroup (data : Data F T C K π D) : FiniteSubgroup T D := by
  obtain ⟨g,h⟩ := data.copies _ (Readings.id_auto T)
  have hom : Section.Hom F (Moved F C g) T π :=
    fun _ _ x y => data.projection _ _ (h.inside _ x) (h.inside _ y)
  have sub := hom.group h.group
  have eq (x) : D x ↔ Image π (Moved F C g) x := by
    apply Iff.trans _ (h.onto x).symm
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact hy
  exact ⟨(eq _).mpr sub.1,
    fun _ _ x y => (eq _).mpr (sub.2.1 _ _ ((eq _).mp x) ((eq _).mp y)),
    fun _ h => (eq _).mpr (sub.2.2 _ ((eq _).mp h))⟩

theorem move_copy {M : Type} [Field M] {H : Ambient F M 64 e}
    {Δ : Mat M 64 → M} {f : Fin m → Fin m} (a : Auto T f)
    (off : IsOffered H T π Δ D) : IsOffered H T π Δ (Image f D) := by
  obtain ⟨θ,b,h⟩ := off
  refine ⟨_,Readings.comp a b,?_⟩
  intro t
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨θ x,(h _).mp ⟨x,hx,rfl⟩,e⟩
  rintro ⟨y,hy,e⟩
  obtain ⟨x,hx,rfl⟩ := (h _).mpr hy
  exact ⟨x,hx,e⟩

end

section
open SWP.Offered (Moved)
open SWP.SimpleQuotients (Image)
variable {A : FinGroup a} {C : Fin d → Prop} {D : Fin m → Prop} {J : Fin a → Fin d}
open SWP.Pairing (Mat Ambient Kind Full Volume Compatible Vec Fixed SolubleOver Isometry
  Copy Prime)
open SWP.Offered (IsOffered Projection ActsLinearly Comparison)
variable {M X : Type} [Field M] [Field X] {ι : M → X} {label : M → Fin q}
  {Z : Fin d → Mat M (128+e)} {H : Ambient F M 64 e} {Δ : Mat M 64 → M} {σ : M → M} {kind : Kind}
  {form : Vec M e → Vec M e → M}
variable [DecidableEq M] [DecidableEq X]

/-! ## Uniform ordered intervals for the classical readings -/

/-- 8.28. Every sufficiently long interval works, for any signed starting
and target positions. The single list belongs to the offered copy and
is chosen before the size, source, output or two shifts of the reading. -/
theorem uniform_interval [DecidablePred D] (simple : NonabelianSimple T)
    (proj : Projection H K T π) (rank : 160 ≤ 128 + e)
    (full : Full H) (det : Volume Δ) (rest : Compatible form)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F K (Isometry H kind σ form))
    (cmp : Comparison H K T π) (lin : ActsLinearly H)
    (classes : ∃ s, s ≤ 100*q^(128+e) ∧
      ∃ A : Fin s → Fin m → Fin m, Readings.Classes T A)
    (input : Inputs F (Copy H Pairing.Prime) Z ι label u v)
    (offered : IsOffered H T π Δ D) (k : Nat) :
    Spells T D k ((k*q^(128+e))^exponent u v) := by
  have data : Data F T (Copy H Pairing.Prime) K π D :=
    ⟨proj.group,proj.ep.mul,fun _ h =>
      Offered.classical_lift proj rank full det rest law chain cmp (move_copy h offered)⟩
  obtain ⟨A,Y,g,hy,hom⟩ := Section.subgroup data.subgroup
  have all (x) : (∃ z, Y z = x) ↔ D x := by
    constructor
    · rintro ⟨z,rfl⟩; exact hy.valid _
    intro hx
    exact ⟨g x,hy.decode x hx⟩
  obtain ⟨s,small,R,reps⟩ := Readings.simultaneous_readings simple proj full det rest law
    chain cmp input.alpha lin input.alpha.two classes offered hy.valid k
  exact uniform input simple data proj.ep.surj hom all
    (Nat.lt_of_lt_of_le (by decide) rank) reps small

end

end SWP.ReadingInterval
