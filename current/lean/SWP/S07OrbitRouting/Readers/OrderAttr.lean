import SWP.S07OrbitRouting.Readers.OrderAttrWords

/-! # Padded point tables determine the kernel on all signed words -/

namespace SWP.OrderAttr
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.CosetWords (Whole)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h i j k l m n q r s t u v w B C L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {A : Action G d} {H F U : Fin n → Prop} {x y z : Fin n}

def expand (A : Action G d) (le : d ≤ Q) : Action G Q where
  act x := Transport.pad le (A.act x)
  one i := by
    unfold Transport.pad
    by_cases h : i.val < d
    · rw [dite_eq_left h,A.one]
      exact Fin.ext rfl
    rw [dite_eq_right h]
  mul x y i := by
    unfold Transport.pad
    by_cases h : i.val < d
    · rw [dite_eq_left h,dite_eq_left h,A.mul,dite_eq_left]
      rfl
    rw [dite_eq_right h,dite_eq_right h,dite_eq_right h]

theorem faithful (p : Faithful A Whole) (le : d ≤ Q) : Faithful (expand A le) Whole := by
  intro g _ eq
  apply p _ trivial
  intro i
  have e : Transport.pad le (A.act g) (Fin.castLE le i) = _ := eq (Fin.castLE le i)
  unfold Transport.pad at e
  rw [dite_eq_left (show (Fin.castLE le i).val < d from i.isLt)] at e
  exact Fin.ext (congrArg (@Fin.val Q) e)

def Model.padded (X : Model b k) := expand X.A X.point.few

def Equivalent (X Y : Model b k) : Prop := ∀ w, X.val w = X.G.one ↔ Y.val w = Y.G.one

theorem inverse_eq {A : Action G d} {C : Action T d} {u : Fin n} {v : Fin m}
    (eq : ∀ i, A.act u i = C.act v i) (i) :
    A.act (G.inv u) i = C.act (T.inv v) i := by
  apply A.inj u
  rw [A.redo,eq,C.redo]

theorem same_words {A : Action G d} {C : Action T d} {Y : Fin b → Fin m}
    (eq : ∀ i j, A.act (S i) j = C.act (Y i) j) (v : SignedWord b) (i) :
    A.act (evalWord G S v) i = C.act (evalWord T Y v) i := by
  induction v with
  | nil => exact (A.one _).trans (C.one _).symm
  | cons x v ih =>
    rw [evalWord_cons,evalWord_cons,A.mul,C.mul,ih]
    obtain ⟨j,e⟩ := x
    cases e
    · exact inverse_eq (eq j) _
    exact eq j _

theorem equivalent {X Y : Model b k}
    (eq : ∀ i j, X.padded.act (X.S i) j = Y.padded.act (Y.S i) j) :
    Equivalent X Y := by
  have hx : Faithful X.padded Whole := faithful X.point.faithful _
  have hy : Faithful Y.padded Whole := faithful Y.point.faithful _
  intro w
  have e (i) : X.padded.act (X.val w) i = Y.padded.act (Y.val w) i := same_words eq w i
  constructor
  · intro a
    apply hy _ trivial
    intro i
    rw [← e,a,X.padded.one]
  intro a
  apply hx _ trivial
  intro i
  rw [e,a,Y.padded.one]

section
open Signature (Vec)
open OrbitCodes (EqBits stack stack_iff pad pad_iff)

/-! ## Compressing the set of assignments to one representative per binary table -/

def tableBits (b k : Nat) := k^2*k^2*b
def bits (X : Model b k) : Vec (tableBits b k) :=
  stack (k^2*k^2) b (fun j => stack (k^2) (k^2)
    (pad (Nat.le_refl _) (X.padded.act (X.S j))))

theorem bits_eq {X Y : Model b k} (eq : EqBits (bits X) (bits Y)) : Equivalent X Y := by
  apply equivalent
  intro i
  exact (pad_iff (Nat.le_refl _)).mp (stack_iff.mp (stack_iff.mp eq i))

theorem representatives (pos : 0 < N) (X : Fin N → Model b k) :
    ∃ F₀ : Fin (2^tableBits b k) → Model b k, ∃ δ : Fin N → Fin (2^tableBits b k),
      ∀ i, Equivalent (X i) (F₀ (δ i)) := by
  let L := tableBits b k
  obtain ⟨Y,_,hit⟩ := AltInvert.index (Signature.rows L) (Signature.count L)
  obtain ⟨δ,codes⟩ := CosetWords.finite_selection (fun i j => EqBits (Y j) (bits (X i))) (by
    intro i
    obtain ⟨v,mem,h⟩ := Signature.available (bits (X i))
    obtain ⟨j,rfl⟩ := hit v mem
    exact ⟨j,h⟩)
  obtain ⟨r,ok⟩ := CosetWords.finite_selection (fun j (i : Fin N) =>
    ∀ u, δ u = j → δ i = j) (by
      intro j
      rcases Coord.finite_cases (fun u => δ u = j) (fun _ => Decidable.em _) with ⟨u,h⟩ | no
      · exact ⟨u,fun _ _ => h⟩
      exact ⟨⟨0,pos⟩,fun u e => (no u e).elim⟩)
  refine ⟨fun j => X (r j),δ,fun i => bits_eq ?_⟩
  intro p
  have e := codes (r (δ i)) p
  rw [ok _ i rfl] at e
  exact (codes i p).symm.trans e

end

section
variable {Ω : Type}
variable {E : Observation Ω b} {Q R : Ω → Prop}
open Affine (gp)
open Earlier (Values Order)
variable {F₀ : Fin N → Model b k} {δ : Ω → Fin N} {X : Ω → Model b k} {xs : List (PositiveWord b)}
  {g : PositiveWord b}
variable {U V : Model b k}

/-! ## Kernel equivalence preserves the radical test and the least common multiple -/

theorem same_keep (input : Series.ProductInput) (p : Bounds b k c N B)
    {i j : Fin N} (eq : Equivalent (F₀ i) (F₀ j)) (g : PositiveWord b) :
    (F₀ i).keep g ↔ (F₀ j).keep g := by
  obtain ⟨f,_,R,_,all⟩ := schedule p F₀ (Nat.le_refl (positiveToSigned g).length) (rounds k)
  have keep (i) : (F₀ i).keep g ↔ ∀ j, (F₀ i).val (R j) = (F₀ i).G.one := by
    have e := (radical_test input (F₀ i).point _).trans (zero_iff (all i))
    unfold Model.val at e
    rw [evalPositive_asSigned] at e
    exact e
  exact (keep i).trans ((show (∀ u, (F₀ i).val (R u) = (F₀ i).G.one) ↔
    (∀ u, (F₀ j).val (R u) = (F₀ j).G.one) from
      ⟨fun p u => (eq _).mp (p u),fun p u => (eq _).mpr (p u)⟩).trans (keep j).symm)

theorem Equivalent.keep (eq : Equivalent U V) (input : Series.ProductInput)
    (big : 2 ≤ k) (alphabet : b ≤ k^c) (g : PositiveWord b) : U.keep g ↔ V.keep g := by
  let F := fun i : Fin 2 => if i.val = 0 then U else V
  have p : Bounds b k c 2 1 := ⟨big,alphabet,by decide,by decide⟩
  exact same_keep input p (F₀:=F) (i:=⟨0,by decide⟩) (j:=⟨1,by decide⟩) eq g

theorem Equivalent.power (eq : Equivalent U V) (g : PositiveWord b) (j : Nat) :
    gp U.G (U.word g) j = U.G.one ↔ gp V.G (V.word g) j = V.G.one := by
  have e := eq (Gate.times (positiveToSigned g) j)
  rw [Model.val,Model.val,Gate.times_eval,Gate.times_eval,evalPositive_asSigned,
    evalPositive_asSigned] at e
  exact e

theorem Equivalent.order (eq : Equivalent U V) (g : PositiveWord b)
    (a : Order U.G (U.word g) u) (b : Order V.G (V.word g) v) : u = v := by
  have e (M) := (odd_iff U.point (M:=M) a).symm.trans
    ((eq.power g _).trans (odd_iff V.point b))
  exact Nat.le_antisymm (Nat.le_of_dvd b.pos ((e v).mpr (Nat.dvd_refl _)))
    (Nat.le_of_dvd a.pos ((e u).mp (Nat.dvd_refl _)))

theorem Equivalent.attr (eq : Equivalent U V) (input : Series.ProductInput)
    (big : 2 ≤ k) (alphabet : b ≤ k^c) (xs : List (PositiveWord b)) (u : Nat) :
    U.attr xs u ↔ V.attr xs u := by
  have val (v) : Values xs (fun g w => U.keep g ∧ Order U.G (U.word g) w) v ↔
      Values xs (fun g w => V.keep g ∧ Order V.G (V.word g) w) v := by
    constructor
    · rintro ⟨g,h,p,a⟩
      obtain ⟨w,o⟩ := Earlier.order V.G (V.word g)
      exact ⟨g,h,(eq.keep input big alphabet g).mp p,(eq.order g a o).symm ▸ o⟩
    rintro ⟨g,h,p,a⟩
    obtain ⟨w,o⟩ := Earlier.order U.G (U.word g)
    exact ⟨g,h,(eq.keep input big alphabet g).mpr p,eq.order g o a ▸ o⟩
  exact ⟨fun p => ⟨p.pos,fun v h => p.multiple v ((val v).mpr h),
    fun m a => p.least m (fun v h => a v ((val v).mp h))⟩,
    fun p => ⟨p.pos,fun v h => p.multiple v ((val v).mp h),
    fun m a => p.least m (fun v h => a v ((val v).mpr h))⟩⟩

end

section
variable {Ω : Type}
variable {E : Observation Ω b} {Q R : Ω → Prop}
open Affine (gp)
open Earlier (Values Order)
variable {F₀ : Fin N → Model b k} {δ : Ω → Fin N} {X : Ω → Model b k} {xs : List (PositiveWord b)}
  {g : PositiveWord b}

/-! ## Simultaneous order readings with no dependence on the number of assignments -/

theorem finite_reader {E : Observation (Fin N) b} {X : Fin N → Model b k}
    (input : Series.ProductInput) (big : 2 ≤ k) (alphabet : b ≤ k^c)
    (few : width k (tableBits b k) ≤ 2^j)
    (tests : Tests E s h (cost k c (tableBits b k) t M) X)
    (size : xs.length ≤ 2^l) (len : ∀ g ∈ xs, g.length ≤ t) (fit : M ≤ 2^r) :
    Reader E s (depth h j l r) X xs M := by
  rcases Nat.eq_zero_or_pos N with e | pos
  · subst N
    exact vacuous _ _ (fun i => Fin.elim0 i) _ _ _ _
  obtain ⟨F₀,δ,eq⟩ := representatives pos X
  have bound : Bounds b k c (2^tableBits b k) (tableBits b k) :=
    ⟨big,alphabet,Nat.pow_pos (by decide),Nat.le_refl _⟩
  have obs : Tests E s h (cost k c (tableBits b k) t M) (chooseModel F₀ δ) :=
    fun w u => (tests w u).congr (fun i => eq i w)
  exact fun i => (reader input bound few obs size len fit i).congr
    (fun x => ((eq x).attr input big alphabet xs _).symm)

end

/-! ## Polynomial counts and a fixed per-step length factor -/

def widthExp (c : Nat) := 3+2+(1+2+1)+(2+2+c+1)
def factorExp (c : Nat) := ((1+(c+26)+1)+(widthExp c+widthExp c+2))+1

theorem product (x : a ≤ k^i) (y : b ≤ k^j) : a*b ≤ k^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul x y

theorem single (big : 2 ≤ k) : 2 ≤ k^1 := by rw [Nat.pow_one]; exact big

theorem positive (big : 2 ≤ k) (i) : 1 ≤ k^i := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big)

theorem width_bound (big : 2 ≤ k) (alph : b ≤ k^c) :
    width k (tableBits b k) ≤ k^widthExp c := by
  have eight : 8 ≤ k^3 := Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_left big _)
  have sq := Nat.le_refl (k^2)
  exact product (product (product eight sq) (Enlarge.sum_bound big
    (product (single big) sq) (positive big _)))
    (Enlarge.sum_bound big (positive big _) (product (product sq sq) alph))

theorem factor_bound (big : 2 ≤ k) (alph : b ≤ k^c) :
    factor k c (tableBits b k) ≤ k^factorExp c := by
  have p : 0 < k := Nat.lt_of_lt_of_le (by decide) big
  have one := Enlarge.sum_bound big (product (single big) (Nat.le_refl (k^(c+26))))
    (positive big _)
  have w := width_bound big alph
  have two := product (product w w) (Nat.le_trans (by decide : 4 ≤ 2^2)
    (Nat.pow_le_pow_left big 2))
  exact Enlarge.sum_bound big
    (Nat.le_trans one (Nat.pow_le_pow_right p (Nat.le_add_right _ _)))
    (Nat.le_trans two (Nat.pow_le_pow_right p (Nat.le_add_left _ _)))

theorem reset_bound (big : 2 ≤ k) : reset k (k^10) ≤ k^(1+2+10) :=
  product (Nat.le_trans (DyadicCalendar.ceilLog_upper (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big)))
    (product (single big) (Nat.le_refl _))) (Nat.le_refl _)

theorem log_size (p : n ≤ k^c) : n ≤ 2^(ceilLog k*c) := by
  have z := Nat.le_trans p (Nat.pow_le_pow_left (DyadicCalendar.ceilLog_spec k).1 c)
  rwa [← Nat.pow_mul] at z

/-! ## Cleared square-logarithmic estimates for the entire schedule -/

def exponent (c u : Nat) := (factorExp c*11 + (u+1)) + ((1+2+10)+u) + 1
def depthExp (c a : Nat) := widthExp c+3+a+4+10+1

theorem up (big : 2 ≤ k) (p : n ≤ k^i) : n ≤ 2^(i*(ceilLog k)^2) := by
  have e := log_size p
  rw [Nat.mul_comm] at e
  rw [Nat.pow_two]
  exact Nat.le_trans e (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (DyadicCalendar.ceilLog_positive big))))

theorem powered (big : 2 ≤ k) (alph : b ≤ k^c) :
    factor k c (tableBits b k) ^ (rounds k+1) ≤ 2^((factorExp c*11)*(ceilLog k)^2) := by
  have steps : rounds k+1 ≤ 11*ceilLog k := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (rounds_bound k) (DyadicCalendar.ceilLog_positive big)
  have le := Nat.pow_le_pow_left (log_size (factor_bound big alph)) (rounds k+1)
  have e := Nat.le_trans le (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) steps)
  rw [← Nat.pow_mul,Nat.mul_comm (ceilLog k) (factorExp c),
    Nat.mul_assoc,← Nat.mul_assoc (ceilLog k),Nat.mul_comm (ceilLog k) 11,
    Nat.mul_assoc 11,← Nat.mul_assoc (factorExp c),← Nat.pow_two] at e
  exact e

theorem scaled (big : 2 ≤ k) (alph : b ≤ k^c) (words : t ≤ 2^(u*(ceilLog k)^2)) :
    cost k c (tableBits b k) t (k^10) ≤ 2^(exponent c u*(ceilLog k)^2) := by
  let z := (ceilLog k)^2
  have pos : 0 < z := Nat.pow_pos (DyadicCalendar.ceilLog_positive big)
  have step : 1+t ≤ 2^((u+1)*z) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (Enlarge.sum_bound (by decide : 2 ≤ 2)
      (Nat.pow_pos (by decide)) words)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left pos _))
  have first := LevelNames.combine (powered big alph) step
  have second := LevelNames.combine (up big (reset_bound big)) words
  let i := factorExp c*11 + (u+1)
  let j := 1+2+10+u
  have a : 2^(i*z) ≤ 2^((i+j)*z) := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have b : 2^(j*z) ≤ 2^((i+j)*z) := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have total := Enlarge.sum_bound (by decide : 2 ≤ 2) (Nat.le_trans first a)
    (Nat.le_trans second b)
  change _ ≤ 2^((i+j+1)*z)
  rw [Nat.add_mul _ 1,Nat.one_mul]
  exact Nat.le_trans total (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left pos _))

theorem depth_exact (h k c a : Nat) :
    depth h (ceilLog k*widthExp c) (ceilLog k*a) (ceilLog k*10) =
      h+((ceilLog k*widthExp c+3+ceilLog k*a+4+ceilLog k*10+1)) := by
  unfold depth
  repeat rw [Nat.add_assoc]

theorem depth_bound (big : 2 ≤ k) (h c a) :
    depth h (ceilLog k*widthExp c) (ceilLog k*a) (ceilLog k*10) ≤
      h + ceilLog k*depthExp c a := by
  rw [depth_exact,depthExp,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have pos := DyadicCalendar.ceilLog_positive big
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _) _)
      (Nat.le_mul_of_pos_left _ pos)) _) (Nat.le_mul_of_pos_left _ pos)) _

section
variable {Ω : Type}
variable {E : Observation Ω b} {Q R : Ω → Prop}
open Affine (gp)
open Earlier (Values Order)
variable {F₀ : Fin N → Model b k} {δ : Ω → Fin N} {X : Ω → Model b k} {xs : List (PositiveWord b)}
  {g : PositiveWord b}
open EdgeRead (View Readable tables)
variable {W : Fin q → SignedWord b} {D₀ : Fin d → SignedWord b} {P₀ : Fin d → Fin m}
  {Y : Fin f → SignedWord b} {code : Fin m → Signature.Vec w} {ρ : Ω → Fin n → Fin m}

/-! ## Applying the 7.20 point table reader at every required word -/

def Actions (S : Fin b → Fin n) (H : Fin n → Prop) (T : FinGroup m)
    (W : Fin q → SignedWord b) (D₀ : Fin d → SignedWord b) (P₀ : Fin d → Fin m)
    (Y : Fin f → SignedWord b) (code : Fin m → Signature.Vec w)
    (ρ : Ω → Fin n → Fin m) (X : Ω → Model b k) (L s h : Nat) :=
  ∀ V : SignedWord b, V.length ≤ L →
  ∃ Z : Ω → View G S H T W V D₀ P₀, ∃ sep : CosetReader.Separates code,
    ∃ ys : ∀ x, (Z x).distinguishes Y,
      (∀ x, (Z x).d ≤ k^2) ∧ (∀ x, (Z x).label (Z x).origin = ρ x) ∧
      (∀ x, ImageOf (X x) S (Z x).A) ∧ Readable Z s h (tables Z sep ys)

def scanDepth (h k : Nat) := h+1+3+ceilLog (k^2)+ceilLog (k^2)

theorem tests (sub : FiniteSubgroup G H) (p : Actions (G:=G) S H T W D₀ P₀ Y code ρ X L s h) :
    Tests (observe S sub ρ) s (scanDepth h k) L X := by
  intro V len
  obtain ⟨Z,sep,ys,few,same,proj,read⟩ := p V len
  exact from_edges sub (DyadicCalendar.ceilLog_spec _).1 few same proj read

theorem Reader.mono (p : Reader E s h X xs M) (le : h ≤ j) : Reader E s j X xs M :=
  fun i => (p i).mono le

theorem scan_bound (big : 2 ≤ k) (h) : scanDepth h k ≤ h+ceilLog k*8 := by
  have le := (DyadicCalendar.ceilLog_spec (k^2)).2 _ (log_size (Nat.le_refl _))
  have four := Nat.le_mul_of_pos_left 4 (DyadicCalendar.ceilLog_positive big)
  change _ ≤ h+ceilLog k*(4+2+2)
  rw [scanDepth,Nat.mul_add,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left four _) le) le

end

section
variable {Ω : Type}
variable {E : Observation Ω b} {Q R : Ω → Prop}
open Affine (gp)
open Earlier (Values Order)
variable {F₀ : Fin N → Model b k} {δ : Ω → Fin N} {X : Ω → Model b k} {xs : List (PositiveWord b)}
  {g : PositiveWord b}
open EdgeRead (View Readable tables)
variable {W : Fin q → SignedWord b} {D₀ : Fin d → SignedWord b} {P₀ : Fin d → Fin m}
  {Y : Fin f → SignedWord b} {code : Fin m → Signature.Vec w} {ρ : Ω → Fin n → Fin m}

/-! ## Lemma 7.21. Reading the order attribute at a single coordinate -/

def budget (k c u : Nat) := 2^(exponent c u*(ceilLog k)^2)
def height (k c a h : Nat) := h+ceilLog k*(8+depthExp c a)

variable {X₀ : Fin N → Model b k} {ρ₀ : Fin N → Fin n → Fin m}

/-- One response bit for each candidate, with no hypothesis on the
number of assignments. An out-of-range value has no successful bit. -/
theorem read (input : Series.ProductInput) (big : 2 ≤ k) (alphabet : b ≤ k^c)
    (size : xs.length ≤ k^a) (len : ∀ g ∈ xs, g.length ≤ 2^(u*(ceilLog k)^2))
    (sub : FiniteSubgroup G H)
    (actions : Actions (G:=G) S H T W D₀ P₀ Y code ρ₀ X₀ (budget k c u) s h) :
    Reader (observe S sub ρ₀) s (height k c a h) X₀ xs (k^10) := by
  have p := tests sub actions
  have small := scaled big alphabet (Nat.le_refl (2^(u*(ceilLog k)^2)))
  have get : Tests (observe S sub ρ₀) s (scanDepth h k)
      (cost k c (tableBits b k) (2^(u*(ceilLog k)^2)) (k^10)) X₀ :=
    fun v le => p v (Nat.le_trans le small)
  have out := finite_reader input big alphabet (log_size (width_bound big alphabet)) get
    (log_size size) len (log_size (Nat.le_refl (k^10)))
  apply out.mono
  rw [height,Nat.mul_add,← Nat.add_assoc]
  exact Nat.le_trans (depth_bound big _ _ _) (Nat.add_le_add_right (scan_bound big h) _)

end

end SWP.OrderAttr
