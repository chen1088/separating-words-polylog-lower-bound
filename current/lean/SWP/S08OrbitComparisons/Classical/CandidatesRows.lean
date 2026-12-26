import SWP.S03GroupWords.SimpleGroups.PairCounting
import SWP.S03GroupWords.Classical.MatrixReader

/-! # Scaling a matrix and its inverse by reciprocal factors -/

namespace SWP.Candidates
open SWP.PositiveWalk
open SWP.Pairing (Mat total total_one total_congr)
open SWP.Rank (mm)
open SWP.MatrixReader (Plan Same Inverse Instance Data First FieldAlphabet)
open SWP.CosetReader (Wire Value Lookup Signal level)
variable {a b d e f h k l m p q r s t u v w : Nat} {R E : Type} [Field R] {A B C D : Mat R r}
  {X Y : Fin a → Mat R r} {c z : R} {j i : Fin r} {P : ∀ j, Plan X j}

def scale (c : R) (A : Mat R r) : Mat R r := fun i j => c * A i j

theorem times_swap (a b c d : R) : a*b*(c*d) = a*c*(b*d) := by
  rw [mul_assoc,← mul_assoc b,mul_comm b c,mul_assoc,mul_assoc]

theorem cancel_scale {x y : R} (e : x*y = 1)
    (f : Same A (scale x C)) (g : Same B (scale y D)) :
    Same (mm A B) (mm C D) := by
  intro i j
  apply total_congr
  intro t
  change A i t * B t j = C i t * D t j
  rw [f,g,scale,scale,times_swap,e,one_mul]

theorem reciprocal (inv : Inverse C D) (ne : c ≠ 0)
    (f : Same A (scale c C)) (g : Same B (scale c⁻¹ D)) : Inverse A B :=
  ⟨(cancel_scale (inv_mul_cancel₀ ne) g f).trans inv.left,(cancel_scale (mul_inv_cancel₀ ne) f g).trans inv.right⟩

theorem inverse_cancel {x y z : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y)⁻¹ * (z*y) = x⁻¹*z := by
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  rw [← mul_assoc,mul_inv_cancel₀ (mul_ne_zero hx hy),one_mul,times_swap,mul_inv_cancel₀ hx,one_mul,mul_comm]

section
variable [DecidableEq R] (P : ∀ j, Plan X j) (base : Fin r)

/-! ## One shared pivot recovers both the matrix and its inverse -/

def forward (Y : Fin a → Mat R r) (c : R) : Mat R r :=
  scale c ((P base).result Y)

def rowAt (Y : Fin a → Mat R r) (c : R) (i j l : Fin r) :=
  (forward P base Y c i base)⁻¹ * (P j).images Y base i l

def backward (Y : Fin a → Mat R r) (c : R) : Mat R r :=
  fun j l => total (fun i => if First ((P base).pivot Y) i then rowAt P base Y c i j l else 0)

theorem select (h : First ((P base).pivot Y) i) (c : R) (j l) :
    backward P base Y c j l = rowAt P base Y c i j l := by
  rw [backward,total_one i,ite_eq_left h]
  exact fun u ne => ite_eq_right (fun h' => ne (h'.unique h))

omit [DecidableEq R] in
theorem nonzero (p : Data A B X Y) (inv : Inverse A B) (h : First ((P base).pivot Y) i) :
    B base i ≠ 0 ∧ A i base ≠ 0 := by
  have e := (P base).entry p inv base i i
  constructor
  · intro no; apply h.1; rw [e,no,zero_mul]
  intro no; apply h.1; rw [e,no,mul_zero]

theorem forward_eq (p : Data A B X Y) (inv : Inverse A B)
    (h : First ((P base).pivot Y) i) (c) :
    Same (forward P base Y c) (scale (c*B base i) A) := by
  intro j l
  rw [forward,scale,scale,(P base).select h,(P base).entry p inv,mul_assoc]

theorem backward_eq (p : Data A B X Y) (inv : Inverse A B)
    (h : First ((P base).pivot Y) i) (nc : c ≠ 0) :
    Same (backward P base Y c) (scale (c*B base i)⁻¹ B) := by
  obtain ⟨nb,na⟩ := nonzero P base p inv h
  intro j l
  rw [select P base h,rowAt,forward_eq P base p inv h,(P j).entry p inv,scale,scale]
  exact inverse_cancel (mul_ne_zero nc nb) na

theorem correct (p : Data A B X Y) (inv : Inverse A B) :
    ∃ s : R, s ≠ 0 ∧ ∀ c : R, c ≠ 0 →
      Same (forward P base Y c) (scale (c*s) A) ∧
      Same (backward P base Y c) (scale (c*s)⁻¹ B) ∧
      Inverse (forward P base Y c) (backward P base Y c) := by
  obtain ⟨i,h⟩ := (P base).exists_pivot p inv
  have ne := (nonzero P base p inv h).1
  refine ⟨B base i,ne,?_⟩
  intro c nc
  have f := forward_eq P base p inv h c
  have g := backward_eq P base p inv h nc
  exact ⟨f,g,reciprocal inv (mul_ne_zero nc ne) f g⟩

end

section

/-! ## Basis equations for the full linear and isometry groups -/

set_option genInjectivity false in
/-- Each test compares two columns using a double sum of table entries.
The two tests can differ, so the polar form and the quadratic values
are available together in characteristic two. -/
structure Equation (R : Type) (r : Nat) where
  term : Fin r → Fin r → Fin r → Fin r → R → R → R
  target : Mat R r

def evaluate (D : Equation R r) (A : Mat R r) (i j : Fin r) :=
  total (fun s => total (fun t => D.term i j s t (A s i) (A t j)))

def Satisfies (D : Equation R r) (A : Mat R r) :=
  ∀ i j, evaluate D A i j = D.target i j

theorem evaluate_congr (D : Equation R r) (h : Same A B) (i j) :
    evaluate D A i j = evaluate D B i j := by
  apply total_congr
  intro s
  apply total_congr
  intro t
  rw [h,h]

def noTest (R : Type) [Field R] (r : Nat) : Equation R r :=
  ⟨fun _ _ _ _ _ _ => 0,fun _ _ => 0⟩

def pairing (σ : R → R) (G : Mat R r) : Equation R r :=
  ⟨fun _ _ s t x y => σ x * G s t * y,G⟩

/-- Q is any coefficient matrix writing the quadratic form as xᵀ Q x. -/
def quadratic (Q : Mat R r) : Equation R r :=
  ⟨fun i j s t x y => if i = j then x * Q s t * y else 0,
    fun i j => if i = j then Q i i else 0⟩

abbrev Tests (R : Type) (r : Nat) := Equation R r × Equation R r

def Member (J : Tests R r) (A : Mat R r) := Satisfies J.1 A ∧ Satisfies J.2 A

theorem no_test (A : Mat R r) : Satisfies (noTest R r) A := by
  intro i j
  apply Eq.trans _ (Pairing.total_zero (d:=r))
  exact total_congr (fun s => Pairing.total_zero)

theorem diagonal (Q A : Mat R r) : Satisfies (quadratic Q) A ↔
    ∀ i, total (fun s => total (fun t => A s i * Q s t * A t i)) = Q i i := by
  constructor
  · intro sat i
    have e := sat i i
    dsimp only [evaluate,quadratic] at e
    rw [ite_eq_left rfl] at e
    apply Eq.trans _ e
    exact total_congr (fun _ => total_congr (fun _ => (ite_eq_left rfl).symm))
  intro z i j
  dsimp only [evaluate,quadratic]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Eq.trans _ (z i)
    exact total_congr (fun _ => total_congr (fun _ => ite_eq_left rfl))
  rw [ite_eq_right h]
  apply Eq.trans _ (Pairing.total_zero (d:=r))
  apply total_congr
  intro s
  apply Eq.trans _ (Pairing.total_zero (d:=r))
  exact total_congr (fun _ => ite_eq_right h)

variable {J : Tests R r}

theorem respect (h : Same A B) (p : Member J B) : Member J A :=
  ⟨fun i j => (evaluate_congr _ h i j).trans (p.1 _ _),
    fun i j => (evaluate_congr _ h i j).trans (p.2 _ _)⟩

end

section
variable [DecidableEq R] (P : ∀ j, Plan X j) (base : Fin r)
variable {J : Tests R r}

/-! ## Every permitted scalar multiple occurs and every retained candidate is exact -/

def Keep (J : Tests R r) (Y : Fin a → Mat R r) (c : R) :=
  c ≠ 0 ∧ Member J (forward P base Y c)

def Solution (J : Tests R r) (g back A B : Mat R r) :=
  Member J A ∧ Inverse A B ∧ ∃ x : R, x ≠ 0 ∧
    Same A (scale x g) ∧ Same B (scale x⁻¹ back)

theorem sound (p : Data A B X Y) (inv : Inverse A B) (h : Keep P base J Y c) :
    Solution J A B (forward P base Y c) (backward P base Y c) := by
  obtain ⟨s,ne,q⟩ := correct P base p inv
  obtain ⟨f,g,i⟩ := q c h.1
  exact ⟨h.2,i,c*s,mul_ne_zero h.1 ne,f,g⟩

theorem complete (p : Data A B X Y) (inv : Inverse A B) (nz : z ≠ 0)
    (h : Member J (scale z A)) :
    ∃ c, Keep P base J Y c ∧ Same (forward P base Y c) (scale z A) ∧
      Same (backward P base Y c) (scale z⁻¹ B) := by
  obtain ⟨s,ne,q⟩ := correct P base p inv
  have e : z*s⁻¹*s = z := by rw [mul_assoc,inv_mul_cancel₀ ne,mul_one]
  have nc : z*s⁻¹ ≠ 0 := fun no => nz (e.symm.trans ((congrArg (·*s) no).trans (zero_mul _)))
  obtain ⟨f,g,_⟩ := q _ nc
  rw [e] at f g
  exact ⟨_,⟨nc,respect f h⟩,f,g⟩

theorem original (p : Data A B X Y) (inv : Inverse A B) (h : Member J A) :
    ∃ c, Keep P base J Y c ∧ Same (forward P base Y c) A ∧ Same (backward P base Y c) B := by
  have identity (M : Mat R r) : Same (scale 1 M) M := fun _ _ => one_mul _
  have one : (1:R) ≠ 0 := Ne.symm zero_ne_one
  have eq : (1:R)⁻¹ = 1 := (one_mul _).symm.trans (mul_inv_cancel₀ one)
  obtain ⟨c,hc,f,g⟩ := complete P base p inv one (respect (identity A) h)
  rw [eq] at g
  exact ⟨c,hc,f.trans (identity A),g.trans (identity B)⟩

end

section
open SWP.MatrixReader (firstDepth selectDepth imageDepth first_wire cost)
variable {Ω ι : Type} {I : Ω → ι → Bool} {W : Ω → Fin a → Mat R r} {F : Ω → Mat R r}
  {J : Tests R r}
variable [DecidableEq R]

/-! ## Parallel Boolean tests for both basis equations -/

def checkDepth (h k u : Nat) := h+level k+u*level k+u*level k+u+u

theorem equation_wire (K : FieldAlphabet R k) (fit : r ≤ 2^u) (D : Equation R r)
    (read : Signal I h F) :
    Wire I (checkDepth h k u) (fun x => Satisfies D (F x)) := by
  apply CosetReader.all fit
  intro i
  apply CosetReader.all fit
  intro j
  let p := fun x s t => D.term i j s t (F x s i) (F x t j)
  have get (s t) : Value I (h+level k) (fun x => p x s t) :=
    K.gate (read s i) (read t j) (D.term i j s t)
  have sum (s) := K.total_gate (f:=fun x => p x s) (get s) fit
  exact (K.total_gate (f:=fun x s => total (p x s)) sum fit) (D.target i j)

theorem member_wire (K : FieldAlphabet R k) (fit : r ≤ 2^u) (J : Tests R r)
    (read : Signal I h F) :
    Wire I (checkDepth h k u+1) (fun x => Member J (F x)) :=
  (equation_wire K fit J.1 read).both (equation_wire K fit J.2 read)

theorem keep_wire (K : FieldAlphabet R k) (fit : r ≤ 2^u) (J : Tests R r) (base : Fin r) (c : R)
    (read : Signal I h (fun x => forward P base (W x) c)) :
    Wire I (checkDepth h k u+1+1) (fun x => Keep P base J (W x) c) :=
  (Wire.constant _ _ (c ≠ 0)).both (member_wire K fit J read)

/-! ## Parallel recovery of all rows from the same pivot -/

def rowDepth (h k u : Nat) := selectDepth (h+level k+1) u

theorem row_signal (K : FieldAlphabet R k) (fit : r ≤ 2^u) (base : Fin r) (c : R)
    (front : Signal I h (fun x => forward P base (W x) c))
    (images : ∀ j i, Signal I h (fun x => (P j).images (W x) i))
    (valid : ∀ x, ∃ i, First ((P base).pivot (W x)) i) :
    Signal I (rowDepth h k u) (fun x => backward P base (W x) c) := by
  have w (t) := first_wire (p:=fun x => (P base).pivot (W x)) fit
    (fun i => ((images base base i i 0).mono (Nat.le_add_right _ (level k))).neg) t
  have up : h+level k ≤ firstDepth (h+level k+1) u := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
  intro j l z
  have a (t) : Value I (h+level k) (fun x => rowAt P base (W x) c t j l) :=
    K.gate (front t base) (images j base t l) (fun x y => x⁻¹*y)
  apply (CosetReader.any fit (fun t => (w t).both ((a t z).mono up))).congr
  intro x
  constructor
  · rintro ⟨t,ok,e⟩
    exact (select P base ok c j l).trans e
  intro e
  obtain ⟨t,ok⟩ := valid x
  exact ⟨t,ok,(select P base ok c j l).symm.trans e⟩

theorem images_signal (K : FieldAlphabet R k) (fit : r ≤ 2^u) (pos : 0 < k)
    {bits : R → Fin k → Bool} (sep : CosetReader.Separates bits)
    (read : ∀ i j l t, Wire I h (fun x => bits (W x i j l) t = true))
    (P : ∀ j, Plan X j) (j i) :
    Signal I (cost h k u) (fun x => (P j).images (W x) i) := by
  have wires (i) : Signal I (h+1+k) (fun x => W x i) :=
    fun j l => CosetReader.from_bits sep (read i j l)
  have le : imageDepth (h+1+k) k u ≤ MatrixReader.bitDepth h k u := by
    unfold MatrixReader.bitDepth selectDepth firstDepth
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))))))
  exact fun l t => ((P j).compute K fit wires i l t).mono
    (Nat.le_trans le (MatrixReader.depth pos))

end

section
open SWP.MatrixReader (cost cost_add gate_bound)
open SWP.CosetReader (unit_cost)

/-! ## A uniform logarithmic depth bound for rows, entries and tests -/

def depth (h k u : Nat) := h+((u+1)*((u+1)*k))*46

theorem depths (pos : 0 < k) (h u : Nat) :
    cost h k u ≤ depth h k u ∧
    rowDepth (cost h k u) k u+1+k ≤ depth h k u ∧
    checkDepth (cost h k u) k u+1+1 ≤ depth h k u := by
  let X := (u+1)*((u+1)*k)
  have a : k ≤ (u+1)*k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have b : (u+1)*k ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have z := unit_cost (Nat.le_trans pos (Nat.le_trans a b))
  have t := unit_cost (Nat.le_trans a b)
  have s := unit_cost (Nat.le_trans (Nat.le_succ u)
    (Nat.le_mul_of_pos_right (u+1) (Nat.mul_pos (Nat.succ_pos u) pos)))
  have g := Nat.le_trans (gate_bound pos) (Nat.mul_le_mul_right 4 (Nat.le_trans a b))
  have m : u*level k ≤ X*4 := by
    have j := Nat.mul_le_mul (Nat.le_succ u)
      (Nat.le_trans (gate_bound pos) (Nat.mul_le_mul_right 4 a))
    rw [← Nat.mul_assoc] at j
    exact j
  have start : cost h k u ≤ h + X*30 := Nat.le_refl _
  have f := cost_add start g
  have row := cost_add (cost_add (cost_add (cost_add (cost_add (cost_add f z) z) s) z) z) s
  have ans := cost_add (cost_add row z) t
  have test := cost_add (cost_add (cost_add (cost_add (cost_add (cost_add f m) m) s) s) z) z
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide : 30 ≤ 46)) _,
    Nat.le_trans ans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide : 42 ≤ 46)) _),test⟩

end

section
open SWP.MatrixReader (firstDepth selectDepth imageDepth first_wire cost)
variable {Ω ι : Type} {I : Ω → ι → Bool} {W : Ω → Fin a → Mat R r} {F : Ω → Mat R r}
  {J : Tests R r}
variable [DecidableEq R]

/-! ## Reading valid scalar candidates from the bits of the conjugated probes -/

structure Circuit (I : Ω → ι → Bool) (P : ∀ j, Plan X j) (base : Fin r)
    (J : Tests R r) (W : Ω → Fin a → Mat R r) (d : Nat) : Prop where
  test : ∀ c, Wire I d (fun x => Keep P base J (W x) c)
  matrix : ∀ c i j, Lookup I d (fun x => forward P base (W x) c i j)
  inverse : ∀ c i j, Lookup I d (fun x => backward P base (W x) c i j)

theorem circuit (K : FieldAlphabet R k) (fit : r ≤ 2^u) (pos : 0 < k)
    {bits : R → Fin k → Bool} (sep : CosetReader.Separates bits)
    (read : ∀ i j l t, Wire I h (fun x => bits (W x i j l) t = true))
    (valid : ∀ x, ∃ g b, Inverse g b ∧ Data g b X (W x))
    (P : ∀ j, Plan X j) (base : Fin r) (J : Tests R r) :
    Circuit I P base J W (depth h k u) := by
  have front (c i j) : Lookup I (cost h k u) (fun x => forward P base (W x) c i j) :=
    ((P base).read K fit pos sep read valid i j).map (fun z => c * z)
  have sig (c) : Signal I (cost h k u) (fun x => forward P base (W x) c) :=
    fun i j => (front c i j).value
  have live (x) : ∃ i, First ((P base).pivot (W x)) i := by
    obtain ⟨g,b,inv,p⟩ := valid x
    exact (P base).exists_pivot p inv
  obtain ⟨a,b,c⟩ := depths pos h u
  refine ⟨fun z => (keep_wire K fit J base z (sig z)).mono c,
    fun z i j => (front z i j).mono a,?_⟩
  intro z i j
  have back := row_signal K fit base z (sig z) (images_signal K fit pos sep read P) live
  exact ((back i j).lookup (K.cover _) K.le).mono b

end

section
open SWP.Restriction (Commute HasEigen Irreducible)
variable [DecidableEq R]

/-! ## Parallel candidate recovery with a single encoding and compatible inverse rows -/

structure Exact (P : ∀ j, Plan X j) (base : Fin r) (J : Tests R r) (v : Instance X) : Prop where
  valid : ∀ c, Keep P base J v.Y c →
    Solution J v.g v.back (forward P base v.Y c) (backward P base v.Y c)
  all : ∀ z : R, z ≠ 0 → Member J (scale z v.g) →
    ∃ c, Keep P base J v.Y c ∧ Same (forward P base v.Y c) (scale z v.g) ∧
      Same (backward P base v.Y c) (scale z⁻¹ v.back)
  lift : Member J v.g → ∃ c, Keep P base J v.Y c ∧ Same (forward P base v.Y c) v.g ∧
    Same (backward P base v.Y c) v.back

theorem exact_list (P : ∀ j, Plan X j) (base : Fin r) (J : Tests R r) (v : Instance X) :
    Exact P base J v :=
  ⟨fun _ => sound P base v.data v.inverse,fun _ => complete P base v.data v.inverse,
    original P base v.data v.inverse⟩

variable [Field E] [DecidableEq E] {φ : R → E}

/-- Each field element is a label for a candidate, with a bit deciding
retention. One family of plans works for all test equations and inputs. -/
theorem recover {label : R → Fin q} (alpha : SimultaneousLinear.Alphabet R q label)
    (onto : ∀ i, ∃ z, label z = i) (width : q ≤ 2^k) (base : Fin r) (fit : r ≤ 2^u)
    (ext : SimultaneousLinear.Embedding φ)
    (irr : Irreducible (fun i => MatrixReader.cast φ (X i)) CosetWords.Whole)
    (ev : ∀ B, (∀ i, Restriction.Commute B (MatrixReader.cast φ (X i))) → HasEigen B) :
    ∃ bits : R → Fin k → Bool, CosetReader.Separates bits ∧
    ∃ P : ∀ j, Plan X j, ∀ J,
      Circuit (MatrixReader.raw X bits) P base J (fun z => z.Y) (depth 0 k u) ∧
      ∀ v, Exact P base J v := by
  obtain ⟨enum,he⟩ := CosetWords.finite_selection _ onto
  let K : FieldAlphabet R k := ⟨q,width,enum,fun z => ⟨label z,alpha.inj _ _ (he _)⟩⟩
  obtain ⟨bits,s⟩ := CosetReader.encoding alpha width
  obtain ⟨P,_⟩ := Extract.choose (X:=fun j => Plan X j) (fun _ _ => True) (fun j => by
    obtain ⟨p⟩ := MatrixReader.plan ext (MatrixReader.schur irr ev) j
    exact ⟨p,trivial⟩)
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl|p
    · exact (Nat.not_succ_le_self _ (Nat.le_trans alpha.two width)).elim
    exact p
  refine ⟨bits,s,P,fun J => ⟨?_,exact_list P base J⟩⟩
  exact circuit K fit hk s (W:=fun z : Instance X => z.Y)
    (fun i j l t => Wire.bit _ (i,j,l,t)) (fun z => ⟨_,_,z.inverse,z.data⟩) P base J

end

end SWP.Candidates
