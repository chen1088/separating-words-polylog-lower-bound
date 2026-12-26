import SWP.S08OrbitComparisons.Assembly.TempLabelsView

/-! # Recovering maps from adjacent observations on the named points -/

namespace SWP.TempLabels
open SWP.PositiveWalk SWP.Counting
open SWP.Boundary (Stops Known Visible)
open SWP.CosetReader (Wire Formula)
open SWP.OrbitPull (Node)
variable {a b c d e f h k l m n p q r s t u v C K L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {i j : Fin d} {g z : Fin n} {ι Ω : Type} {I : Ω → ι → Bool}
  {w : PositiveWord c}
variable {H₀ : Fin n → Prop} {A : FinGroup p} {P : FinGroup r} {ψ : Fin n → Fin p}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ} {D : Fin a → Fin o.d}
variable {F : Signals m d b a}
variable {X : Ω → World b c T Y z₀}

section

set_option genInjectivity false in
structure Visits (I : Ω → ι → Bool) (h k : Nat) (X : Ω → World b c T Y z₀)
    {w : PositiveWord c} (s : Stops w) : Prop where
  before : ∀ t, Visible I h (fun ω => (X ω).view (s.left t))
  after : ∀ t, Visible I h (fun ω => (X ω).view (s.left t ++ [s.label t]))
  cover : ∀ ω i l, (X ω).used i →
    ∃ t, s.label t = l ∧ ((X ω).view (s.left t)).point = i
  few : a ≤ 2^k
  short : w.length ≤ 2^k

variable {s₀ : Stops w}

theorem Inputs.visits (r : Inputs I h X w) (unit : Y x = T.one) (fit : b ≤ 2^k)
    (few : a ≤ 2^k) (short : w.length ≤ 2^k) (s : Stops w)
    (tour : Transport.Universal K w) (le : ∀ ω, (X ω).d ≤ K) (go : ∀ ω, (X ω).reaches) :
    Visits I (visibility h k) k X s :=
  ⟨fun t => r.visible unit fit (left s t),fun t => r.visible unit fit (right s t),
   fun ω => (X ω).cover s tour (le ω) (go ω),few,short⟩

namespace Visits

theorem used (p : Visits I h k X s₀) (l : Fin c) (i) :
    Wire I (h+k) (fun ω => (X ω).used i) := by
  have v := CosetReader.any (F:=fun t ω => ((X ω).view (s₀.left t)).point = i)
    p.short (fun t => (p.before t).point i)
  apply v.congr
  intro ω
  constructor
  · rintro ⟨t,rfl⟩
    exact (X ω).real_visit _
  intro e
  obtain ⟨t,_,a⟩ := p.cover ω _ l e
  exact ⟨_,a⟩

def depth (h k : Nat) := Boundary.forward h k + 1

theorem miss (p : Visits I h k X s₀) (l : Fin c) (i) (P : Prop) [Decidable P] :
    Wire I (Boundary.forward h k) (fun ω => ¬ (X ω).used i ∧ P) := by
  have le : h+k+1+1 ≤ h+1+k+1+1+k := Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ _) _) _) _)
    (Nat.le_add_right _ _)
  exact (((p.used l i).neg.both (Wire.constant _ _ P)).mono le)

theorem decode (p : Visits I h k X s₀) (l) :
    Known I (depth h k) (fun ω => (X ω).table ((X ω).edge l)) := by
  have up : h ≤ h+1+k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  have start (t i) := ((p.before t).point i).mono up
  constructor
  · intro i j
    have bit := CosetReader.any (F:=fun t ω => s₀.label t = l ∧
        ((X ω).view (s₀.left t)).point = i ∧
        ((X ω).view (s₀.left t ++ [s₀.label t])).point = j) p.short
      (fun t => (Wire.constant I _ (s₀.label t = l)).both
        ((start t i).both (((p.after t).point j).mono up)))
    apply (bit.either (p.miss l i (i = j))).congr
    intro ω
    constructor
    · rintro (⟨t,rfl,rfl,rfl⟩ | ⟨e,rfl⟩)
      · exact ((X ω).step s₀ t).1.symm
      exact (dummy _ _ _ _ e).1
    intro eq
    rcases alternatives (X ω).chart (X ω).origin i with ⟨z,e⟩|v
    · obtain ⟨t,rfl,rfl⟩ := p.cover ω i l (((X ω).chart.same_number _ _).mpr ⟨_,e⟩)
      exact .inl ⟨_,rfl,rfl,((X ω).step _ _).1.trans eq⟩
    exact .inr ⟨v,(dummy _ _ _ _ v).1.symm.trans eq⟩
  intro i x y
  have same (t) := CosetReader.any (F:=fun z ω =>
      ((X ω).view (s₀.left t)).turn y = z ∧
      ((X ω).view (s₀.left t ++ [s₀.label t])).turn x = z)
    p.few (fun z => ((p.before t).turn y z).both ((p.after t).turn x z))
  have bit := CosetReader.any (F:=fun t ω => s₀.label t = l ∧
      ((X ω).view (s₀.left t)).point = i ∧
      ∃ z, ((X ω).view (s₀.left t)).turn y = z ∧
        ((X ω).view (s₀.left t ++ [s₀.label t])).turn x = z)
    p.short (fun t => (Wire.constant I _ (s₀.label t = l)).both ((start t i).both (same t)))
  apply (bit.either (p.miss l i (x = y))).congr
  intro ω
  constructor
  · rintro (⟨t,rfl,rfl,e⟩ | ⟨e,rfl⟩)
    · exact (((X ω).step s₀ t).turn _ _).mpr e
    exact (dummy _ _ _ _ e).2 x
  intro eq
  rcases alternatives (X ω).chart (X ω).origin i with ⟨z,e⟩|v
  · obtain ⟨t,rfl,rfl⟩ := p.cover ω i l (((X ω).chart.same_number _ _).mpr ⟨_,e⟩)
    exact .inl ⟨_,rfl,rfl,(((X ω).step s₀ t).turn _ _).mp eq⟩
  exact .inr ⟨v,((dummy _ _ _ _ v).2 x).symm.trans eq⟩

end Visits

end

section

/-! ## Forward and inverse tables for letters and headers -/

def tableDepth (h k) := Visits.depth h k + 1 + k + 1 + k + 1 + k

variable {s₀ : Stops w} {empty : Fin c}

theorem Visits.forward (p : Visits I h k X s₀)
    (base : ∀ ω, (X ω).letter empty = (X ω).G.one)
    (fit : b ≤ 2^k) (l) :
    Known I (tableDepth h k) (fun ω => (X ω).table ((X ω).letter l)) := by
  have inv := (p.decode empty).inverse (fun ω => (X ω).inverse _) fit
  have f := inv.compose ((p.decode l).mono
    (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))) fit p.few
  have eq (ω) : (X ω).G.mul ((X ω).G.inv ((X ω).edge empty)) ((X ω).edge l) =
      (X ω).letter l := TwoEnds.divide (base ω) _ true l
  exact f.same
    (fun ω i => by rw [(X ω).point_mul,eq])
    (fun ω i x => by rw [(X ω).turn_mul,eq])

theorem Visits.tables (p : Visits I h k X s₀)
    (base : ∀ ω, (X ω).letter empty = (X ω).G.one) (fit : b ≤ 2^k) (l) :
    Known I (tableDepth h k + 1 + k) (fun ω => (X ω).table ((X ω).letter l)) ∧
    Known I (tableDepth h k + 1 + k) (fun ω =>
      (X ω).table ((X ω).G.inv ((X ω).letter l))) := by
  have v := p.forward base fit l
  exact ⟨v.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),
    v.inverse (fun ω => (X ω).inverse _) fit⟩

end

section
open SWP.CosetWords (inverse_length eval_append eval_inverse)
open SWP.LevelNames (bracket bracket_eval conjugator conjugator_eval)
open SWP.Mixed (Ore)
variable {S : Ω → Fin q → Fin m} {ok P₀ P₁ : Ω → Prop} {D₀ : Fin a → SignedWord q}
  {w₀ w₁ : SignedWord q} {U : Fin q → Fin m}

/-! ## Substituting signed expressions into a mixed reader -/

def atom (i : Fin q) : SignedWord q := [(i,true)]

theorem eval_atom (T : FinGroup m) (U : Fin q → Fin m) (i) :
    evalWord T U (atom i) = U i := CosetWords.eval_single _ _ _

def part (D : Fin a → SignedWord q) (v : SignedWord q) (e : Mixed.Letter a) :=
  let w := if e.2.1 then conjugator v (D e.1) else D e.1
  if e.2.2 then w else CosetWords.inverse w

def useReader (D : Fin a → SignedWord q) (v : SignedWord q) :
    Mixed.Word a → SignedWord q
  | [] => []
  | e::l => part D v e ++ useReader D v l

theorem part_eval (T : FinGroup m) (U : Fin q → Fin m)
    (D : Fin a → SignedWord q) (v : SignedWord q) (e) :
    evalWord T U (part D v e) =
    Mixed.readLetter T (fun i => evalWord T U (D i)) (evalWord T U v) e := by
  obtain ⟨j,b,t⟩ := e
  cases t <;> cases b <;> dsimp only [part,Mixed.readLetter]
  · exact eval_inverse _ _ _
  · exact (eval_inverse T U (conjugator v (D j))).trans (congrArg T.inv (conjugator_eval _ _ _ _))
  · rfl
  exact conjugator_eval _ _ _ _

theorem run (v : SignedWord q) (r : Mixed.Word a)
    (h : ∀ i, evalWord T U (D₀ i) = Y i) :
    evalWord T U (useReader D₀ v r) = Mixed.eval T Y (evalWord T U v) r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    rw [useReader,eval_append,part_eval,ih,Mixed.eval]
    unfold Mixed.readLetter
    dsimp only
    rw [h]

def fee (L M : Nat) := M+L+M

theorem price (h : ∀ i, (D₀ i).length ≤ L) (f : w₀.length ≤ M) (e) :
    (part D₀ w₀ e).length ≤ fee L M := by
  have n (i) : (conjugator w₀ (D₀ i)).length ≤ fee L M := by
    rw [conjugator,List.length_append,List.length_append,inverse_length]
    exact Nat.add_le_add (Nat.add_le_add f (h i)) f
  have m (i) : (D₀ i).length ≤ fee L M := Nat.le_trans (h i)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  obtain ⟨j,b,t⟩ := e
  cases t <;> cases b <;> dsimp only [part]
  · exact Nat.le_trans (Nat.le_of_eq (inverse_length (D₀ j))) (m j)
  · exact Nat.le_trans (Nat.le_of_eq (inverse_length (conjugator w₀ (D₀ j)))) (n j)
  · exact m _
  exact n _

theorem cost (h : ∀ i, (D₀ i).length ≤ L) (f : w₀.length ≤ M) {r : Mixed.Word a}
    (e : r.length ≤ C) : (useReader D₀ w₀ r).length ≤ C*fee L M := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ e)
  clear e
  induction r with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.zero_le _
  | cons i r ih =>
    rw [useReader,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (price h f i)

theorem blank (T : FinGroup m) (x : Fin m) (r : Mixed.Word a) :
    Mixed.eval T (fun _ => T.one) x r = T.one := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [Mixed.eval,ih,T.mul_one]
    unfold Mixed.readLetter
    rw [conjugate_identity]
    obtain ⟨j,b,t⟩ := i
    cases t <;> cases b
    · exact inv_one _
    · exact inv_one _
    · rfl
    rfl

/-! ## Gates with correctness required only on a specified set of inputs -/

theorem bracket_cost (a : w₀.length ≤ L) (b : w₁.length ≤ L) :
    (bracket w₀ w₁).length ≤ 4*L := by
  rw [bracket,conjugator,List.length_append,List.length_append,
    List.length_append,inverse_length,inverse_length]
  have eq : 4*L = L+L+L+L := by rw [Nat.succ_mul 3,Nat.succ_mul 2,Nat.two_mul]
  rw [eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) a) b

def Constants (T : FinGroup m) (S : Ω → Fin q → Fin m) (ok : Ω → Prop) (u : Nat) :=
  ∀ z, ∃ v : SignedWord q, v.length ≤ u ∧ ∀ x, ok x → evalWord T (S x) v = z

def Mask (T : FinGroup m) (S : Ω → Fin q → Fin m) (ok : Ω → Prop) (u : Nat) (P : Ω → Prop) :=
  ∀ z, ∃ v : SignedWord q, v.length ≤ u ∧ ∀ x, ok x →
    (P x → evalWord T (S x) v = z) ∧ (¬P x → evalWord T (S x) v = T.one)

theorem Constants.mono (p : Constants T S ok u) (le : u ≤ v) : Constants T S ok v := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,Nat.le_trans b le,h⟩

theorem Mask.mono (p : Mask T S ok u P₀) (le : u ≤ v) : Mask T S ok v P₀ := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,Nat.le_trans b le,h⟩

theorem Mask.congr (p : Mask T S ok u P₀) (e : ∀ x, P₀ x ↔ P₁ x) : Mask T S ok u P₁ := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,b,fun x hx => ⟨fun d => (h x hx).1 ((e x).mpr d),
    fun no => (h x hx).2 (fun d => no ((e x).mp d))⟩⟩

theorem Constants.fixed (p : Constants T S ok u) (b : Bool) :
    Mask T S ok u (fun _ => b = true) := by
  intro z
  cases b with
  | false =>
    exact ⟨[],Nat.zero_le _,fun _ _ => ⟨fun e => (Bool.noConfusion e),fun _ => rfl⟩⟩
  | true =>
    obtain ⟨a,b,h⟩ := p z
    exact ⟨a,b,fun x hx => ⟨fun _ => h x hx,fun no => (no rfl).elim⟩⟩

theorem Mask.neg (p : Mask T S ok u P₀) (c : Constants T S ok u) (dec : ∀ x, P₀ x ∨ ¬P₀ x) :
    Mask T S ok (2*u) (fun x => ¬P₀ x) := by
  intro z
  obtain ⟨v,b,h⟩ := p z
  obtain ⟨w,a,f⟩ := c z
  refine ⟨w++CosetWords.inverse v,?_,?_⟩
  · rw [List.length_append,inverse_length,Nat.two_mul]
    exact Nat.add_le_add a b
  intro x hx
  rw [eval_append,eval_inverse,f x hx]
  constructor
  · intro no
    rw [(h x hx).2 no,inv_one,T.mul_one]
  intro nn
  rcases dec x with d|n
  · rw [(h x hx).1 d,T.mul_inv]
  exact (nn n).elim

theorem Mask.and (p : Mask T S ok u P₀) (q : Mask T S ok u P₁)
    (ore : Ore T) (dec : ∀ x, P₀ x ∨ ¬P₀ x) : Mask T S ok (4*u) (fun x => P₀ x ∧ P₁ x) := by
  intro z
  obtain ⟨i,j,rfl⟩ := ore z
  obtain ⟨v,b,h⟩ := p i
  obtain ⟨w,a,f⟩ := q j
  refine ⟨bracket v w,bracket_cost b a,?_⟩
  intro x hx
  rw [bracket_eval]
  constructor
  · intro e
    rw [(h x hx).1 e.1,(f x hx).1 e.2]
  intro no
  rcases dec x with e|e
  · rw [(f x hx).2 (fun z => no ⟨e,z⟩),Mixed.right_zero]
  rw [(h x hx).2 e,Mixed.left_zero]

end

section
open SWP.CosetWords (inverse_length eval_append eval_inverse)
open SWP.LevelNames (bracket bracket_eval conjugator conjugator_eval)
open SWP.Mixed (Ore)
variable {S : Ω → Fin q → Fin m} {ok P₀ P₁ : Ω → Prop} {D₀ : Fin a → SignedWord q}
  {w₀ w₁ : SignedWord q} {U : Fin q → Fin m}
open SWP.ClassicalReader (grow gate_step max_bounds truth)

/-! ## Evaluating arbitrary Boolean formulas on the chosen inputs -/

theorem Mask.or (p : Mask T S ok u P₀) (q : Mask T S ok u P₁)
    (ore : Ore T) (const : Constants T S ok u)
    (dec : ∀ x, P₀ x ∨ ¬P₀ x) (other : ∀ x, P₁ x ∨ ¬P₁ x) :
    Mask T S ok (16*u) (fun x => P₀ x ∨ P₁ x) := by
  have a (x) : ¬P₀ x ∨ ¬¬P₀ x := (dec x).elim (fun h => .inr (fun no => no h)) .inl
  have both := (p.neg const dec).and (q.neg const other) ore a
  have e (x) : (¬P₀ x ∧ ¬P₁ x) ∨ ¬(¬P₀ x ∧ ¬P₁ x) := by
    rcases dec x with d|d
    · exact .inr (fun p => p.1 d)
    rcases other x with t|t
    · exact .inr (fun p => p.2 t)
    exact .inl ⟨d,t⟩
  have le : u ≤ 4*(2*u) := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.le_mul_of_pos_left _ (by decide))
  have g := both.neg (const.mono le) e
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at g
  apply g.congr
  intro x
  constructor
  · intro h
    rcases dec x with t|t
    · exact .inl t
    rcases other x with k|k
    · exact .inr k
    exact (h ⟨t,k⟩).elim
  exact fun v no => v.elim no.1 no.2

def Raw (T : FinGroup m) (S : Ω → Fin q → Fin m) (ok : Ω → Prop) (I : Ω → ι → Bool) (u : Nat) :=
  ∀ i, Mask T S ok u (fun x => I x i = true)

theorem compile (raw : Raw T S ok I u) (ore : Ore T) (const : Constants T S ok u)
    (f : Formula ι) : Mask T S ok (16^f.depth*u) (fun x => f.eval (I x)) := by
  have lift (h) := const.mono (Nat.le_mul_of_pos_left u
    (Nat.pow_pos (n:=h) (by decide : 0 < 16)))
  induction f with
  | bit i =>
    rw [Formula.depth,Nat.pow_zero,Nat.one_mul]
    exact raw i
  | fixed b =>
    rw [Formula.depth,Nat.pow_zero,Nat.one_mul]
    exact const.fixed b
  | neg p ih =>
    rw [Formula.depth,gate_step]
    exact (ih.neg (lift _) (fun x => truth p (I x))).mono (Nat.mul_le_mul_right _ (by decide))
  | both p q a b =>
    rw [Formula.depth,gate_step]
    have h := a.mono (grow ((max_bounds _ q.depth).1) u)
    have z := b.mono (grow ((max_bounds p.depth _).2) u)
    exact (h.and z ore (fun x => truth p (I x))).mono (Nat.mul_le_mul_right _ (by decide))
  | either p q a b =>
    rw [Formula.depth,gate_step]
    have h := a.mono (grow ((max_bounds _ q.depth).1) u)
    have z := b.mono (grow ((max_bounds p.depth _).2) u)
    exact h.or z ore (lift _) (fun x => truth p (I x)) (fun x => truth q (I x))

theorem wire_gate (raw : Raw T S ok I u) (ore : Ore T) (const : Constants T S ok u)
    (wire : Wire I h P₀) : Mask T S ok (16^h*u) P₀ := by
  obtain ⟨f,b,e⟩ := wire
  exact ((compile raw ore const f).mono (grow b _)).congr e

end

end SWP.TempLabels
