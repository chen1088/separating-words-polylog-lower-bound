import SWP.S06FactorActions.Models.ClassicalReaderTest

/-! # Compiling every wire with explicit cost in terms of its depth -/

namespace SWP.ClassicalReader
open SWP.PositiveWalk
open SWP.Pairing (Mat)
open SWP.MatrixReader (Same)
open SWP.CosetReader (Wire Formula product)
open SWP.BlockReader (Rep)
variable {R : Type} [Field R] {a b c d e f h k l m n p q r s t u v w : Nat} {G : FinGroup n}
  {H : FinGroup d} {T : FinGroup m} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {X : Fin n → Mat R r}
  {J : Candidates.Tests R r}

section
open SWP.Mixed (eval Reader bracket bracket_eval Ore)
open SWP.SimultaneousLinear (conjugates)
variable {S : Fin a → Fin m} {D E : Fin m → Prop} {ι : Type} {I : Fin m → ι → Bool}

theorem Gate.or (p : Gate T S u D) (q : Gate T S u E)
    (ore : Ore T) (const : Constants T S u)
    (dec : ∀ x, D x ∨ ¬D x) (other : ∀ x, E x ∨ ¬E x) :
    Gate T S (16*u) (fun x => D x ∨ E x) := by
  have a (x) : ¬D x ∨ ¬¬D x := (dec x).elim (fun h => .inr (fun no => no h)) .inl
  have both := (p.neg const dec).and (q.neg const other) ore a
  have e (x) : (¬D x ∧ ¬E x) ∨ ¬(¬D x ∧ ¬E x) := by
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

def Raw (T : FinGroup m) (S : Fin a → Fin m) (I : Fin m → ι → Bool) (u : Nat) :=
  ∀ i, Gate T S u (fun x => I x i = true)

theorem grow (h : v ≤ w) (u) : 16^v*u ≤ 16^w*u :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem gate_step (h u) : 16^(h+1)*u = 16*(16^h*u) := by
  rw [Nat.pow_succ,Nat.mul_comm _ 16,Nat.mul_assoc]

theorem max_bounds (p q : Nat) : p ≤ max p q ∧ q ≤ max p q := by
  rw [Nat.max_def]
  by_cases h : p ≤ q
  · rw [ite_eq_left h]
    exact ⟨h,Nat.le_refl _⟩
  rw [ite_eq_right h]
  exact ⟨Nat.le_refl _,Nat.le_of_not_ge h⟩

theorem compile (raw : Raw T S I u) (ore : Ore T) (const : Constants T S u)
    (f : Formula ι) : Gate T S (16^f.depth*u) (fun x => f.eval (I x)) := by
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

theorem wire_gate (raw : Raw T S I u) (ore : Ore T) (const : Constants T S u)
    (wire : Wire I h D) : Gate T S (16^h*u) D := by
  obtain ⟨f,b,e⟩ := wire
  exact ((compile raw ore const f).mono (grow b _)).congr e

end

section
open SWP.Mixed (eval Reader bracket bracket_eval Ore)
open SWP.SimultaneousLinear (conjugates)
variable {S : Fin a → Fin m} {D E : Fin m → Prop} {ι : Type} {I : Fin m → ι → Bool}
variable {α : Type} {Y : Fin m → Fin b}

/-! ## Multiplexing an output table, including repeated names -/

def Computes (T : FinGroup m) (S : Fin a → Fin m) (u : Nat) (f : Fin m → Fin m) :=
  ∃ v : Mixed.Word a, v.length ≤ u ∧ ∀ x, eval T S x v = f x

theorem Computes.mono {f : Fin m → Fin m} (p : Computes T S u f) (e : u ≤ v) :
    Computes T S v f := by
  obtain ⟨w,k,h⟩ := p
  exact ⟨w,Nat.le_trans k e,h⟩

theorem exists_in (table : α → Fin b) (xs : List α) (v : Fin b) :
    (∃ i ∈ xs, v = table i) ∨ (∀ i ∈ xs, v ≠ table i) := by
  induction xs with
  | nil => exact .inr (fun _ e => nomatch e)
  | cons i xs ih =>
    by_cases f : v = table i
    · exact .inl ⟨i,.head _,f⟩
    rcases ih with ⟨j,h,g⟩|none
    · exact .inl ⟨j,.tail _ h,g⟩
    apply Or.inr
    intro j hj
    cases hj with
    | head => exact f
    | tail _ hj => exact none _ hj

theorem list_emit (table : α → Fin b) (xs : List α)
    (gates : ∀ i, Gate T S u (fun x => Y x = table i)) (out : Fin b → Fin m) :
    ∃ w : Mixed.Word a, w.length ≤ xs.length*u ∧ ∀ x,
      ((∃ i ∈ xs, Y x = table i) → eval T S x w = out (Y x)) ∧
      ((∀ i ∈ xs, Y x ≠ table i) → eval T S x w = T.one) := by
  induction xs generalizing out with
  | nil =>
    exact ⟨[],Nat.zero_le _,fun _ => ⟨fun ⟨_,e,_⟩ => (nomatch e),fun _ => rfl⟩⟩
  | cons i xs ih =>
    let tail := fun y => if y = table i then T.one else out y
    obtain ⟨w,l,h⟩ := ih tail
    obtain ⟨v,k,p⟩ := gates i (out (table i))
    refine ⟨v++w,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ u]
      exact Nat.add_le_add k l
    intro x
    rw [Mixed.append]
    constructor
    · rintro ⟨j,e,d⟩
      by_cases z : Y x = table i
      · have last : eval T S x w = T.one := by
          rcases exists_in table xs (Y x) with yes | no
          · exact ((h x).1 yes).trans (ite_eq_left z)
          exact (h x).2 no
        rw [(p x).1 z,last,T.mul_one,z]
      rw [(p x).2 z,T.one_mul]
      cases e with
      | head => exact (z d).elim
      | tail _ e => exact ((h x).1 ⟨_,e,d⟩).trans (ite_eq_right z)
    intro none
    rw [(p x).2 (none _ (.head _)),T.one_mul]
    exact (h x).2 (fun j e => none _ (.tail _ e))

theorem emit (table : Fin d → Fin b) (cover : ∀ x, ∃ i, table i = Y x)
    (gates : ∀ i, Gate T S u (fun x => Y x = table i)) (out : Fin b → Fin m) :
    Computes T S (d*u) (fun x => out (Y x)) := by
  obtain ⟨w,l,h⟩ := list_emit table (Catalog.points d) gates out
  rw [catalog_points_length] at l
  refine ⟨w,l,?_⟩
  intro x
  obtain ⟨i,e⟩ := cover x
  exact (h x).1 ⟨i,Catalog.point i,e.symm⟩

end

section
open SWP.Mixed (eval Reader bracket bracket_eval Ore)
open SWP.SimultaneousLinear (conjugates)
variable {S : Fin a → Fin m} {D E : Fin m → Prop} {ι : Type} {I : Fin m → ι → Bool}
variable {α : Type} {xs : List α} {F : Fin m → α → Fin m}

/-! ## A common signed word from the small alphabet of outputs -/

theorem join (p : ∀ i ∈ xs, Computes T S u (fun x => F x i)) :
    Computes T S (xs.length*u) (fun x => product T (F x) xs) := by
  induction xs with
  | nil => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨w,l,h⟩ := ih (fun j e => p j (.tail _ e))
    obtain ⟨v,k,e⟩ := p i (.head _)
    refine ⟨v++w,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ u]
      exact Nat.add_le_add k l
    intro x
    rw [Mixed.append,e,h]
    rfl

def price (r L h u : Nat) := r*(L*(16^h*u))

theorem Output.word (f : Output I h T xs F r l) (ore : Ore T)
    (raw : Raw T S I u) (const : Constants T S u) :
    ∃ v : Mixed.Word a, v.length ≤ price r l h u ∧ Reader T S v := by
  obtain ⟨d,b,t,c⟩ := f.cover
  have p (i) (hi : i ∈ xs) : Computes T S (l*(16^h*u)) (fun x => F x i) := by
    have gates (j) := wire_gate raw ore const ((f.read i hi).value (t j))
    exact (emit t (Y:=fun x => F x i) (fun x => c x i) gates id).mono (Nat.mul_le_mul_right _ b)
  obtain ⟨v,c,e⟩ := join p
  exact ⟨v,Nat.le_trans c (Nat.mul_le_mul_right _ f.count),fun x => (e x).trans (f.answer x)⟩

end

section
open SWP.Mixed (eval Reader bracket bracket_eval Ore)
open SWP.SimultaneousLinear (conjugates)
variable {S : Fin a → Fin m} {D E : Fin m → Prop} {ι : Type} {I : Fin m → ι → Bool}
variable {V U : Fin m → Fin m} {y z : Fin m}

/-! ## Compiling a bounded class product into the first probe list -/

def Width (T : FinGroup m) (w : Nat) :=
  ∀ x, x ≠ T.one → ∀ y, ∃ l : List (Fin m), l.length ≤ w ∧ conjugates T x l = y

def Contains (T : FinGroup m) (S : Fin a → Fin m) :=
  ∃ z, z ≠ T.one ∧ ∀ g, ∃ i, S i = conjugate T g z

def Stable (T : FinGroup m) (S : Fin a → Fin m) :=
  ∀ i g, ∃ j, S j = conjugate T g (S i)

theorem Computes.mul (p : Computes T S u V) (q : Computes T S v U) :
    Computes T S (u+v) (fun x => T.mul (V x) (U x)) := by
  obtain ⟨w,k,h⟩ := p
  obtain ⟨z,l,e⟩ := q
  refine ⟨w++z,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add k l
  intro x
  rw [Mixed.append,h,e]

theorem Computes.conj (p : Computes T S u V) (c : Constants T S w) (g : Fin m) :
    Computes T S (w+u+w) (fun x => conjugate T g (V x)) := by
  have a : Computes T S w (fun _ => g) := c g
  exact (a.mul p).mul (U:=fun _ => T.inv g) (c (T.inv g))

theorem Computes.observation (T : FinGroup m) (S : Fin a → Fin m) (i : Fin a) :
    Computes T S 1 (fun x => conjugate T x (S i)) :=
  ⟨[(i,true,true)],Nat.le_refl _,fun _ => T.mul_one _⟩

theorem first_list (h : ∀ g, ∃ i, S i = conjugate T g z) (xs : List (Fin m)) :
    Computes T S xs.length (fun _ => conjugates T z xs) := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ => rfl⟩
  | cons y ys ih =>
    obtain ⟨i,e⟩ := h y
    have p : Computes T S 1 (fun _ => conjugate T y z) :=
      ⟨[(i,false,true)],Nat.le_refl _,fun _ => (T.mul_one (S i)).trans e⟩
    rw [List.length_cons,Nat.add_comm]
    exact p.mul ih

theorem constants (h : Contains T S) (cls : Width T w) : Constants T S w := by
  obtain ⟨z,ne,e⟩ := h
  intro y
  obtain ⟨l,len,rfl⟩ := cls z ne y
  exact (first_list e l).mono len

/-! ## A test of two observation fibres by class products -/

theorem class_word (p : Computes T S u V) (c : Constants T S w) (xs : List (Fin m)) :
    Computes T S (xs.length*(w+u+w)) (fun x => conjugates T (V x) xs) := by
  induction xs with
  | nil => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | cons y ys ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (p.conj c y).mul ih

theorem class_one (T : FinGroup m) (xs : List (Fin m)) :
    conjugates T T.one xs = T.one := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [conjugates,conjugate_identity,T.one_mul,ih]

def leafCost (w : Nat) := w+w*(w+(1+w)+w)

def Separate (T : FinGroup m) (S : Fin a → Fin m) (V : Fin m → Fin m) (u : Nat) :=
  ∀ y z, y ≠ z → ∀ t, ∃ v : Mixed.Word a, v.length ≤ u ∧
    (∀ x, V x = y → eval T S x v = t) ∧ (∀ x, V x = z → eval T S x v = T.one)

theorem separate (p : Computes T S 1 V) (c : Constants T S w) (cls : Width T w) :
    Separate T S V (leafCost w) := by
  intro y z ne t
  obtain ⟨l,b,h⟩ := cls _ (fun e => ne ((SimpleQuotients.ratio_one T y z).mp e)) t
  have cv := p.mul (U:=fun _ => T.inv z) (v:=w) (c (T.inv z))
  obtain ⟨v,cost,e⟩ := class_word cv c l
  refine ⟨v,Nat.le_trans cost (Nat.le_trans (Nat.mul_le_mul_right _ b)
    (Nat.le_add_left _ _)),?_,?_⟩
  · intro x g
    rw [e]
    change conjugates T (T.mul (V x) (T.inv z)) l = t
    rw [g,h]
  intro x g
  rw [e]
  change conjugates T (T.mul (V x) (T.inv z)) l = T.one
  rw [g,T.mul_inv,class_one]

/-! ## Balanced tests for one value of a probe -/

theorem isolate (ore : Ore T) (sep : Separate T S V u) (c : Constants T S u)
    (xs : List (Fin a)) (fit : xs.length ≤ 2^t) (y z : Fin m) :
    ∃ w : Mixed.Word a, w.length ≤ 4^t*u ∧ (∀ x, V x = y → eval T S x w = z) ∧
      ∀ i ∈ xs, y ≠ S i → ∀ x, V x = S i → eval T S x w = T.one := by
  induction t generalizing xs z with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    obtain ⟨w,len,e⟩ := c z
    cases xs with
    | nil => exact ⟨w,len,fun x _ => e x,fun _ h => nomatch h⟩
    | cons i ys =>
      cases ys with
      | cons v vs => exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) fit).elim
      | nil =>
        by_cases eq : y = S i
        · refine ⟨w,len,fun x _ => e x,?_⟩
          rintro j hj ne
          cases hj with
          | head => exact (ne eq).elim
          | tail _ h => nomatch h
        obtain ⟨v,lv,hx,hy⟩ := sep y (S i) eq z
        refine ⟨v,lv,hx,?_⟩
        intro j hj _
        cases hj with
        | head => exact hy
        | tail _ h => nomatch h
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,ly,lz⟩ := Signature.halve xs fit
    obtain ⟨r,s,rfl⟩ := ore z
    obtain ⟨w,lw,hx,hy⟩ := ih ys ly r
    obtain ⟨v,lv,kx,kz⟩ := ih zs lz s
    refine ⟨bracket w v,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm (4^t),Nat.mul_assoc]
      exact Mixed.bracket_cost lw lv
    · intro x e
      rw [bracket_eval,hx x e,kx x e]
    intro i hi ne x e
    rw [bracket_eval]
    rcases List.mem_append.mp hi with h|h
    · rw [hy i h ne x e,Mixed.left_zero]
    rw [kz i h ne x e,Mixed.right_zero]

theorem observation_gate (ore : Ore T) (p : Computes T S 1 V) (c : Constants T S w)
    (cls : Width T w) (cover : ∀ x, ∃ i, S i = V x) (fit : a ≤ 2^t) (y : Fin m) :
    Gate T S (4^t*leafCost w) (fun x => V x = y) := by
  intro z
  have bound : (Catalog.points a).length ≤ 2^t := by rw [catalog_points_length]; exact fit
  obtain ⟨v,l,h,k⟩ := isolate ore (separate p c cls) (c.mono (Nat.le_add_right _ _)) _ bound y z
  refine ⟨v,l,fun x => ⟨h x,?_⟩⟩
  intro no
  obtain ⟨i,e⟩ := cover x
  exact k i (Catalog.point i) (fun g => no (e.symm.trans g.symm)) x e.symm

/-! ## Reading an arbitrary bit determined by a conjugated probe -/

theorem factor_bit (f : Fin m → Bool) (constant : ∀ x y, V x = V y → f x = f y) :
    ∃ g : Fin m → Bool, ∀ x, g (V x) = f x := by
  have h (i : Fin m) : ∃ b : Bool, ∀ x, V x = i → b = f x := by
    rcases Counting.casesOf (fun x => V x = i) with ⟨x,e⟩|none
    · exact ⟨f x,fun y h => constant x y (e.trans h.symm)⟩
    exact ⟨false,fun x h => (none x h).elim⟩
  obtain ⟨g,e⟩ := CosetWords.finite_selection (fun i b => ∀ x, V x = i → b = f x) h
  exact ⟨g,fun x => e _ x rfl⟩

def rawCost (a t w : Nat) := w + a*(4^t*leafCost w)

theorem bit_gate (ore : Ore T) (stable : Stable T S) (c : Constants T S w)
    (cls : Width T w) (fit : a ≤ 2^t) (i : Fin a) (f : Fin m → Bool)
    (constant : ∀ x y, conjugate T x (S i) = conjugate T y (S i) → f x = f y) :
    Gate T S (rawCost a t w) (fun x => f x = true) := by
  let V := fun x => conjugate T x (S i)
  obtain ⟨g,e⟩ := factor_bit (V:=V) f constant
  have p := observation_gate ore (Computes.observation T S i) c cls (stable i) fit
  intro z
  obtain ⟨v,b,h⟩ := emit S (Y:=V) (stable i) (fun j => p (S j))
    (fun y => if g y = true then z else T.one)
  refine ⟨v,Nat.le_trans b (Nat.le_add_left _ _),?_⟩
  intro x
  have hx : eval T S x v = (if g (V x) = true then z else T.one) := h x
  rw [hx,e]
  exact ⟨fun yes => ite_eq_left yes,fun no => ite_eq_right no⟩

end

section
open SWP.MatrixReader (Inverse raw)
open SWP.Candidates (Member Unipotent)
open SWP.Restriction (IsScalar)
variable {E : Type} [Field E] {S : Fin a → Fin m} {σ : Fin m → Fin n}

/-! ## Projective group data and representatives that lift the probes -/

/-- Here G models the group of matrices J in the manuscript, ker π is K,
and ρ on K gives the projective image. The finite form tests J are on
matrices. The only lifts required in advance are existence statements. -/
structure Model (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d)
    (T : FinGroup m) (ρ : Fin n → Fin m) (X : Fin n → Mat R r)
    (J : Candidates.Tests R r) (S : Fin a → Fin m) (q : Nat) : Prop where
  group : Quotient G H π T ρ X q
  simple : SimpleQuotients.NonabelianSimple T
  surj : ∀ x, ∃ g, π g = H.one ∧ ρ g = x
  center : ∀ z, π z = H.one → ρ z = T.one → IsScalar (X z)
  member : ∀ z, π z = H.one → Member J (X z)
  full : ∀ A C, Member J A → Inverse A C → ∃ g, Same (X g) A ∧ Same (X (G.inv g)) C
  contains : Contains T S
  stable : Stable T S
  lifts : ∀ i, ∃ g, π g = H.one ∧ ρ g = S i ∧ Unipotent (X g)

structure SectionData (H : FinGroup d) (π : Fin n → Fin d) (ρ : Fin n → Fin m)
    (X : Fin n → Mat R r) (S : Fin a → Fin m) (σ : Fin m → Fin n) : Prop where
  mem : ∀ x, π (σ x) = H.one
  proj : ∀ x, ρ (σ x) = x
  unip : ∀ i, Unipotent (X (σ (S i)))

theorem Model.sectionData (M : Model G H π T ρ X J S q) :
    ∃ σ, SectionData H π ρ X S σ := by
  let P := fun x g => π g = H.one ∧ ρ g = x ∧ (∀ i, S i = x → Unipotent (X g))
  have ex (x) : ∃ g, P x g := by
    rcases Counting.casesOf (fun i => S i = x) with ⟨i,e⟩|none
    · obtain ⟨g,h,p,u⟩ := M.lifts i
      exact ⟨g,h,p.trans e,fun _ _ => u⟩
    obtain ⟨g,h,p⟩ := M.surj x
    exact ⟨g,h,p,fun i z => (none i z).elim⟩
  obtain ⟨σ,ok⟩ := CosetWords.finite_selection P ex
  exact ⟨σ,fun x => (ok x).1,fun x => (ok x).2.1,fun i => (ok _).2.2 i rfl⟩

theorem inverse (D : Rep G X) (g) : Inverse (X g) (X (G.inv g)) := by
  constructor
  · apply (D.mul _ _).symm.trans
    rw [G.inv_mul]
    exact D.one
  apply (D.mul _ _).symm.trans
  rw [G.mul_inv]
  exact D.one

end

end SWP.ClassicalReader
