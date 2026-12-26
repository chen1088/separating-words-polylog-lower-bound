import SWP.S08OrbitComparisons.Classical.BlockReader
import SWP.S03GroupWords.SimpleGroups.Mixed

/-! # Total Boolean tests and padding of invalid candidates -/

namespace SWP.ClassicalReader
open SWP.PositiveWalk
open SWP.Pairing (Mat)
open SWP.MatrixReader (Same FieldAlphabet First firstDepth selectDepth)
open SWP.CosetReader (Wire Value Lookup Formula product Input Separates)
open SWP.SimultaneousLinear (Alphabet)
open SWP.BlockReader (Rep Block Basis Position Read)
variable {R : Type} [Field R] {a b c d e f h k l m n p q r s t u v w : Nat} {G : FinGroup n}
  {H : FinGroup d} {T : FinGroup m} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {X : Fin n → Mat R r}
  {label : R → Fin q} {bits : R → Fin k → Bool} {J : Candidates.Tests R r} {B : Fin b → Block R r}
  {order : List (Fin b)}

section
variable {Ω ι α : Type} {I : Ω → ι → Bool}

theorem truth (v : Formula ι) (i : ι → Bool) : v.eval i ∨ ¬v.eval i := by
  induction v with
  | bit j => exact Decidable.em (i j = true)
  | fixed b => exact Decidable.em (b = true)
  | neg v ih =>
    rcases ih with h | h
    · exact .inr (fun a => a h)
    exact .inl h
  | both v w a b =>
    rcases a with p | p
    · rcases b with t | t
      · exact .inl ⟨p,t⟩
      exact .inr (fun h => t h.2)
    exact .inr (fun h => p h.1)
  | either v w a b =>
    rcases a with p | p
    · exact .inl (.inl p)
    rcases b with t | t
    · exact .inl (.inr t)
    exact .inr (fun h => h.elim p t)

theorem cases {P : Ω → Prop} (p : Wire I h P) (x) : P x ∨ ¬P x := by
  obtain ⟨v,_,e⟩ := p
  exact (truth v (I x)).imp (e x).mp (fun no h => no ((e x).mpr h))

theorem pad {P : Ω → Prop} {C F : Ω → α} {z : α} [DecidableEq α]
    (p : Wire I h P) (a : Lookup I h F) (yes : ∀ x, P x → C x = F x)
    (no : ∀ x, ¬P x → C x = z) : Value I (h+3) C := by
  intro y
  have u := (p.mono (Nat.le_succ h)).both ((a.value y).mono (Nat.le_succ h))
  have v := p.neg.both (Wire.constant I _ (z = y))
  apply (u.either v).congr
  intro x
  constructor
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · exact (yes x i).trans j
    exact (no x i).trans j
  intro e
  rcases cases p x with i|i
  · exact .inl ⟨i,(yes x i).symm.trans e⟩
  exact .inr ⟨i,(no x i).symm.trans e⟩

theorem least {P : Fin a → Prop} (dec : ∀ i, P i ∨ ¬P i) (e : ∃ i, P i) :
    ∃ i, First P i := by
  obtain ⟨i,hi⟩ := e
  suffices aux : ∀ d, ∀ j : Fin a, j.val < d → P j → ∃ i, First P i from aux a i i.isLt hi
  intro d
  induction d with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ d ih =>
    intro t le h
    have sub (j : Fin a) : (j.val < t.val ∧ P j) ∨ ¬(j.val < t.val ∧ P j) := by
      by_cases p : j.val < t.val
      · exact (dec j).imp (fun e => ⟨p,e⟩) (fun no a => no a.2)
      exact .inr (fun e => p e.1)
    rcases Coord.finite_cases _ sub with ⟨j,p,q⟩|no
    · exact ih j (Nat.lt_of_lt_of_le p (Nat.le_of_lt_succ le)) q
    exact ⟨t,h,fun j p q => no j ⟨p,q⟩⟩

end

section
variable {Ω ι α : Type} {I : Ω → ι → Bool}
open SWP.Candidates (Keep Exact Circuit forward backward scale Member)
open SWP.MatrixReader (Plan Instance Inverse)
variable {Y : Fin a → Mat R r} {L : Fin m → Instance Y} {P : ∀ j, Plan Y j} {base : Fin r}

/-! ## Uniform comparison of candidates with a classical projection -/

structure Quotient (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d)
    (T : FinGroup m) (ρ : Fin n → Fin m) (X : Fin n → Mat R r) (q : Nat) : Prop where
  rep : Rep G X
  epi : SimpleQuotients.Epi G H π
  index : d ≤ 4*(q+1)
  hom : Section.Hom G (fun g => π g = H.one) T ρ
  scalar : ∀ g z c, π g = H.one → π z = H.one → c ≠ 0 →
    Same (X g) (scale c (X z)) → ρ g = ρ z

structure Lifts (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d)
    (T : FinGroup m) (ρ : Fin n → Fin m) (X : Fin n → Mat R r)
    (J : Candidates.Tests R r) (L : Fin m → Instance Y) : Prop where
  tests : ∀ x, Member J (L x).g
  lifts : ∀ x, ∃ g, π g = H.one ∧ ρ g = x ∧ Same (X g) (L x).g
  full : ∀ A C, Member J A → Inverse A C → ∃ g, Same (X g) A ∧ Same (X (G.inv g)) C

theorem match_scale {A C E : Mat R r} {c : R} (p : Same A (scale c C)) (q : Same E C) :
    Same A (scale c E) := fun i j => (p i j).trans (congrArg (c * ·) (q i j).symm)

variable [DecidableEq R]

def Fits (G : FinGroup n) (X : Fin n → Mat R r) (P : ∀ j, Plan Y j) (base : Fin r)
    (J : Candidates.Tests R r) (v : Instance Y) (c : R) (z : Fin n) :=
  (Keep P base J v.Y c → Same (X z) (forward P base v.Y c) ∧
    Same (X (G.inv z)) (backward P base v.Y c)) ∧
  (¬Keep P base J v.Y c → z = G.one)

theorem fit_all {I : Fin m → ι → Bool} (f : Lifts G H π T ρ X J L)
    (wire : Circuit I P base J (fun x => (L x).Y) h)
    (exactly : ∀ x, Exact P base J (L x)) (c x) :
    ∃ z, Fits G X P base J (L x) c z := by
  rcases cases (wire.test c) x with p|no
  · obtain ⟨a,b,_⟩ := (exactly x).valid c p
    obtain ⟨z,e⟩ := f.full _ _ a b
    exact ⟨z,fun _ => e,fun k => (k p).elim⟩
  exact ⟨G.one,fun p => (no p).elim,fun _ => rfl⟩

end

section
variable {ι : Type} {I : Fin m → ι → Bool}
open SWP.Candidates (Keep Exact Circuit forward backward scale Member)
open SWP.MatrixReader (Plan Instance Inverse)
variable {Y : Fin a → Mat R r} {L : Fin m → Instance Y} {P : ∀ j, Plan Y j} {base : Fin r}

/-! ## All retained options are correct and the original is available -/

structure Options (I : Fin m → ι → Bool) (h : Nat)
    (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d) (ρ : Fin n → Fin m)
    (X : Fin n → Mat R r) (Y : Fin q → Fin m → Fin n) (keep : Fin q → Fin m → Prop) : Prop where
  test : ∀ c, Wire I h (keep c)
  mat : ∀ c, Read I h X (Y c)
  inv : ∀ c, Read I h X (fun x => G.inv (Y c x))
  sound : ∀ c x, keep c x → π (Y c x) = H.one → ρ (Y c x) = x
  complete : ∀ x, ∃ c, keep c x ∧ π (Y c x) = H.one

variable [DecidableEq R]

theorem options (D : Quotient G H π T ρ X q) (f : Lifts G H π T ρ X J L)
    (wire : Circuit I P base J (fun x => (L x).Y) h)
    (exactly : ∀ x, Exact P base J (L x))
    {enum : Fin q → R} (all : ∀ z, ∃ c, enum c = z) :
    ∃ Y keep, Options (q:=q) I (h+3) G H π ρ X Y keep := by
  obtain ⟨Y,e⟩ := BlockReader.pairs
    (fun c x z => Fits G X P base J (L x) (enum c) z)
    (fun c x => fit_all f wire exactly (enum c) x)
  let keep := fun c x => Keep P base J (L x).Y (enum c)
  refine ⟨Y,keep,fun c => (wire.test (enum c)).mono (Nat.le_add_right _ _),?_,?_,?_,?_⟩
  · intro c i j
    apply pad (z:=X G.one i j) (wire.test (enum c)) (wire.matrix (enum c) i j)
    · exact fun x v => ((e c x).1 v).1 i j
    intro x v
    rw [(e c x).2 v]
  · intro c i j
    apply pad (z:=X (G.inv G.one) i j) (wire.test (enum c)) (wire.inverse (enum c) i j)
    · exact fun x v => ((e c x).1 v).2 i j
    intro x v
    exact congrArg (fun t => X (G.inv t) i j) ((e c x).2 v)
  · intro c x p t
    obtain ⟨z,b,a,m⟩ := f.lifts x
    obtain ⟨_,_,s,ne,w,_⟩ := (exactly x).valid (enum c) p
    exact (D.scalar _ _ s t b ne (match_scale (((e c x).1 p).1.trans w) m)).trans a
  intro x
  obtain ⟨u,b,m,_⟩ := (exactly x).lift (f.tests x)
  obtain ⟨i,rfl⟩ := all u
  obtain ⟨g,a,_,v⟩ := f.lifts x
  have eq := D.rep.faith ((((e i x).1 b).1.trans m).trans v.symm)
  exact ⟨i,b,(congrArg π eq).trans a⟩

end

section
variable {ι α : Type} {I : Fin m → ι → Bool} {Y : Fin q → Fin m → Fin n}
  {keep : Fin q → Fin m → Prop} {A : Fin n → α → Fin n} {xs : List α}

/-! ## Computing the final coset for all scalar candidates in parallel -/

theorem take_all (xs : List α) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

def works (H : FinGroup d) (π : Fin n → Fin d) (Y : Fin q → Fin m → Fin n)
    (keep : Fin q → Fin m → Prop) (x c) := keep c x ∧ π (Y c x) = H.one

def trial (h k r : Nat) := CosetReader.cost h 1 r k + 1

theorem trial_ge (h k r) : h ≤ trial h k r :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

theorem length_one (le : l ≤ r) : l ≤ 1*r := by rw [Nat.one_mul];exact le

variable [DecidableEq R]

theorem test (D : Quotient G H π T ρ X q)
    (o : Options I t G H π ρ X Y keep) (ok : t ≤ h)
    (circuit : ∀ c, Input I h X label bits (fun x => A (Y c x)))
    (hr : 0 < r) (fit : xs.length ≤ r) (correct : ∀ g, product G (A g) xs = g) (c) :
    Wire I (trial h k r) (fun x => works H π Y keep x c) := by
  have p := CosetReader.read (circuit c) D.epi D.index hr xs (length_one fit) xs.length
  have e (x) : π (product G (A (Y c x)) (xs.take xs.length)) = π (Y c x) := by
    rw [take_all,correct]
  have valid := (p.congr e).value H.one
  exact ((o.test c).mono (Nat.le_trans ok (Nat.le_add_right h _))).both valid

omit [Field R] [DecidableEq R] in
theorem select_index (o : Options I t G H π ρ X Y keep)
    (ok : ∀ c, Wire I h (fun x => works H π Y keep x c)) :
    ∃ f : Fin m → Fin q, ∀ x, First (works H π Y keep x) (f x) :=
  CosetWords.finite_selection (fun x c => First (works H π Y keep x) c) (fun x => least (P:=works H π Y keep x)
    (fun i => cases (ok i) x) (o.complete x))

end

section
variable {ι α : Type} {I : Fin m → ι → Bool} {Y : Fin q → Fin m → Fin n}
  {keep : Fin q → Fin m → Prop} {A : Fin n → α → Fin n} {xs : List α}

/-! ## Selecting a legal product before performing coset corrections -/

def pick (h k r : Nat) := selectDepth (trial h k r) k

theorem first_ge (h k) : h ≤ firstDepth h k :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))

theorem select_bit {Ω : Type} {J : Ω → ι → Bool} {p : Ω → Fin q → Prop}
    {f : Ω → Fin q} {z : Ω → Fin q → Prop} (le : q ≤ 2^k)
    (e : ∀ x, First (p x) (f x)) (ok : ∀ i, Wire J h (fun x => p x i))
    (v : ∀ i, Wire J h (fun x => z x i)) :
    Wire J (selectDepth h k) (fun x => z x (f x)) := by
  have u (i) := (MatrixReader.first_wire le ok i).both ((v i).mono (first_ge h k))
  apply (CosetReader.any le u).congr
  intro x
  constructor
  · rintro ⟨i,a,b⟩
    rw [← a.unique (e x)]
    exact b
  exact fun b => ⟨_,e x,b⟩

theorem chosen (t : Fin m) {f : Fin m → Fin q}
    (e : ∀ x, First (works H π Y keep x) (f x))
    (ok : ∀ c, Wire I (trial h k r) (fun x => works H π Y keep x c))
    (circuit : ∀ c, Input I h X label bits (fun x => A (Y c x))) :
    Input I (pick h k r) X label bits (fun x => A (Y (f x) x)) := by
  have a := circuit (f t)
  refine ⟨a.alpha,a.faith,fun x => (circuit (f x)).small x,a.width,a.sep,?_⟩
  intro i j l t
  exact select_bit (z:=fun x c => bits (X (A (Y c x) i) j l) t = true) a.width e ok
    (fun c => ((circuit c).read i j l t).mono (trial_ge h k r))

variable [DecidableEq R]

theorem select (D : Quotient G H π T ρ X q)
    (o : Options I t G H π ρ X Y keep) (ok : t ≤ h)
    (circuit : ∀ c, Input I h X label bits (fun x => A (Y c x)))
    (hr : 0 < r) (fit : xs.length ≤ r) (correct : ∀ g, product G (A g) xs = g) :
    ∃ F : Fin m → α → Fin n, Input I (pick h k r) X label bits F ∧
      (∀ x, π (product G (F x) xs) = H.one) ∧ ∀ x, ρ (product G (F x) xs) = x := by
  have yes := test D o ok circuit hr fit correct
  obtain ⟨f,first⟩ := select_index o yes
  refine ⟨fun x => A (Y (f x) x),chosen T.one first yes circuit,?_,?_⟩
  · intro x
    rw [correct]
    exact (first x).1.2
  intro x
  rw [correct]
  exact o.sound _ _ (first x).1.1 (first x).1.2

end

section
variable {ι α : Type} {I : Fin m → ι → Bool} {Y : Fin q → Fin m → Fin n}
  {keep : Fin q → Fin m → Prop} {A : Fin n → α → Fin n} {xs : List α}

/-! ## Projecting the adjusted factors into the simple group -/

structure Output (I : Fin m → ι → Bool) (h : Nat) (T : FinGroup m)
    (xs : List α) (F : Fin m → α → Fin m) (r L : Nat) : Prop where
  count : xs.length ≤ r
  answer : ∀ x, product T (F x) xs = x
  read : ∀ i ∈ xs, Lookup I h (fun x => F x i)
  cover : ∃ d, d ≤ L ∧ ∃ table : Fin d → Fin m, ∀ x i, ∃ j, table j = F x i

theorem flatten (z : Fin m) (table : Fin b → Fin c → Fin m) :
    ∃ f : Fin (b*c) → Fin m, ∀ i j, f (SimultaneousLinear.pack j i) = table i j := by
  let e := fun (k : Fin (b*c)) (x : Fin m) =>
    ∀ i j, SimultaneousLinear.pack j i = k → x = table i j
  have cases (k) : ∃ x, e k x := by
    rcases BlockReader.find (f:=fun (i : Fin b) (j : Fin c) => SimultaneousLinear.pack j i) k
      with ⟨i,j,t⟩|no
    · refine ⟨table i j,?_⟩
      intro a b p
      obtain ⟨rfl,rfl⟩ := SimultaneousLinear.unpack (t.trans p.symm)
      rfl
    exact ⟨z,fun i j p => (no i j p).elim⟩
  obtain ⟨f,h⟩ := CosetWords.finite_selection e cases
  exact ⟨f,fun i j => h _ _ _ rfl⟩

theorem Quotient.image (D : Quotient G H π T ρ X q) {F : α → Fin n}
    (inside : ∀ i, π (F i) = H.one) (l : List α) :
    π (product G F l) = H.one ∧ product T (fun i => ρ (F i)) l = ρ (product G F l) := by
  induction l with
  | nil => exact ⟨D.epi.one,(D.hom.one D.epi.ker.1).symm⟩
  | cons i l ih =>
    rw [product,product,D.epi.map_mul,inside,ih.1,H.one_mul,ih.2,D.hom _ _ (inside _) ih.1]
    exact ⟨rfl,rfl⟩

variable [DecidableEq R]

theorem correct (D : Quotient G H π T ρ X q) (hr : 0 < r) (fit : xs.length ≤ r)
    {F : Fin m → α → Fin n} (p : Input I h X label bits F)
    (ok : ∀ x, π (product G (F x) xs) = H.one) (ans : ∀ x, ρ (product G (F x) xs) = x) :
    ∃ L : Fin m → List α × α → Fin m, Output I (CosetReader.cost h 1 r k)
      T (CosetReader.steps [] xs) L r (q^(12*r)) := by
  obtain ⟨len,le,σ,_,eq,ker,read,f,_,all⟩ := CosetReader.correct p D.epi D.index hr xs
    (length_one fit) ok
  let L := fun x i => CosetReader.corrected G π σ (F x) i
  refine ⟨fun x i => ρ (L x i),Nat.le_trans (Nat.le_of_eq len) fit,?_,
    fun i mem => (read i mem).map ρ,?_⟩
  · intro x
    exact (D.image (ker x) _).2.trans ((congrArg ρ (eq x)).trans (ans x))
  obtain ⟨tab,e⟩ := flatten T.one (fun i j => ρ (f i j))
  refine ⟨_,le,tab,?_⟩
  intro x i
  obtain ⟨a,b,p⟩ := all x i
  exact ⟨_,(e a b).trans (congrArg ρ p)⟩

end

section
variable {ι α : Type} {I : Fin m → ι → Bool} {Y : Fin q → Fin m → Fin n}
  {keep : Fin q → Fin m → Prop} {A : Fin n → α → Fin n} {xs : List α}

/-! ## Combining all candidates into one ordered list of corrected values -/

def cost (h k u r : Nat) :=
  CosetReader.cost (pick (BlockReader.depth h k u r) k r) 1 r k

abbrev Slot (b : Nat) := List (Position b) × Position b

theorem block_ge (h k u r) : h ≤ BlockReader.depth h k u r := by
  apply Nat.le_trans (BlockReader.dot_mono h k u)
  apply Nat.le_trans (BlockReader.dot_mono _ k u)
  apply Nat.le_trans (Nat.le_add_right _ ((r+1)*(k*49)))
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)

variable [DecidableEq R]

theorem factors (D : Quotient G H π T ρ X q) (o : Options I h G H π ρ X Y keep)
    (basis : Basis G X B order) (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (fit : r ≤ 2^u) (hr : 0 < r) (sep : Separates bits) :
    ∃ (xs : List (Slot b)) (F : Fin m → Slot b → Fin m),
      Output I (cost h k u r) T xs F r (q^(12*r)) := by
  obtain ⟨A,l,len,p,_,c⟩ := BlockReader.block_factors basis D.rep K alpha le pos fit sep
  obtain ⟨F,read,ok,ans⟩ := select D o (block_ge h k u r)
    (A:=A) (fun i => c (o.mat i) (o.inv i)) hr len p
  obtain ⟨L,e⟩ := correct D hr len read ok ans
  exact ⟨_,L,e⟩

end

section
open SWP.Mixed (eval bracket bracket_eval rev rev_eval rev_length Ore)
variable {S : Fin a → Fin m} {D E : Fin m → Prop} {ι : Type} {I : Fin m → ι → Bool}

/-! ## Converting Boolean gates to signed words on the two probe lists -/

def Constants (T : FinGroup m) (S : Fin a → Fin m) (u : Nat) :=
  ∀ z, ∃ v : Mixed.Word a, v.length ≤ u ∧ ∀ x, eval T S x v = z

def Gate (T : FinGroup m) (S : Fin a → Fin m) (u : Nat) (P : Fin m → Prop) :=
  ∀ z, ∃ v : Mixed.Word a, v.length ≤ u ∧ ∀ x,
    (P x → eval T S x v = z) ∧ (¬P x → eval T S x v = T.one)

theorem Constants.mono (p : Constants T S u) (le : u ≤ v) : Constants T S v := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,Nat.le_trans b le,h⟩

theorem Gate.mono (p : Gate T S u D) (le : u ≤ v) : Gate T S v D := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,Nat.le_trans b le,h⟩

theorem Gate.congr (p : Gate T S u D) (e : ∀ x, D x ↔ E x) : Gate T S u E := by
  intro z
  obtain ⟨a,b,h⟩ := p z
  exact ⟨a,b,fun x => ⟨fun d => (h x).1 ((e x).mpr d),
    fun no => (h x).2 (fun d => no ((e x).mp d))⟩⟩

theorem Constants.fixed (p : Constants T S u) (b : Bool) :
    Gate T S u (fun _ => b = true) := by
  intro z
  cases b with
  | false =>
    exact ⟨[],Nat.zero_le _,fun _ => ⟨fun e => (Bool.noConfusion e),fun _ => rfl⟩⟩
  | true =>
    obtain ⟨a,b,h⟩ := p z
    exact ⟨a,b,fun x => ⟨fun _ => h x,fun no => (no rfl).elim⟩⟩

theorem Gate.neg (p : Gate T S u D) (c : Constants T S u) (dec : ∀ x, D x ∨ ¬D x) :
    Gate T S (2*u) (fun x => ¬D x) := by
  intro z
  obtain ⟨v,b,h⟩ := p z
  obtain ⟨w,a,f⟩ := c z
  refine ⟨w++rev v,?_,?_⟩
  · rw [List.length_append,rev_length,Nat.two_mul]
    exact Nat.add_le_add a b
  intro x
  rw [Mixed.append,rev_eval,f]
  constructor
  · intro no
    rw [(h x).2 no,inv_one,T.mul_one]
  intro nn
  rcases dec x with d|n
  · rw [(h x).1 d,T.mul_inv]
  exact (nn n).elim

theorem Gate.and (p : Gate T S u D) (q : Gate T S u E)
    (ore : Ore T) (dec : ∀ x, D x ∨ ¬D x) : Gate T S (4*u) (fun x => D x ∧ E x) := by
  intro z
  obtain ⟨i,j,rfl⟩ := ore z
  obtain ⟨v,b,h⟩ := p i
  obtain ⟨w,a,f⟩ := q j
  refine ⟨bracket v w,Mixed.bracket_cost b a,?_⟩
  intro x
  rw [bracket_eval]
  constructor
  · intro e
    rw [(h x).1 e.1,(f x).1 e.2]
  intro no
  rcases dec x with e|e
  · rw [(f x).2 (fun z => no ⟨e,z⟩),Mixed.right_zero]
  rw [(h x).2 e,Mixed.left_zero]

end

end SWP.ClassicalReader
