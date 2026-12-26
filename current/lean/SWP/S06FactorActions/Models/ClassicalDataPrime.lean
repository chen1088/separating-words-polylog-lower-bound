import SWP.S06FactorActions.Models.ClassicalDataList

/-! # A constructive finite description of the prime subfield -/

namespace SWP.ClassicalData
open SWP.PositiveWalk SWP.Counting
open SWP.Outer (Auto)
open SWP.ClassicalReader (Cap)
open SWP.ReadingInterval (Spells)
variable {a b c d e f h k l m n p q r t u v w : Nat} {T : FinGroup m} {θ : Fin m → Fin m}
  {S : Fin a → Fin m} {x y s z : Fin n} {D : Fin m → Prop}

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy Prime prime Full Volume Compatible
  Isometry SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {label : R → Fin q}

def iterate (f : R → R) (x : R) : Nat → R
  | 0 => x
  | k+1 => f (iterate f x k)

omit [Field R] in
theorem cycle (alpha : SimultaneousLinear.Alphabet R q label) (f : R → R)
    (inj : ∀ x y, f x = f y → x = y) (x : R) : ∃ k, f (iterate f x k) = x := by
  obtain ⟨i,j,lt,le,e⟩ := ReadingInterval.repeated (fun k => label (iterate f x k))
  have eq := alpha.inj _ _ e
  clear e le
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (Nat.lt_irrefl _ lt).elim
    | succ j => exact ⟨j,eq.symm⟩
  | succ i ih =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ lt) (inj _ _ eq)

def Generated (x : R) := ∃ k, numeral R k = x

theorem generated_add {x y : R} (a : Generated x) (b : Generated y) : Generated (x+y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  refine ⟨i+j,?_⟩
  induction j with
  | zero => exact (add_zero _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,numeral,ih,numeral,add_assoc]

theorem generated_mul {x y : R} (a : Generated x) (b : Generated y) : Generated (x*y) := by
  obtain ⟨j,rfl⟩ := b
  induction j with
  | zero =>
    change Generated (x*0)
    rw [mul_zero]
    exact ⟨0,rfl⟩
  | succ j ih =>
    rw [numeral,mul_add,mul_one]
    exact generated_add ih a

theorem generated_field (alpha : SimultaneousLinear.Alphabet R q label) :
    Pairing.Subfield (@Generated R _) := by
  have z : Generated (0:R) := ⟨0,rfl⟩
  have o : Generated (1:R) := ⟨1,zero_add _⟩
  refine ⟨z,o,generated_add,generated_mul,?_,?_⟩
  · intro x a
    obtain ⟨k,h⟩ := cycle alpha (x+·) (fun _ _ e => add_left_cancel e) 0
    have e : iterate (x+·) 0 k = -x := add_left_cancel (h.trans (add_neg_cancel _).symm)
    rw [← e]
    clear h e
    induction k with
    | zero => exact z
    | succ k ih => exact generated_add a ih
  intro x a ne
  obtain ⟨k,h⟩ := cycle alpha (x*·) (fun _ _ e => mul_left_cancel₀ ne e) 1
  have e : iterate (x*·) 1 k = x⁻¹ := mul_left_cancel₀ ne (h.trans (mul_inv_cancel₀ ne).symm)
  rw [← e]
  clear h e
  induction k with
  | zero => exact o
  | succ k ih => exact generated_mul a ih

end

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy prime Full Volume Compatible Isometry
  SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {label : R → Fin q}

/-! ## Deciding membership in the elementary generating set -/

theorem numeral_add (R : Type) [Field R] (i j) :
    numeral R (i+j) = numeral R i + numeral R j := by
  induction j with
  | zero => exact (add_zero _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,numeral,ih,numeral,add_assoc]

theorem prime_iff (alpha : SimultaneousLinear.Alphabet R q label)
    (pos : 0 < p) (hz : numeral R p = 0) (t) :
    Pairing.Prime t ↔ ∃ i : Fin p, numeral R i.val = t := by
  constructor
  · intro mem
    obtain ⟨k,rfl⟩ := mem _ (generated_field alpha)
    obtain ⟨b,l,e,lt⟩ := Affine.remainder pos k
    have zero : numeral R (p*b) = 0 := by
      clear e
      induction b with
      | zero => rw [Nat.mul_zero]; rfl
      | succ b ih => rw [Nat.mul_succ,numeral_add,hz,ih,add_zero]
    refine ⟨⟨l,lt⟩,?_⟩
    rw [e,numeral_add,zero,zero_add]
  rintro ⟨i,rfl⟩
  suffices ∀ k, Pairing.Prime (numeral R k) from this _
  intro k
  induction k with
  | zero => exact (prime R).zero
  | succ k ih => exact (prime R).add ih (prime R).one

theorem exists_cases {P : Fin n → Prop} (em : ∀ i, P i ∨ ¬P i) :
    (∃ i, P i) ∨ ¬∃ i, P i :=
  (Coord.finite_cases P em).elim Or.inl (fun h => Or.inr (fun ⟨i,e⟩ => h i e))

theorem atom_dec (alpha : SimultaneousLinear.Alphabet R q label)
    (pos : 0 < p) (hz : numeral R p = 0) (full : Full A) :
    Nonempty (DecidablePred (Atom A)) := by
  apply EvenStabilizer.decisions
  intro g
  let P := fun i j (k : Fin p) => i ≠ j ∧ Elementary A i j (numeral R k.val) g
  have em (i j k) : P i j k ∨ ¬ P i j k := by
    by_cases e : i = j
    · exact .inr (fun p => p.1 e)
    have h := (prime_iff alpha pos hz _).mpr ⟨k,rfl⟩
    obtain ⟨x,u⟩ := full.available Pairing.Prime i j e _ h
    by_cases t : g = x
    · exact .inl ⟨e,t.symm ▸ u⟩
    exact .inr (fun a => t (Offered.same_element a.2 u))
  rcases exists_cases (fun i => exists_cases (fun j => exists_cases (em i j)))
    with ⟨i,j,k,a,b⟩|no
  · exact .inl ⟨i,j,_,a,(prime_iff alpha pos hz _).mpr ⟨k,rfl⟩,b⟩
  right
  rintro ⟨i,j,t,e,pr,h⟩
  obtain ⟨k,rfl⟩ := (prime_iff alpha pos hz t).mp pr
  exact no ⟨i,j,k,e,h⟩

end

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy prime Full Volume Compatible Isometry
  SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}

/-! ## Enumerating the probes and deciding the special copy by a path test -/

theorem copy_dec [DecidablePred (Atom A)] : Nonempty (DecidablePred (Copy A Pairing.Prime)) := by
  obtain ⟨f,w⟩ := Section.enumerate (Atom A)
  have iff (g) : Copy A Pairing.Prime g ↔ Powers.Span F f g := by
    constructor
    · intro h
      apply h _ (Powers.span_subgroup F f)
      intro i j t z ne p a
      obtain ⟨u,rfl⟩ := w.cover _ ⟨i,j,t,ne,p,a⟩
      exact Powers.in_span _ _ u
    rintro ⟨v,rfl⟩
    exact Powers.word_in (Pairing.subgroup _ _) (fun i => (w.valid i).copy) v
  exact ⟨fun g => if h : Powers.Span F f g then isTrue ((iff g).mpr h)
    else isFalse (fun p => h ((iff g).mp p))⟩

theorem special_dec [DecidableEq R] [DecidablePred (Atom A)] (full : Full A) (det : Volume Δ) :
    Nonempty (DecidablePred (Special A Pairing.Prime Δ)) := by
  obtain ⟨inst⟩ := copy_dec (A:=A)
  have iff := Pairing.characterization (prime R) det (full.available Pairing.Prime)
  exact ⟨fun g => if h : Copy A Pairing.Prime g then isTrue ((iff g).mpr h)
    else isFalse (fun p => h ((iff g).mp p))⟩

theorem enumerate (A : Ambient F R 64 e) [DecidablePred (Atom A)] (T : FinGroup m)
    (τ : Fin l → Fin m) : ∃ a, ∃ S : Fin a → Fin m, Listing A T τ S := by
  obtain ⟨b,Y,h,all⟩ := Readings.catalog T
  let P := fun (t : Fin m) (i : Fin b) (g : Fin l) => Atom A g ∧ Y i (τ g) = t
  let _ : ∀ t, DecidablePred (fun i => ∃ g, P t i g) :=
    fun t i => existsDec (P t i)
  let Q := fun t => ∃ i g, P t i g
  let _ : DecidablePred Q := fun t => existsDec (fun i => ∃ g, P t i g)
  obtain ⟨S,w⟩ := Section.enumerate Q
  refine ⟨_,S,w.inj,?_,?_⟩
  · intro i
    obtain ⟨j,g,p,e⟩ := w.valid i
    exact ⟨g,Y j,p,h j,e⟩
  intro g θ u aut
  obtain ⟨j,e⟩ := all θ aut
  exact w.cover _ ⟨j,g,u,(e _).symm⟩

end

section
variable {i j : Fin b} {Y : Fin b → Fin m → Prop}

/-! ## Removing duplicate subgroups by the first index with a given membership table -/

def Mini (Y : Fin b → Fin m → Prop) (i : Fin b) :=
  ∀ j : Fin b, j.val < i.val → ¬∀ x, Y j x ↔ Y i x

instance miniDec (Y : Fin b → Fin m → Prop) [dec : ∀ i, DecidablePred (Y i)] :
    DecidablePred (Mini Y) := by
  intro i
  unfold Mini
  infer_instance

theorem same_index (a : Mini Y i) (b : Mini Y j) (same : ∀ x, Y i x ↔ Y j x) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact (b i lt same).elim
  · exact Fin.ext eq
  exact (a j gt (fun x => (same x).symm)).elim

theorem compress (Y : Fin b → Fin m → Prop) [dec : ∀ i, DecidablePred (Y i)] :
    ∃ k, ∃ p : Fin k → Fin b, Offered.Distinct (fun i => Y (p i)) ∧
      ∀ j, ∃ i, ∀ x, Y j x ↔ Y (p i) x := by
  obtain ⟨p,h⟩ := Section.enumerate (Mini Y)
  refine ⟨_,p,fun i j e => h.inj i j (same_index (h.valid i) (h.valid j) e),?_⟩
  intro j
  let P := fun i => ∀ x, Y i x ↔ Y j x
  obtain ⟨i,f,first⟩ := ClassicalReader.least (P:=P)
    (fun i => Decidable.em _) ⟨j,fun _ => Iff.rfl⟩
  have small : Mini Y i := fun k lt eq => first k lt (fun x => (eq x).trans (f x))
  obtain ⟨k,e⟩ := h.cover _ small
  exact ⟨k,fun x => by rw [e]; exact (f x).symm⟩

end

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy prime Full Volume Compatible Isometry
  SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered Projection Comparison ActsLinearly)
variable {Y : Fin b → Fin m → Prop}

/-! ## A finite catalogue of distinct automorphic images of the special linear copy -/

structure Copies (A : Ambient F R 64 e) (T : FinGroup m) (τ : Fin l → Fin m)
    (Δ : Mat R 64 → R) (Y : Fin b → Fin m → Prop) : Prop where
  dist : Offered.Distinct Y
  offered : ∀ i, IsOffered A T τ Δ (Y i)
  all : ∀ θ, Auto T θ → ∃ i, ∀ x, Image θ (Image τ (Special A Pairing.Prime Δ)) x ↔ Y i x

theorem copies (A : Ambient F R 64 e) (T : FinGroup m) (τ : Fin l → Fin m)
    (Δ : Mat R 64 → R) [DecidablePred (Special A Pairing.Prime Δ)] :
    ∃ b, ∃ Y : Fin b → Fin m → Prop, (Nonempty (∀ i, DecidablePred (Y i))) ∧
      Copies A T τ Δ Y := by
  obtain ⟨k,U,aut,all⟩ := Readings.catalog T
  let C := Image τ (Special A Pairing.Prime Δ)
  let _ : DecidablePred C := fun x => existsDec (fun g => Special A Pairing.Prime Δ g ∧ τ g = x)
  let D := fun i => Image (U i) C
  let d : ∀ i, DecidablePred (D i) := fun i y => existsDec (fun x => C x ∧ U i x = y)
  obtain ⟨b,p,dist,cov⟩ := compress D
  refine ⟨_,fun i => D (p i),⟨fun i => d _⟩,dist,fun i =>
    ⟨U (p i),aut _,fun _ => Iff.rfl⟩,?_⟩
  intro θ a
  obtain ⟨j,e⟩ := all _ a
  obtain ⟨i,z⟩ := cov j
  refine ⟨i,?_⟩
  intro x
  apply Iff.trans _ (z x)
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,h,(e v).symm⟩
  rintro ⟨v,h,rfl⟩
  exact ⟨_,h,e v⟩

theorem Copies.cover (c : Copies A T τ Δ Y) (det : Volume Δ) (xs : Listing A T τ S) :
    ∀ i, ∃ j, Y j (S i) := by
  intro i
  obtain ⟨g,f,a,b,e⟩ := xs.src i
  obtain ⟨j,u⟩ := c.all _ b
  exact ⟨j,(u _).mp ⟨_,⟨g,a.copy.special (prime R) det,rfl⟩,e⟩⟩

/-! ## A small automorphism orbit for the involution -/

def SmallInvolution (T : FinGroup m) (w : Nat) :=
  ∃ t, t ≠ T.one ∧ T.mul t t = T.one ∧
    ∃ l, l ≤ w ∧ ∃ images : Fin l → Fin m, ∀ θ, Auto T θ → ∃ i, images i = θ t

theorem SmallInvolution.mono (p : SmallInvolution T w) (le : w ≤ u) : SmallInvolution T u := by
  obtain ⟨t,h,z,k,e,c⟩ := p
  exact ⟨t,h,z,k,Nat.le_trans e le,c⟩

theorem Copies.small [dec : ∀ i, DecidablePred (Y i)] (c : Copies A T τ Δ Y)
    (proj : Projection A L T τ) (pos : 0 < e) (full : Full A) (det : Volume Δ)
    (inside : ∀ x, Copy A Pairing.Prime x → L x) :
    SmallInvolution T (Probability.sumFin b (fun i => coreCard (Y i))) := by
  obtain ⟨g,u,ne,sq⟩ := involution full det
  have mem := inside _ u
  have p : τ g ≠ T.one := fun eq =>
    ne (proj.trivial pos (g:=F.one) ⟨g,u,conjugate_one _ _⟩ mem eq)
  have h : Section.Hom F L T τ := proj.ep.mul
  have e : T.mul (τ g) (τ g) = T.one := by rw [← h _ _ mem mem,sq,h.one proj.group]
  let U := fun x => ∃ i, Y i x
  let _ : DecidablePred U := fun x => existsDec (fun i => Y i x)
  obtain ⟨f,a⟩ := Section.enumerate U
  refine ⟨τ g,p,e,_,ClassicalPowers.cover_size Y a.inj a.valid,f,?_⟩
  intro θ aut
  obtain ⟨j,b⟩ := c.all _ aut
  exact a.cover _ ⟨j,(b _).mp ⟨_,⟨g,u.special (prime R) det,rfl⟩,rfl⟩⟩

end

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy prime Full Volume Compatible Isometry
  SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered Projection Comparison ActsLinearly)
variable {Y : Fin b → Fin m → Prop}
variable {E : Type} [Field E] {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}

/-! ## The ambient form, comparison and interval hypotheses -/

structure Supply (A : Ambient F R 64 e) (L : Fin l → Prop) (T : FinGroup m) (τ : Fin l → Fin m)
    (Δ : Mat R 64 → R) (σ : R → R) (kind : Kind) (form : Vec R e → Vec R e → R)
    (Z : Fin l → Mat R (128+e)) (φ : R → E) (label : R → Fin q) (u v : Nat) : Prop where
  proj : Projection A L T τ
  rank : 160 ≤ 128+e
  full : Full A
  det : Volume Δ
  rest : Compatible form
  law : kind = Kind.unitary → Fixed σ 1
  chain : SolubleOver F L (Isometry A kind σ form)
  cmp : Comparison A L T τ
  lin : ActsLinearly A
  classes : ∃ s, s ≤ 100 * q^(128+e) ∧ ∃ B : Fin s → Fin m → Fin m, Readings.Classes T B
  input : ReadingInterval.Inputs F (Copy A Pairing.Prime) Z φ label u v

theorem Supply.pos (P : Supply A L T τ Δ σ kind form Z φ label u v) : 0 < e := by
  have h : 128+1 ≤ 128+e := Nat.le_trans (by decide) P.rank
  rw [Nat.add_comm 128 1,Nat.add_comm 128 e] at h
  exact Nat.le_of_add_le_add_right h

theorem Supply.inside [DecidableEq R] (P : Supply A L T τ Δ σ kind form Z φ label u v) :
    ∀ x, Copy A Pairing.Prime x → L x := fun x hx =>
  (Pairing.classical_embedding P.full P.det P.rest P.law P.chain).2 x (hx.special (prime R) P.det)

theorem Supply.subgroup [DecidableEq R] (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (off : IsOffered A T τ Δ D) : FiniteSubgroup T D := by
  have h : ReadingInterval.Data F T (Copy A Pairing.Prime) L τ D :=
    ⟨P.proj.group,P.proj.ep.mul,fun _ aut =>
      Offered.classical_lift P.proj P.rank P.full P.det P.rest P.law P.chain P.cmp
        (ReadingInterval.move_copy aut off)⟩
  exact h.subgroup

theorem Supply.count [DecidableEq R] (P : Supply A L T τ Δ σ kind form Z φ label u v)
    [dec : ∀ i, DecidablePred (Y i)] (c : Copies A T τ Δ Y) :
    Cap q (128+e) 384 (Probability.sumFin b (fun j => coreCard (Y j))) :=
  Offered.offered_size P.proj P.rank P.full P.det P.rest P.law P.chain P.cmp P.input.alpha
    P.lin c.dist c.offered

theorem Supply.movement [DecidableEq R] [DecidableEq E] (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (simple : SimpleQuotients.NonabelianSimple T) [DecidablePred D] (off : IsOffered A T τ Δ D) :
    ∀ n, Spells T D n ((n*q^(128+e))^ReadingInterval.exponent u v) :=
  ReadingInterval.uniform_interval simple P.proj P.rank P.full P.det P.rest P.law P.chain
    P.cmp P.lin P.classes P.input off

end

section
open SWP.Pairing (Vec Mat Ambient Elementary Copy Prime prime Full Volume Compatible
  Isometry SolubleOver Kind Fixed Special)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered Projection Comparison ActsLinearly)
variable {Y : Fin b → Fin m → Prop}
variable {E : Type} [Field E] {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}

/-! ## Selecting one subgroup per probe with controlled total size -/

theorem sum_entry (f : Fin b → Nat) (i : Fin b) :
    f i ≤ Probability.sumFin b f := by
  apply Nat.le_trans (Nat.le_of_eq (Probability.sumFin_delta i (f i)).symm)
  apply Probability.sumFin_mono
  intro j
  by_cases e : i = j
  · rw [ite_eq_left e,e]
  rw [ite_eq_right e]
  exact Nat.zero_le _

def span (q r u v n : Nat) := (n*q^r)^ReadingInterval.exponent u v

structure Offers (T : FinGroup m) (S : Fin a → Fin m) (D : Fin a → Fin m → Prop)
    [dec : ∀ i, DecidablePred (D i)] (w : Nat) (interval : Nat → Nat) : Prop where
  group : ∀ i, FiniteSubgroup T (D i)
  contains : ∀ i, D i (S i)
  total : Probability.sumFin a (fun i => coreCard (D i)) ≤ w
  moves : ∀ i n, Spells T (D i) n (interval n)

theorem Supply.select [DecidableEq R] [DecidableEq E]
    (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (simple : SimpleQuotients.NonabelianSimple T) (xs : Listing A T τ S)
    [dec : ∀ i, DecidablePred (Y i)] (c : Copies A T τ Δ Y) :
    Cap q (128+e) 384 a ∧ SmallInvolution T (q^(384*(128+e))) ∧
      ∃ f : Fin a → Fin b, @Offers a m T S (fun i => Y (f i)) (fun i => dec (f i))
        (q^(768*(128+e))) (span q (128+e) u v) := by
  have h := c.cover P.det xs
  have count := P.count c
  have labels := count.mono (ClassicalPowers.cover_size Y xs.inj h)
  obtain ⟨f,p⟩ := CosetWords.finite_selection (fun i j => Y j (S i)) h
  refine ⟨labels,(c.small P.proj P.pos P.full P.det P.inside).mono count,f,
    fun i => P.subgroup (c.offered _),p,?_,fun i => P.movement simple (c.offered _)⟩
  apply Nat.le_trans _ (labels.mul count)
  rw [← Probability.sumFin_const]
  exact Probability.sumFin_mono (fun i => sum_entry (fun j => coreCard (Y j)) (f i))

def Invariant (T : FinGroup m) (S : Fin a → Fin m) :=
  ∀ θ, Auto T θ → ∀ i, ∃ j, S j = θ (S i)

theorem Listing.invariant (xs : Listing A T τ S) : Invariant T S := by
  intro θ h i
  obtain ⟨g,f,p,b,e⟩ := xs.src i
  rw [← e]
  exact xs.all _ _ p (Readings.comp h b)

end

end SWP.ClassicalData
