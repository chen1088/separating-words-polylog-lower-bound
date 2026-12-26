import SWP.S08OrbitComparisons.Assembly.RestoreFill

/-! # Real and dummy intervals use the same mask and width -/

namespace SWP.Restore
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)

section
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (ones)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.LastTree (Family Top Response Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine)
open SWP.Affine (gp gp_add gp_mul)
open SWP.Operands (Change Package Fixes On wanted)
variable {a b c d e f h i j k l m n p q r s t u v w B C H K L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}
variable {place : Place O T} {z₁ z₂ : Fin m} {time : Fin r → Nat} {bit : Fin r → Bool}
  {slots : Nat} {req : Fin N → Values O}

structure Scheme (K : Nat) (gen : Fin 2 → Fin n) (lab : Nat → Model → Nat)
    (J : Keys O q) (A : Fin q → Prop) (I I' : List Bool) : Prop where
  masks : AuxSums.Masks K (true::I) (false::I')
  joint : Reduce.Separating G gen K
  cat : Catalogue.Ready lab O
  fam : Family J A

def width (I : List Bool) := span I (ones I+1)

def gated (p : Place O T) (z : Fin m) (bit : Fin r → Bool) (time : Fin r → Nat)
    (e : Nat) : Values O :=
  fun x => if On bit time e x then p.put x z else (O x).A.one

theorem Scheme.build (s : Scheme K gen lab J A I I')
    (p : Package S R J A place z₁ z₂ V bit slots time i) (j : Fin slots) :
    ∃ P W, Piece S R J A (copies (copies V i) (j.val+1)) (width I) P W
      (gated place (comm T z₁ z₂) bit time (j.val+1)) := by
  obtain ⟨X,Y,Z,U,a,q⟩ := four p j
  refine ⟨_,_,(piece s.masks s.joint s.cat s.fam q a).map ?_⟩
  intro x _
  unfold bracket gated wanted
  by_cases h : On bit time (j.val+1) x
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact (place.bracket _ _ _).symm
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,comm_unit]

theorem dummy (cat : Earlier.Catalogue O) (fam : Family J A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution S R J (Rest J A) req V) (id : Prepare.Identity J (Rest J A) req)
    (H L) : ∃ X, Change S R J A (copies V (Prepare.copiesFor H L)) (blank O) X := by
  exact Operands.change (H:=H) (L:=L) cat fam pr sol id
    ⟨[],(fun _ h => nomatch h),Nat.zero_le _,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Scheme.initial (s : Scheme K gen lab J A I I') (sch : Projective.Schreier)
    (sol : Solution S R J (Rest J A) req V) (id : Prepare.Identity J (Rest J A) req)
    (H L) : ∃ P W, Piece S R J A (copies V (Prepare.copiesFor H L)) (width I) P W
      (blank O) := by
  obtain ⟨X,d⟩ := dummy s.cat.covers s.fam (s.cat.cases sch) sol id H L
  have ax := atom d.variant.1 d.response (fun _ _ => conjugate_identity _ _)
  have ai := ax.map (F₁:=inverted O (blank O)) (fun x _ => (inv_unit (O x).A).symm)
  have q := piece s.masks s.joint s.cat s.fam ⟨ax,ax,ai,ai⟩ d.variant
  exact ⟨_,_,q.map (fun x _ => comm_unit (O x).A)⟩

end

section
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (ones)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.LastTree (Family Top Response Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine)
open SWP.Affine (gp gp_add gp_mul)
open SWP.Operands (Change Package Fixes On wanted)
variable {a b c d e f h i j k l m n p q r s t u v w B C H K L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}
variable {place : Place O T} {z₁ z₂ : Fin m} {time : Fin r → Nat} {bit : Fin r → Bool}
  {slots : Nat} {req : Fin N → Values O}
variable {req₁ req₂ : Fin N → Values O} {j₀ : Fin N}
variable {Y₀ : Fin a → Fin m}
open SWP.SimultaneousLinear (ClassWidth)
open SWP.ControlGate (Stock Record context)
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)

/-! ## Append an interval to one request at an aligned origin -/

structure Batch (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (V : PositiveWord b) (L : Nat) (W : PositiveWord b) (req : Fin N → Values O) : Prop where
  balance : ExtraCalls.Balanced W (copies V L)
  quiet : ∀ x, Top J A (J.key x) →
    (O x).ψ (evalPositive G S W) = gp (O x).A ((O x).ψ (evalPositive G S V)) L
  answer : Solution S R J A req W

theorem copies_mul (V : PositiveWord b) (e m : Nat) :
    copies (copies V e) m = copies V (e*m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,ih,Nat.mul_succ,Prepare.block]

theorem start (p : Piece S R J A V L P W (blank O)) (N : Nat) :
    Batch S R J A V L W (fun _ : Fin N => blank O) := by
  refine ⟨p.quiet.balance,?_,fun _ => ⟨P,p.variant,p.answer⟩⟩
  intro x h
  rw [p.quiet.quiet h,Prepare.value,Successive.epi_power (O x).node.action]

theorem Batch.map (b : Batch S R J A V L W req₁)
    (h : ∀ i x, Top J A (J.key x) → req₁ i x = req₂ i x) :
    Batch S R J A V L W req₂ := by
  refine ⟨b.balance,b.quiet,?_⟩
  intro i
  obtain ⟨P,a,z⟩ := b.answer i
  exact ⟨P,a,Prepare.again z (h i)⟩

theorem Batch.pad (b : Batch S R J A V L W req) (l) :
    Batch S R J A V (L+l) (W++copies V l) req := by
  refine ⟨?_,?_,?_⟩
  · rw [Prepare.block]
    exact Prepare.join b.balance (fun _ => rfl)
  · intro x h
    rw [word_eval_append,(O x).node.action.map_mul,b.quiet _ h,Prepare.value,
      Successive.epi_power (O x).node.action,gp_add]
  intro i
  obtain ⟨P,a,z⟩ := b.answer i
  exact ⟨_,Prepare.distinct a (fun _ => rfl),by rw [suffix];exact z⟩

theorem align (pos : 1 ≤ e) (L) : ∃ l t, l < e ∧ L+l = e*t := by
  obtain ⟨k,j,h,lt⟩ := Affine.remainder pos L
  cases j with
  | zero => exact ⟨0,k,pos,h⟩
  | succ j =>
    obtain ⟨l,w⟩ := SWP.gap (Nat.le_of_lt lt)
    have small : l < e := by
      rw [← w,Nat.add_comm (j+1)]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact ⟨l,k+1,small,by rw [h,Nat.add_assoc,w,Nat.mul_succ]⟩

theorem Batch.aligned (b : Batch S R J A V L W req) (align : L = e*t)
    (p : Piece S R J A (copies V e) M X Y F) :
    Response J A (Top J A) F (conjugate G (evalPositive G S W) (diff G S X Y)) := by
  apply realign p.answer
  intro u h
  have a := p.stands.fixed h t
  unfold Fixes at a
  rw [Prepare.value,Successive.epi_power (O u).node.action,← gp_mul,← align,← b.quiet u h] at a
  exact a

def add (O : Fin r → Orbit G steps) (req : Fin N → Values O) (j : Fin N)
    (F : Values O) (i : Fin N) := if i = j then combine O (req i) F else req i

theorem Batch.append (b : Batch S R J A V L W req) (align : L = e*t)
    (p : Piece S R J A (copies V e) M X Y F) (j : Fin N) :
    Batch S R J A V (L+e*M) (W++Y) (add O req j F) := by
  refine ⟨?_,?_,?_⟩
  · rw [Prepare.block,← copies_mul]
    exact Prepare.join b.balance p.quiet.balance
  · intro u h
    rw [word_eval_append,(O u).node.action.map_mul,b.quiet _ h,p.quiet.quiet h,
      Prepare.value,Prepare.value,Successive.epi_power (O u).node.action,
      Successive.epi_power (O u).node.action,← gp_mul,← gp_add]
  intro i
  obtain ⟨P,a,z⟩ := b.answer i
  unfold add
  by_cases d : i = j
  · rw [ite_eq_left d]
    refine ⟨_,Prepare.distinct a p.variant.1,?_⟩
    rw [Prepare.difference]
    exact Prepare.together z (b.aligned align p)
  rw [ite_eq_right d]
  exact ⟨_,Prepare.distinct a (fun _ => rfl),by rw [suffix]; exact z⟩

end

section
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (ones)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.LastTree (Family Top Response Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine)
open SWP.Affine (gp gp_add gp_mul)
open SWP.Operands (Change Package Fixes On wanted)
variable {a b c d e f h i j k l m n p q r s t u v w B C H K L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}
variable {place : Place O T} {z₁ z₂ : Fin m} {time : Fin r → Nat} {bit : Fin r → Bool}
  {slots : Nat} {req : Fin N → Values O}
variable {req₁ req₂ : Fin N → Values O} {j₀ : Fin N}

/-! ## Accumulate the cost in slots before expanding the reference -/

def Can (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (V : PositiveWord b) (M : Nat) (req : Fin N → Values O) :=
  ∃ L W, L ≤ M ∧ Batch S R J A V L W req

theorem Can.mono (p : Can S R J A V M req) (le : M ≤ L) : Can S R J A V L req := by
  obtain ⟨i,w,l,h⟩ := p
  exact ⟨i,w,Nat.le_trans l le,h⟩

theorem Can.map (p : Can S R J A V M req₁)
    (h : ∀ i x, Top J A (J.key x) → req₁ i x = req₂ i x) : Can S R J A V M req₂ := by
  obtain ⟨i,w,l,b⟩ := p
  exact ⟨i,w,l,b.map h⟩

def charge (D L : Nat) := D+D*L

theorem Can.append (p : Can S R J A V M req) (pos : 1 ≤ e) (le : e ≤ d)
    (w : Piece S R J A (copies V e) L X Y F) (j : Fin N) :
    Can S R J A V (M+charge d L) (add O req j F) := by
  obtain ⟨i,W,l,b⟩ := p
  obtain ⟨z,k,lt,h⟩ := align pos i
  refine ⟨_,_,?_,(b.pad z).append h w j⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add l (Nat.add_le_add (Nat.le_trans (Nat.le_of_lt lt) le)
    (Nat.mul_le_mul_right _ le))

theorem span_bound (masks : AuxSums.Masks K (true::I) (false::I')) :
    width I ≤ 4+3*(4*K^7) := by
  have e := Nat.le_trans masks.bound (OrbitCollision.recordLen_le_four_pow_seven K)
  have l : I.length ≤ 4*K^7 := Nat.le_trans (Nat.le_succ _) e
  have v := Nat.le_trans (Abelian.ones_le_length I) l
  unfold width span
  have f : 2+2*(4*K^7)+(4*K^7+1+1) = 4+3*(4*K^7) := by
    rw [Nat.succ_mul 2,Nat.add_assoc 2,Nat.add_comm (4*K^7) 1,
      Nat.add_right_comm 1,Nat.add_left_comm (2*(4*K^7)) 2,← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)
    (Nat.succ_le_succ (Nat.succ_le_succ v))) (Nat.le_of_eq f)

/-! ## Only the least joint return contributes on each point -/

def upto (p : Place O T) (z : Fin m) (bit : Fin r → Bool) (time : Fin r → Nat)
    (l : Nat) : Values O :=
  fun x => if bit x = true ∧ time x ≤ l then p.put x z else (O x).A.one

def letter (p : Place O T) (z : Fin m) (bit : Fin r → Bool) : Values O :=
  fun x => if bit x then p.put x z else (O x).A.one

theorem upto_zero (p : Place O T) (z) (bit) (time) (pos : ∀ x, 1 ≤ time x) (x) :
    upto p z bit time 0 x = (O x).A.one :=
  ite_eq_right (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (pos x) h.2))

theorem upto_succ (p : Place O T) (z) (bit) (time) (l) (x) :
    (O x).A.mul (upto p z bit time l x) (gated p z bit time (l+1) x) =
      upto p z bit time (l+1) x := by
  unfold upto gated
  by_cases a : bit x = true ∧ time x ≤ l
  · have b : ¬On bit time (l+1) x :=
      fun e => Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq e.2.symm) a.2)
    have c : bit x = true ∧ time x ≤ l+1 := ⟨a.1,Nat.le_succ_of_le a.2⟩
    rw [ite_eq_left a,ite_eq_left c,ite_eq_right b,(O x).A.mul_one]
  rw [ite_eq_right a,(O x).A.one_mul]
  by_cases b : On bit time (l+1) x
  · have c : bit x = true ∧ time x ≤ l+1 := ⟨b.1,Nat.le_of_eq b.2⟩
    rw [ite_eq_left b,ite_eq_left c]
  have c : ¬(bit x = true ∧ time x ≤ l+1) := by
    intro e
    rcases Nat.eq_or_lt_of_le e.2 with k|k
    · exact b ⟨e.1,k⟩
    exact a ⟨e.1,Nat.le_of_lt_succ k⟩
  rw [ite_eq_right b,ite_eq_right c]

theorem upto_end (p : Place O T) (z) (bit) (time) (h : ∀ x, time x ≤ slots) (x) :
    upto p z bit time slots x = letter p z bit x := by
  unfold upto letter
  by_cases a : bit x = true
  · rw [ite_eq_left (show bit x = true ∧ time x ≤ slots from ⟨a,h x⟩),ite_eq_left a]
  rw [ite_eq_right (show ¬(bit x = true ∧ time x ≤ slots) from fun t => a t.1),ite_eq_right a]

theorem add_one (p : Can S R J A V M req) (j : Fin N)
    (h : ∀ x, F x = (O x).A.one) : Can S R J A V M (add O req j F) := by
  apply p.map
  intro i x _
  unfold add
  by_cases v : i = j
  · rw [ite_eq_left v,combine,h,(O x).A.mul_one]
  rw [ite_eq_right v]

theorem add_eq (p : Can S R J A V M (add O req j₀ F₁))
    (e : ∀ x, F₁ x = F₂ x) : Can S R J A V M (add O req j₀ F₂) := by
  apply p.map
  intro i x _
  unfold add
  by_cases v : i = j₀
  · rw [ite_eq_left v,ite_eq_left v,combine,combine,e]
  rw [ite_eq_right v,ite_eq_right v]

theorem add_fuse (p : Can S R J A V M (add O (add O req j₀ F₁) j₀ F₂))
    (e : ∀ x, (O x).A.mul (F₁ x) (F₂ x) = F x) : Can S R J A V M (add O req j₀ F) := by
  apply p.map
  intro i x _
  unfold add
  by_cases v : i = j₀
  · rw [ite_eq_left v,ite_eq_left v,ite_eq_left v,combine,combine,combine,(O x).A.mul_assoc,e]
  rw [ite_eq_right v,ite_eq_right v,ite_eq_right v]

/-! ## Sweep every candidate return in increasing order -/

def letterCost (d w : Nat) := d*charge d w

theorem Scheme.sweep (s : Scheme K gen lab J A I I')
    (p : Package S R J A place z₁ z₂ V bit slots time i)
    (batch : Can S R J A (copies V i) M req) (j : Fin N) (le : slots ≤ d) :
    Can S R J A (copies V i) (M+letterCost d (width I))
      (add O req j (letter place (comm T z₁ z₂) bit)) := by
  have build (l) (a : l ≤ slots) :
      Can S R J A (copies V i) (M+l*charge d (width I))
        (add O req j (upto place (comm T z₁ z₂) bit time l)) := by
    induction l with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact add_one batch j (upto_zero _ _ _ _ (fun x => (p.clock x).1.pos))
    | succ l ih =>
      have v := ih (Nat.le_trans (Nat.le_succ _) a)
      obtain ⟨X,Y,q⟩ := s.build p ⟨l,Nat.lt_of_succ_le a⟩
      have z := v.append (Nat.succ_pos l) (Nat.le_trans a le) q j
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact add_fuse z (upto_succ _ _ _ _ _)
  have b := add_eq (build slots (Nat.le_refl _))
    (upto_end _ _ _ _ (fun x => (p.clock x).2))
  exact b.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

theorem push_letter {Y₀ : Fin a → Fin m} {ξ η : Fin a}
    (s : Scheme K gen lab J A I I')
    (p : Package S R J A place (Y₀ ξ) (Y₀ η) V bit slots time i)
    (e : comm T (Y₀ ξ) (Y₀ η) = z₁)
    (batch : Can S R J A (copies V i) M req) (j : Fin N) (le : slots ≤ d) :
    Can S R J A (copies V i) (M+letterCost d (width I)) (add O req j (letter place z₁ bit)) := by
  rw [← e]
  exact s.sweep p batch j le

theorem letter_one (place : Place O T) (bit) (x) :
    letter place T.one bit x = (O x).A.one := by
  unfold letter
  by_cases h : bit x = true
  · rw [ite_eq_left h,place.one]
  rw [ite_eq_right h]

theorem letter_mul (place : Place O T) (bit) (x y) (u) :
    (O u).A.mul (letter place x bit u) (letter place y bit u) = letter place (T.mul x y) bit u := by
  unfold letter
  by_cases h : bit u = true
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,place.mul]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,(O u).A.mul_one]

end

section
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (ones)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.LastTree (Family Top Response Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine)
open SWP.Affine (gp gp_add gp_mul)
open SWP.Operands (Change Package Fixes On wanted)
variable {a b c d e f h i j k l m n p q r s t u v w B C H K L M N Q : Nat} {G : FinGroup n}
  {T : FinGroup m} {x y z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}
variable {place : Place O T} {z₁ z₂ : Fin m} {time : Fin r → Nat} {bit : Fin r → Bool}
  {slots : Nat} {req : Fin N → Values O}
variable {req₁ req₂ : Fin N → Values O} {j₀ : Fin N}
variable {Y₀ : Fin a → Fin m}
open SWP.SimultaneousLinear (ClassWidth)
open SWP.ControlGate (Stock Record context)
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)

/-! ## Decompose each requested entry into a positive ordered product -/

def Adds (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (V : PositiveWord b) (D : Nat) (F : Values O) :=
  ∀ ⦃N M⦄ ⦃req : Fin N → Values O⦄ (j : Fin N), Can S R J A V M req →
    Can S R J A V (M+D) (add O req j F)

theorem Adds.map (p : Adds S R J A V L F₁) (e : ∀ x, F₁ x = F₂ x) :
    Adds S R J A V L F₂ := fun _ _ _ j a => add_eq (p j a) e

theorem Adds.mono (p : Adds S R J A V L F) (le : L ≤ M) :
    Adds S R J A V M F := fun _ _ _ j a => (p j a).mono (Nat.add_le_add_left le _)

theorem inactive (h : ∀ x, F x = (O x).A.one) :
    Adds S R J A V L F := fun _ _ _ j a => (add_one a j h).mono (Nat.le_add_right _ _)

theorem Adds.mul (p : Adds S R J A V L F₁) (q : Adds S R J A V M F₂)
    (e : ∀ x, (O x).A.mul (F₁ x) (F₂ x) = F x) :
    Adds S R J A V (L+M) F := by
  intro N t req j a
  rw [← Nat.add_assoc]
  exact add_fuse (q j (p j a)) e

theorem spelling (all : ∀ t, Adds S R J A V L (letter place (Y₀ t) bit))
    (w : PositiveWord a) :
    Adds S R J A V (w.length*L) (letter place (evalPositive T Y₀ w) bit) := by
  induction w with
  | nil => exact inactive (letter_one _ _)
  | cons i w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (all i).mul ih (letter_mul _ _ _ _)

def bound (c : Nat) := (2+c)*2
def cap (K c : Nat) := K^bound c
def perRequest (K c w : Nat) := K^c*letterCost (cap K c) w

theorem Scheme.letters {ι : Type} {D : Fin r → ι → Bool}
    {red : Fin Q → Values O}
    (s₀ : Scheme K gen lab J A I I') (sch : Projective.Schreier)
    (big : 2 ≤ K) (recWidth : B ≤ K^s) (keys : q ≤ K^s) (table : h ≤ d*ceilLog K)
    (simple : SimpleQuotients.NonabelianSimple T) (ready : ModelProbes.Ready T K c Y₀)
    (ore : Mixed.Ore T) (cls : ClassWidth v)
    (sol : Solution S R J (Rest J A) red V) (id : Prepare.Identity J (Rest J A) red)
    (stock : Stock (context S J (Rest J A) red V H) place Y₀ D) (record : Record J D B)
    (w : Wire D h (fun x => bit x = true)) (z : Fin m) :
    Adds S R J A (copies V (Operands.count K H c v d s)) (perRequest K c (width I))
      (letter place z bit) := by
  have data : ∃ C, C ≤ K^c ∧ Mixed.Data T Y₀ C := by
    obtain ⟨_,_,_,_,model⟩ := ready
    exact model.reader
  obtain ⟨C,le,p⟩ := data
  have fit : Operands.trials K a ≤ cap K c := by
    have t := Operands.capacity big (Nat.le_trans p.count le) 0
    rw [Operands.extent,Nat.zero_add] at t
    exact t
  obtain ⟨u,size,eq⟩ := p.spell z
  rw [← eq]
  refine Adds.mono (spelling ?_ u) (Nat.mul_le_mul_right _ (Nat.le_trans size le))
  intro l
  obtain ⟨ξ,η,t,h,pkg⟩ := Operands.commutator big recWidth keys table simple ready ore cls
    sch s₀.joint s₀.cat s₀.fam sol id stock record w l
  exact fun _ _ _ j batch => push_letter s₀ pkg h batch j fit

end

end SWP.Restore
