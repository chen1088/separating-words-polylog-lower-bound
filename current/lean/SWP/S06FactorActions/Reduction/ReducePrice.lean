import SWP.S06FactorActions.Reduction.ReduceJoint

/-! # Passing an identity for padded permutations back to smaller degrees -/

namespace SWP.Reduce
open SWP.PositiveWalk SWP.Counting

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
open SWP.Schedule (Model Step rounds)
open SWP.Earlier (Orbit Catalogue)
variable {a b c d e f h k m n p q r s t u v B C L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {steps : List Step} {O : Fin b → Orbit G steps} {i j : Nat}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}
open SWP.Growth (QuasiBound)
variable {S : Fin 2 → Fin n} {Δ : Nat}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.EdgeRead (Generated)
variable {Y : Fin b → Fin 2 → Fin m}

def extend (le : r ≤ k) (s : Table (Fin r)) : Table (Fin k) :=
  fun x a => pad le (fun y => s y a) x

theorem fixed (le : r ≤ k) (s : Table (Fin r)) (a) (x : Fin k) (far : ¬ x.val < r) :
    extend le s x a = x := by rw [extend,pad,dite_eq_right far]

theorem on_image (le : r ≤ k) (s : Table (Fin r)) (x) (a) :
    extend le s (Fin.castLE le x) a = Fin.castLE le (s x a) :=
  pad_active le _ _

theorem extend_perm (le : r ≤ k) (p : PermTable s₀) : PermTable (extend le s₀) := by
  intro a
  refine ⟨Transport.pad_inj le (p a).1,?_⟩
  intro x
  by_cases far : x.val < r
  · obtain ⟨y,h⟩ := (p a).2 ⟨x.val,far⟩
    exact ⟨Fin.castLE le y,(on_image _ _ _ _).trans (congrArg (Fin.castLE le) h)⟩
  exact ⟨x,fixed _ _ _ _ far⟩

def Enlarged (k : Nat) (C : ∀ d, Table (Fin d) → Prop) (m) (u : Table (Fin m)) :=
  m = k ∧ ∃ d, ∃ s : Table (Fin d), ∃ le : d ≤ m, C d s ∧
    ∀ x a, u x a = extend le s x a

end

section
open SWP.Support (Action)
open SWP.CosetWords (Whole)
variable {n k r d : Nat} {G : FinGroup n} {S : Fin 2 → Fin n} {C : ∀ d, Table (Fin d) → Prop}
  {t : Table (Fin d)} {F : Action G r}

/-! ## Joint realizations of arbitrary bounded permutation families -/

/-- Every subcollection of the degree-k permutation tables has a finite
joint realization. The index type can be empty. -/
theorem same_degree (same : ∀ d t, C d t → d = k) (perm : ∀ d t, C d t → PermTable t) :
    ∃ n, ∃ G : FinGroup n, ∃ S, Jointly G S C := by
  classical
  obtain ⟨b,row,_,allRows⟩ := Gain.vectors k k
  obtain ⟨m,pair,_,allPairs⟩ := Gain.vectors b 2
  let tab : Fin m → Table (Fin k) := fun i x a => row (pair i (ix a)) x
  obtain ⟨f,ls⟩ := Section.enumerate (fun i => C k (tab i))
  apply finite same (fun i => tab (f i)) ls.valid (fun i => perm _ _ (ls.valid i))
  intro u hu
  obtain ⟨g,hg⟩ := CosetWords.finite_selection
    (fun j z => ∀ x, row z x = u x (letter j)) (fun j => allRows _)
  obtain ⟨i,hi⟩ := allPairs g
  have eq : tab i = u := by
    funext x a
    dsimp [tab]
    rw [hi,hg,letter_ix]
  obtain ⟨j,e⟩ := ls.cover i (by rwa [eq])
  exact ⟨j,fun x a => by rw [e,eq]⟩

theorem padded_joint (k : Nat) (perm : ∀ d t, C d t → PermTable t) :
    ∃ n, ∃ G : FinGroup n, ∃ S, Jointly G S (Enlarged k C) := by
  apply same_degree (k:=k) (fun _ _ p => p.1)
  rintro r u ⟨_,d,t,le,ht,e⟩
  have eq : u = extend le t := funext fun x => funext (e x)
  rw [eq]
  exact extend_perm le (perm _ _ ht)

/-- Signed products still fix the whole complement of a padded action. -/
theorem Tracks.outside (gen : EdgeRead.Generated G S) (le : d ≤ r)
    (p : Tracks F S (extend le t)) (g : Fin n) (x : Fin r) (out : ¬x.val < d) :
    F.act g x = x := by
  have fixes (i) : F.act (S i) x = x := (p i x).trans (fixed le t _ x out)
  obtain ⟨w,rfl⟩ := gen g
  induction w with
  | nil => exact F.one _
  | cons a w ih =>
    rw [evalWord_cons,F.mul,ih]
    unfold evalLetter
    split
    · exact fixes _
    have h := F.undo (S a.1) x
    rwa [fixes] at h

/-- Removing the fixed points preserves faithfulness. -/
theorem Tracks.restrict (gen : EdgeRead.Generated G S) (le : d ≤ r)
    (p : Tracks F S (extend le t)) :
    ∃ A : Action G d, Tracks A S t ∧ (Faithful F Whole → Faithful A Whole) := by
  have stays (g) (x : Fin d) : (F.act g (Fin.castLE le x)).val < d := by
    apply Classical.byContradiction
    intro out
    have e := F.inj g _ _ (p.outside gen le g _ out)
    exact out (by rw [e]; exact x.isLt)
  let f := fun g x => (⟨_,stays g x⟩ : Fin d)
  have move (g x) : Fin.castLE le (f g x) = F.act g (Fin.castLE le x) := rfl
  have one (x) : f G.one x = x := Transport.reflect ((move _ _).trans (F.one _))
  have mul (g h x) : f (G.mul g h) x = f g (f h x) := by
    apply Transport.reflect (le:=le)
    rw [move,move,move,F.mul]
  refine ⟨⟨f,one,mul⟩,?_,?_⟩
  · intro i x
    exact Transport.reflect ((move _ _).trans ((p i _).trans (on_image le t x _)))
  intro faith g _ h
  apply faith g trivial
  intro x
  by_cases inside : x.val < d
  · let y : Fin d := ⟨_,inside⟩
    exact (move g y).symm.trans (congrArg (Fin.castLE le) (h y))
  exact p.outside gen le _ _ inside

theorem Jointly.compress (j : Jointly G S (Enlarged k C)) (small : Small k C) :
    Jointly G S C := by
  refine ⟨j.generated,?_,?_⟩
  · intro d t ht
    have le := small _ _ ht
    obtain ⟨A,h⟩ := j.represents k (extend le t) ⟨rfl,d,t,le,ht,fun _ _ => rfl⟩
    obtain ⟨B,hb,_⟩ := h.restrict j.generated le
    exact ⟨B,hb⟩
  intro x h
  apply j.separates
  intro m r T F π w
  obtain ⟨u,⟨_,d,t,le,ht,e⟩,p⟩ := w.table
  have eq : u = extend le t := funext fun x => funext (e x)
  rw [eq] at p
  obtain ⟨A,hA,inj⟩ := p.restrict (w.generated j) le
  exact h A π ⟨w.onto,inj w.faithful,t,ht,hA⟩

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
open SWP.Schedule (Model Step rounds)
open SWP.Earlier (Orbit Catalogue)
variable {a b c d e f h k m n p q r s t u v B C L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {steps : List Step} {O : Fin b → Orbit G steps} {i j : Nat}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}
open SWP.Growth (QuasiBound)
variable {S : Fin 2 → Fin n} {Δ : Nat}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.EdgeRead (Generated)
variable {Y : Fin b → Fin 2 → Fin m}

/-! ## The exact root data required by the permutation reduction -/

def Supply (G : FinGroup n) (S : Fin 2 → Fin n) (C : ∀ d, Table (Fin d) → Prop)
    (k L : Nat) :=
  ∃ A B : Nat → List Model, ∃ b, ∃ O : Fin b → Orbit G (rounds A B (DyadicCalendar.rounds k)),
    Covered G S C k A B ∧ Catalogue O ∧ Seed O S L

def Roots (C : ∀ d, Table (Fin d) → Prop) (k L : Nat) :=
  ∀ {n} {G : FinGroup n} {S}, Jointly G S C → Supply G S C k L

theorem reduced (big : 2 ≤ k) (degree : k ≤ 2^r) (delta : 0 < Δ)
    (input : Series.ProductInput) (small : Small k cases₀) (joint : Jointly G S cases₀)
    (data : Supply G S cases₀ k (bound C r Δ)) :
    Result cases₀ (bound (90+C) r Δ) := by
  obtain ⟨A,B,b,O,cov,cat,root⟩ := data
  exact (common big degree delta input (joint.assignments small cov)
    cat root (Nat.le_refl _)).result joint.represents

theorem all_tables (big : 2 ≤ k) (degree : k ≤ 2^r) (delta : 0 < Δ)
    (input : Series.ProductInput) (data : Roots (atDegree k) k (bound C r Δ)) :
    ∃ u v : Word, SIdentity k u v ∧ SWP.Balanced u v ∧ u.length = v.length ∧
      u.length ≤ bound (90+C) r Δ := by
  obtain ⟨n,G,S,j⟩ := universal k
  have small : Small k (atDegree k) := fun _ _ h => Nat.le_of_eq h.1
  exact (reduced big degree delta input small j (data j)).universal (fun _ h => ⟨rfl,h⟩)

end

section
open SWP.Support (Action)
open SWP.CosetWords (Whole)
variable {n m r : Nat} {G : FinGroup n} {T : FinGroup m} {S : Fin 2 → Fin n} {Y : Fin 2 → Fin m}
  {C : ∀ d, Table (Fin d) → Prop} {t : Table (Fin r)} {F : Action G r} {A : Action T r}

/-! ## Transition groups of members of the collection -/

/-- Two realizations of a table agree on all signed words. -/
theorem Tracks.compare (p : Tracks F S t) (q : Tracks A Y t) (w : SignedWord 2) (x : Fin r) :
    F.act (evalWord G S w) x = A.act (evalWord T Y w) x := by
  induction w with
  | nil => exact (F.one x).trans (A.one x).symm
  | cons a w ih =>
    rw [evalWord_cons,evalWord_cons,F.mul,A.mul,ih]
    unfold evalLetter
    split
    · rw [p,q]
    apply F.inj (S a.1)
    rw [F.redo,p,← q,A.redo]

/-- A joint realization maps onto every faithful transition group of
every member. Thus the diameter parameter can be defined directly on
the original tables, independently of the joint group. -/
theorem Jointly.projects (j : Jointly G S C) (ht : C r t)
    (p : Tracks A Y t) (gen : EdgeRead.Generated T Y) (faith : Faithful A Whole) :
    ∃ π, SimpleQuotients.Epi G T π ∧ ∀ i, π (S i) = Y i := by
  obtain ⟨F,h⟩ := j.represents _ _ ht
  obtain ⟨w,eq⟩ := CosetWords.finite_selection (fun g w => evalWord G S w = g) j.generated
  let π := fun g => evalWord T Y (w g)
  have read (g x) : A.act (π g) x = F.act g x := by
    unfold π
    rw [← h.compare p,eq]
  have inj (g b) (e : ∀ x, A.act g x = A.act b x) : g = b := by
    have z : T.mul (T.inv g) b = T.one := by
      apply faith _ trivial
      intro x
      rw [A.mul,← e,A.undo]
    calc
      g = T.mul g (T.mul (T.inv g) b) := by rw [z,T.mul_one]
      _ = b := by rw [← T.mul_assoc,T.mul_inv,T.one_mul]
  refine ⟨π,⟨?_,?_⟩,?_⟩
  · intro g b
    apply inj
    intro x
    rw [read,A.mul,read,read,F.mul]
  · intro g
    obtain ⟨v,rfl⟩ := gen g
    exact ⟨evalWord G S v,inj _ _ (fun x => (read _ x).trans (h.compare p _ _))⟩
  intro i
  exact inj _ _ (fun x => (read _ x).trans ((h i x).trans (p i x).symm))

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
open SWP.Schedule (Model Step rounds)
open SWP.Earlier (Orbit Catalogue)
variable {a b c d e f h k m n p q r s t u v B C L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y z g : Fin n} {π : Fin n → Fin m} {steps : List Step} {O : Fin b → Orbit G steps} {i j : Nat}
  {P V : PositiveWord a}
open SWP.ExtraCalls (Balanced)
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}
open SWP.Growth (QuasiBound)
variable {S : Fin 2 → Fin n} {Δ : Nat}
variable {s₀ : Table (Fin r)} {cases₀ : ∀ d, Table (Fin d) → Prop}
open SWP.EdgeRead (Generated)
variable {Y : Fin b → Fin 2 → Fin m}

/-! ## Preserving the free diameter parameter through all levels of the root -/

theorem tree (degree : k ≤ 2^r) (delta : 0 < Δ) (init : L ≤ bound c r Δ)
    (rate : M ≤ k^e) (depth : d ≤ t*r) :
    L*M^d ≤ bound (c+e*t) r Δ := by
  have u : M^d ≤ QuasiBound (e*t) r := by
    have le := Nat.le_trans rate (Nat.pow_le_pow_left degree e)
    apply Nat.le_trans (Nat.pow_le_pow_left le d)
    apply Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))) depth)
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc r e,
      Nat.mul_comm r e,exchange_factors]
    exact Nat.le_refl _
  apply Nat.le_trans (Nat.mul_le_mul init u)
  rw [bound,bound,Nat.mul_assoc,Nat.mul_comm (Δ^c),← Nat.mul_assoc]
  unfold QuasiBound
  rw [← Nat.pow_add,← Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right delta (Nat.le_add_right _ _))

theorem Supply.mono (p : Supply G S cases₀ k L) (le : L ≤ M) : Supply G S cases₀ k M := by
  obtain ⟨A,B,b,O,cov,cat,P,V,ne,h,c,a⟩ := p
  exact ⟨A,B,b,O,cov,cat,P,V,ne,h,Nat.le_trans c le,a⟩

end

end SWP.Reduce
