import SWP.S03GroupWords.SimpleGroups.SupportSize

/-! # Counting images and encoding pairs of group elements -/

namespace SWP.Extract

open SWP.PositiveWalk SWP.Counting SWP.Pure
variable {n m d k j s : Nat} {x : Fin n} {i : Fin d}

def extend {X : Fin (s+1) → Type} (xs : ∀ i : Fin s, X i.castSucc)
    (x : X (Fin.last s)) (i : Fin (s+1)) : X i :=
  if h : i.val < s then
    (show (⟨i.val,h⟩ : Fin s).castSucc = i from Fin.ext rfl) ▸ xs ⟨i.val,h⟩
  else
    (show Fin.last s = i from Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h)
      (Nat.le_of_lt_succ i.isLt))) ▸ x

theorem old {X : Fin (s+1) → Type} (xs : ∀ i : Fin s, X i.castSucc)
    (x : X (Fin.last s)) (i : Fin s) : extend (X:=X) xs x i.castSucc = xs i := by
  rw [extend,dite_eq_left (show i.castSucc.val < s from i.isLt)]; rfl

theorem last {X : Fin (s+1) → Type} (xs : ∀ i : Fin s, X i.castSucc)
    (x : X (Fin.last s)) : extend (X:=X) xs x (Fin.last s) = x := by
  rw [extend,dite_eq_right (show ¬(Fin.last s).val < s from Nat.lt_irrefl s)]

theorem choose {X : Fin s → Type} (P : ∀ i, X i → Prop) (all : ∀ i, ∃ x, P i x) :
    ∃ f : ∀ i, X i, ∀ i, P i (f i) := by
  induction s with
  | zero => exact ⟨(fun i => nomatch i),fun i => nomatch i⟩
  | succ s ih =>
    obtain ⟨x,hx⟩ := all (Fin.last s)
    obtain ⟨f,hf⟩ := ih (X:=fun i => X i.castSucc) (fun i => P i.castSucc)
      (fun i => all i.castSucc)
    refine ⟨extend (X:=X) f x,?_⟩
    intro i
    rcases Coord.split i with rfl | ⟨j,rfl⟩
    · rw [last]; exact hx
    · rw [old]; exact hf j

theorem max_at (f : Fin n → Nat) (x : Fin n) : ∃ i, ∀ j, f j ≤ f i := by
  induction n with
  | zero => exact nomatch x
  | succ n ih =>
    by_cases pos : 0 < n
    · obtain ⟨i,hi⟩ := ih (fun j => f j.castSucc) ⟨0,pos⟩
      rcases Nat.le_total (f i.castSucc) (f (Fin.last n)) with l | l
      · refine ⟨Fin.last n,?_⟩
        intro j
        rcases Coord.split j with rfl | ⟨k,rfl⟩
        · exact Nat.le_refl (f (Fin.last n))
        · exact Nat.le_trans (hi k) l
      · refine ⟨i.castSucc,?_⟩
        intro j
        rcases Coord.split j with rfl | ⟨k,rfl⟩
        · exact l
        · exact hi k
    · refine ⟨Fin.last n,?_⟩
      intro j
      rcases Coord.split j with rfl | ⟨k,rfl⟩
      · exact Nat.le_refl _
      · exact (pos (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)).elim

section

open SWP.SimpleQuotients (Image)
variable {Y : Cell n}

def project (f : Fin n → Fin m) (Y : Cell n) : Cell m :=
  ⟨Image f Y.has,inferInstance⟩

end

end SWP.Extract

namespace SWP.Batch

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Extract (Cell project)
open SWP.Probability (sumFin)

section

variable {n m a : Nat} {P : Fin n → Nat → Prop} {U : Cell n} {X Y : Cell m} {x : Fin a}
  {g h : Fin n}

def slice (U : Cell n) (f : Fin n → Fin m) (x : Fin m) : Cell n :=
  ⟨fiber U.has f x,inferInstance⟩

/-- Count distinct pairs, eliminating multiple representatives for the
same pair before either summation. -/
theorem pairs (U : Cell n) (f : Fin n → Fin m) (g : Fin n → Fin a) :
    sumFin m (fun i => (project g (slice U f i)).size) =
    sumFin a (fun j => (project f (slice U g j)).size) := by
  unfold Cell.size coreCard
  rw [Probability.sumFin_swap]
  apply Probability.sumFin_congr
  intro j
  apply Probability.sumFin_congr
  intro i
  apply indicator
  constructor
  · rintro ⟨x,⟨hx,hi⟩,hj⟩
    exact ⟨x,⟨hx,hj⟩,hi⟩
  · rintro ⟨x,⟨hx,hj⟩,hi⟩
    exact ⟨x,⟨hx,hi⟩,hj⟩

theorem compare (U : Cell n) (f : Fin n → Fin m) (g : Fin n → Fin a)
    (X : Cell m) (Y : Cell a) {p q : Nat}
    (low : ∀ i, X.has i → p ≤ (project g (slice U f i)).size)
    (contains : ∀ x, U.has x → Y.has (g x))
    (high : ∀ j, Y.has j → (project f (slice U g j)).size ≤ q) :
    X.size * p ≤ Y.size * q := by
  rw [Nat.mul_comm,Nat.mul_comm Y.size]
  unfold Cell.size coreCard
  rw [← Probability.sumFin_mul_const,← Probability.sumFin_mul_const]
  apply Nat.le_trans (m:=sumFin m (fun i => (project g (slice U f i)).size))
  · apply Probability.sumFin_mono
    intro i
    by_cases h : X.has i
    · rw [ite_eq_left h,Nat.mul_one]; exact low i h
    · rw [ite_eq_right h,Nat.mul_zero]; exact Nat.zero_le _
  rw [pairs]
  apply Probability.sumFin_mono
  intro j
  by_cases h : Y.has j
  · rw [ite_eq_left h,Nat.mul_one]; exact high j h
  rw [ite_eq_right h,Nat.mul_zero]
  apply Nat.le_of_eq
  apply card_zero
  rintro _ ⟨x,⟨hx,hj⟩,_⟩
  exact h (hj ▸ contains x hx)

theorem branches (U : Cell n) (f : Fin n → Fin m) (g : Fin n → Fin a)
    (q : Nat) (high : ∀ j, (project f (slice U g j)).size ≤ q) :
    (project f U).size ≤ (project g U).size*q := by
  rw [← Nat.mul_one (project f U).size]
  refine compare U f g (project f U) (project g U) ?_ (fun x hx => ⟨x,hx,rfl⟩) (fun j _ => high j)
  rintro _ ⟨x,hx,rfl⟩
  exact card_pos (P:=(project g (slice U f (f x))).has) (i:=g x) ⟨x,⟨hx,rfl⟩,rfl⟩

theorem empty_upper (U : Cell n) (f : Fin n → Fin m)
    (same : ∀ g h, U.has g → U.has h → f g = f h) : (project f U).size ≤ 1 := by
  rcases casesOf U.has with ⟨g,hg⟩|no
  · apply Nat.le_of_eq
    apply card_single (f g)
    intro x
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact same h g hh hg
    · intro eq; exact ⟨g,hg,eq.symm⟩
  · have h := card_zero (P:=(project f U).has) (by rintro _ ⟨i,hi,_⟩; exact no i hi)
    exact Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)

end

end SWP.Batch

namespace SWP.Gain

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Extract (Cell project)
open SWP.Extract (pack unpack)
variable {n m d a b k v i j e : Nat} {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W]
  {D h z prev : W}

variable {G : FinGroup n} {J : FinGroup m} {x : Fin k → Fin d} {g : Fin n} {V : Cell n}

section

theorem decode (z : Fin (n*m)) : ∃ i j, pack i j = z := by
  induction n with
  | zero => exact Fin.elim0 (Fin.cast (Nat.zero_mul m) z)
  | succ n prev =>
    by_cases h : z.val < n*m
    · obtain ⟨i,j,e⟩ := prev ⟨z.val,h⟩
      have ev := congrArg Fin.val e
      exact ⟨i.castSucc,j,Fin.ext ev⟩
    have le := Nat.le_of_not_gt h
    have e := Nat.sub_add_cancel le
    have lt : z.val-n*m < m := by
      apply Nat.lt_of_not_ge
      intro bad
      apply Nat.not_le_of_gt z.isLt
      refine Nat.le_trans (Nat.le_of_eq ((Nat.succ_mul n m).trans (Nat.add_comm _ _))) ?_
      exact Nat.le_trans (Nat.add_le_add_right bad _) (Nat.le_of_eq e)
    exact ⟨Fin.last n,⟨_,lt⟩,Fin.ext ((Nat.add_comm _ _).trans e)⟩

set_option genInjectivity false in
structure Pair (n m : Nat) where
  left : Fin (n*m) → Fin n
  right : Fin (n*m) → Fin m
  recover : ∀ z, pack (left z) (right z) = z

theorem pairs (n m : Nat) : Nonempty (Pair n m) := by
  obtain ⟨f,ok⟩ := CosetWords.finite_selection (fun z (v : Fin n × Fin m) => pack v.1 v.2 = z) (by
    intro z
    obtain ⟨i,j,e⟩ := decode z
    exact ⟨(i,j),e⟩)
  exact ⟨⟨fun z => (f z).1,fun z => (f z).2,ok⟩⟩

namespace Pair

variable (D : Pair n m)

theorem fst (i : Fin n) (j : Fin m) : D.left (pack i j) = i := (unpack (D.recover _)).1

theorem snd (i : Fin n) (j : Fin m) : D.right (pack i j) = j := (unpack (D.recover _)).2

theorem inj {x y : Fin (n*m)} (hl : D.left x = D.left y) (hr : D.right x = D.right y) :
    x = y :=
  (D.recover _).symm.trans (by rw [hl,hr,D.recover])

def table (G : FinGroup n) (J : FinGroup m) : FinGroup (n*m) where
  mul x y := pack (G.mul (D.left x) (D.left y)) (J.mul (D.right x) (D.right y))
  one := pack G.one J.one
  inv x := pack (G.inv (D.left x)) (J.inv (D.right x))
  mul_assoc x y z := by rw [D.fst,D.snd,D.fst,D.snd,G.mul_assoc,J.mul_assoc]
  mul_one x := by rw [D.fst,D.snd,G.mul_one,J.mul_one,D.recover]
  one_mul x := by rw [D.fst,D.snd,G.one_mul,J.one_mul,D.recover]
  mul_inv x := by rw [D.fst,D.snd,G.mul_inv,J.mul_inv]
  inv_mul x := by rw [D.fst,D.snd,G.inv_mul,J.inv_mul]

theorem left_hom (G : FinGroup n) (J : FinGroup m) :
    KernelTests.Hom (D.table G J) G D.left := fun _ _ => D.fst _ _

theorem right_hom (G : FinGroup n) (J : FinGroup m) :
    KernelTests.Hom (D.table G J) J D.right := fun _ _ => D.snd _ _

theorem mul (G : FinGroup n) (J : FinGroup m) (i j : Fin n) (a b : Fin m) :
    (D.table G J).mul (pack i a) (pack j b) = pack (G.mul i j) (J.mul a b) := by
  change pack (G.mul (D.left _) (D.left _)) (J.mul (D.right _) (D.right _)) = _
  rw [D.fst,D.fst,D.snd,D.snd]

end Pair

end

theorem tuples (V : Cell n) (f : Fin n → Fin k → Fin d)
    (sep : ∀ a b, V.has a → V.has b → (∀ i, f a i = f b i) → a = b) : V.size ≤ d^k := by
  have h : ∀ U : Cell n, U.size ≤ (project (fun i => i) U).size :=
    fun U => card_mono fun i hi => ⟨i,hi,rfl⟩
  induction k generalizing V with
  | zero =>
    exact Nat.le_trans (h _) (Batch.empty_upper _ _ (fun a b ha hb =>
      sep a b ha hb (fun i => i.elim0)))
  | succ k ih =>
    let g := fun a => f a (Fin.last k)
    have step (j) : (project (fun i => i) (Batch.slice V g j)).size ≤ d^k := by
      refine Nat.le_trans (card_mono (Q:=(Batch.slice V g j).has) ?_)
        (ih _ (fun a i => f a i.castSucc) ?_)
      · rintro _ ⟨a,ha,rfl⟩; exact ha
      intro a b ha hb eq
      apply sep _ _ ha.1 hb.1
      intro i
      rcases Coord.split i with rfl|⟨i,rfl⟩
      · exact ha.2.trans hb.2.symm
      exact eq i
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (h _) (Nat.le_trans (Batch.branches V _ g _ step)
      (Nat.mul_le_mul_right _ (coreCard_le_n _)))

end SWP.Gain
