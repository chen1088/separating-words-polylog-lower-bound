import SWP.S04Periods.DivisorSquares
import SWP.S03GroupWords.Permutations.BlockSystems

/-! # Counting decidable subsets of a finite domain

Use the existing natural-weight cardinality throughout. All choices
are finite, and equality of subsets is only used pointwise.
-/

namespace SWP.Counting

section
open SWP.PositiveWalk SWP.Probability
variable {n m : Nat}

/-- Finite existential test, using the universal test in the negative branch. -/
def existsDec (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ i, P i) :=
  if h : ∀ i, ¬P i then .isFalse (fun ⟨i,hi⟩ => h i hi)
  else .isTrue ((Coord.finite_cases P (fun _ => Decidable.em _)).elim id (fun t => (h t).elim))

theorem casesOf (P : Fin n → Prop) [DecidablePred P] :
    (∃ i, P i) ∨ ∀ i, ¬P i := Coord.finite_cases P (fun _ => Decidable.em _)

theorem indicator {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0 : Nat) = (if Q then 1 else 0) := by
  by_cases p : P
  · rw [ite_eq_left p,ite_eq_left (h.mp p)]
  · rw [ite_eq_right p,ite_eq_right (fun q => p (h.mpr q))]

variable {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]

theorem card_congr (h : ∀ i, P i ↔ Q i) : coreCard P = coreCard Q :=
  sumFin_congr (fun i => indicator (h i))

theorem card_mono (h : ∀ i, P i → Q i) : coreCard P ≤ coreCard Q := by
  apply sumFin_mono
  intro i
  by_cases p : P i
  · rw [ite_eq_left p,ite_eq_left (h i p)]
  · rw [ite_eq_right p]; exact Nat.zero_le _

theorem card_zero (h : ∀ i, ¬P i) : coreCard P = 0 := by
  have h' : coreCard P = sumFin n (fun _ => 0) := sumFin_congr (fun i => ite_eq_right (h i))
  rw [h',sumFin_const,Nat.mul_zero]

theorem card_full (h : ∀ i, P i) : coreCard P = n := by
  have h' : coreCard P = sumFin n (fun _ => 1) := sumFin_congr (fun i => ite_eq_left (h i))
  rw [h',sumFin_const,Nat.mul_one]

theorem card_single (x : Fin n) (h : ∀ i, P i ↔ i = x) : coreCard P = 1 := by
  apply Eq.trans _ (sumFin_delta x 1)
  apply sumFin_congr
  intro i
  exact indicator ⟨fun t => ((h i).mp t).symm,fun e => (h i).mpr e.symm⟩

theorem card_pos {i : Fin n} (h : P i) : 0 < coreCard P := by
  apply Nat.le_trans (Nat.le_of_eq (sumFin_delta i 1).symm)
  apply sumFin_mono
  intro j
  by_cases eq : i = j
  · rw [ite_eq_left eq,← eq,ite_eq_left h]
  · rw [ite_eq_right eq]; exact Nat.zero_le _

theorem card_witness (h : 0 < coreCard P) : ∃ i, P i :=
  (casesOf P).elim id (fun none => (Nat.ne_of_gt h (card_zero none)).elim)

theorem card_split (sub : ∀ i, Q i → P i) :
    coreCard Q + coreCard (fun i => P i ∧ ¬Q i) = coreCard P := by
  unfold coreCard
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  by_cases q : Q i
  · rw [ite_eq_left q,ite_eq_right (fun h => h.2 q),ite_eq_left (sub i q)]
  · rw [ite_eq_right q,Nat.zero_add]
    exact indicator ⟨fun h => h.1,fun h => ⟨h,q⟩⟩

theorem card_lt {i : Fin n} (sub : ∀ x, P x → Q x) (hi : Q i) (miss : ¬P i) :
    coreCard P < coreCard Q :=
  Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (card_pos (P:=fun j => Q j ∧ ¬P j)
    (i:=i) ⟨hi,miss⟩)) (card_split sub)

theorem card_of_equal (sub : ∀ x, P x → Q x) (eq : coreCard P = coreCard Q) (x : Fin n)
    (hx : Q x) : P x := by
  by_cases p : P x
  · exact p
  · exact (Nat.ne_of_lt (card_lt sub hx p) eq).elim

theorem card_reindex (f : FinBij n) (h : ∀ i, P (f.toFun i) ↔ Q i) :
    coreCard P = coreCard Q := by
  unfold coreCard
  rw [← sumFin_bijection f]
  exact sumFin_congr (fun i => indicator (h i))

def fiber (P : Fin n → Prop) (f : Fin n → Fin m) (j : Fin m) (x : Fin n) :=
  P x ∧ f x = j

instance fiberDec (P : Fin n → Prop) [DecidablePred P] (f : Fin n → Fin m) (j : Fin m) :
    DecidablePred (fiber P f j) := fun x => inferInstanceAs (Decidable (P x ∧ f x = j))

theorem fiber_count (P : Fin n → Prop) [DecidablePred P] (f : Fin n → Fin m) :
    sumFin m (fun j => coreCard (fiber P f j)) = coreCard P := by
  unfold coreCard
  rw [Probability.sumFin_swap]
  apply sumFin_congr
  intro i
  by_cases pi : P i
  · rw [ite_eq_left pi]
    apply Eq.trans _ (sumFin_delta (f i) 1)
    exact sumFin_congr (fun j => indicator ⟨fun h => h.2,fun e => ⟨pi,e⟩⟩)
  · rw [ite_eq_right pi]
    exact card_zero (P:=fun j => fiber P f j i) (fun _ t => pi t.1)

theorem fiber_constant {Q : Fin m → Prop} [DecidablePred Q] {c : Nat}
    (f : Fin n → Fin m) (maps : ∀ i, P i → Q (f i))
    (size : ∀ j, Q j → coreCard (fiber P f j) = c) :
    coreCard P = c * coreCard Q := by
  rw [← fiber_count P f]
  unfold coreCard
  rw [← sumFin_mul_const]
  apply sumFin_congr
  intro j
  by_cases q : Q j
  · rw [ite_eq_left q,Nat.mul_one]
    exact size j q
  · rw [ite_eq_right q,Nat.mul_zero]
    exact card_zero (P:=fiber P f j) (fun i h => q (h.2 ▸ maps i h.1))

end

section
open SWP.PositiveWalk
open SWP.Support (Action)
variable {n m k : Nat} {G : FinGroup n} {A : Action G m} {H : Fin n → Prop} {x y z : Fin m}
  {g : Fin n}

/-! ## Orbit divisibility without a choice of orbit representatives

For an action restricted to H, if each stabilizer on an invariant
subset has order dividing k, then the order of H divides k times the
subset size. The proof removes one nonempty orbit at a time.
-/

theorem mul_mem (h : FiniteSubgroup G H) (hg : H g) (u : Fin n) :
    H (G.mul g u) ↔ H u := by
  refine ⟨?_,h.2.1 _ _ hg⟩
  intro hgu
  have e := h.2.1 _ _ (h.2.2 g hg) hgu
  rwa [← G.mul_assoc,G.inv_mul,G.one_mul] at e

def Orbit (A : Action G m) (H : Fin n → Prop) (x y : Fin m) : Prop :=
  ∃ g, H g ∧ A.act g x = y

def Stab (A : Action G m) (H : Fin n → Prop) (x : Fin m) (g : Fin n) : Prop :=
  H g ∧ A.act g x = x

instance orbitDec (A : Action G m) (H : Fin n → Prop) [DecidablePred H] (x : Fin m) :
    DecidablePred (Orbit A H x) :=
  fun y => existsDec (fun g => H g ∧ A.act g x = y)

instance stabDec (A : Action G m) (H : Fin n → Prop) [DecidablePred H] (x : Fin m) :
    DecidablePred (Stab A H x) :=
  fun g => inferInstanceAs (Decidable (H g ∧ A.act g x = x))

theorem stabilizer (A : Action G m) (h : FiniteSubgroup G H) (x : Fin m) :
    FiniteSubgroup G (Stab A H x) := by
  refine ⟨⟨h.1,A.one _⟩,?_,?_⟩
  · rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨h.2.1 _ _ ha hb,by rw [A.mul,eb,ea]⟩
  · rintro a ⟨ha,ea⟩
    have e := A.undo a x
    rw [ea] at e
    exact ⟨h.2.2 _ ha,e⟩

theorem orbit_self (A : Action G m) (h : FiniteSubgroup G H) (x : Fin m) :
    Orbit A H x x := ⟨G.one,h.1,A.one _⟩

theorem orbit_move (h : FiniteSubgroup G H) (hg : H g) :
    Orbit A H x (A.act g y) ↔ Orbit A H x y := by
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨G.mul (G.inv g) a,h.2.1 _ _ (h.2.2 _ hg) ha,by rw [A.mul,e,A.undo]⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨G.mul g a,h.2.1 _ _ hg ha,by rw [A.mul,e]⟩

variable [DecidablePred H]

theorem orbit_fiber (h : FiniteSubgroup G H) (xy : Orbit A H x y) :
    coreCard (fiber H (fun a => A.act a x) y) = coreCard (Stab A H x) := by
  obtain ⟨g,hg,e⟩ := xy
  apply card_reindex (mulLeftBij G g)
  intro u
  change (H (G.mul g u) ∧ A.act (G.mul g u) x = y) ↔ _
  rw [A.mul,← e]
  exact ⟨fun t => ⟨(mul_mem h hg u).mp t.1,A.inj g _ _ t.2⟩,
    fun t => ⟨(mul_mem h hg u).mpr t.1,congrArg (A.act g) t.2⟩⟩

theorem orbit_stabilizer (A : Action G m) (h : FiniteSubgroup G H) (x : Fin m) :
    coreCard H = coreCard (Stab A H x) * coreCard (Orbit A H x) :=
  fiber_constant (fun g => A.act g x) (fun g hg => ⟨g,hg,rfl⟩)
    (fun _ xy => orbit_fiber h xy)

def Stable (A : Action G m) (H : Fin n → Prop) (P : Fin m → Prop) :=
  ∀ g, H g → ∀ y, P y → P (A.act g y)

theorem orbit_divides (A : Action G m) (h : FiniteSubgroup G H)
    (P : Fin m → Prop) [DecidablePred P] (stable : Stable A H P)
    (localDvd : ∀ x, P x → coreCard (Stab A H x) ∣ k) :
    coreCard H ∣ k * coreCard P := by
  suffices aux : ∀ t, ∀ (P : Fin m → Prop) [DecidablePred P], coreCard P ≤ t →
      Stable A H P → (∀ x, P x → coreCard (Stab A H x) ∣ k) →
      coreCard H ∣ k * coreCard P from aux _ P (Nat.le_refl _) stable localDvd
  intro t
  induction t with
  | zero =>
    intro V inst le _ _
    rw [Nat.eq_zero_of_le_zero le,Nat.mul_zero]; exact Periods.dvd_zero _
  | succ t ih =>
    intro V inst le st dvd
    rcases casesOf V with ⟨x,hx⟩ | none
    · let W := fun y => V y ∧ ¬Orbit A H x y
      have sub : ∀ y, Orbit A H x y → V y := by
        rintro y ⟨g,hg,rfl⟩; exact st g hg x hx
      have sw : Stable A H W :=
        fun g hg y hy => ⟨st g hg y hy.1,fun e => hy.2 ((orbit_move h hg).mp e)⟩
      have lt : coreCard W < coreCard V := card_lt (P:=W) (fun _ e => e.1) hx
        (fun e => e.2 (orbit_self A h x))
      have small := ih W (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)) sw
        (fun y hy => dvd y hy.1)
      rw [← card_split sub,Nat.mul_add]
      refine Periods.dvd_add ?_ small
      obtain ⟨u,eq⟩ := dvd x hx
      refine ⟨u,?_⟩
      rw [eq,orbit_stabilizer A h x,Nat.mul_right_comm]
    · rw [card_zero none,Nat.mul_zero]; exact Periods.dvd_zero _

end

section
open SWP.PositiveWalk
open SWP.Support (Action)
variable {n m r : Nat} {G : FinGroup n} {T : FinGroup m} {A : Action G r} {U M : Fin n → Prop}
  {π : Fin n → Fin m}

/-! ## Stabilizers, transitive kernels and group orders

The source group may itself be a subgroup of a fixed multiplication
table. This lets the counting argument apply unchanged to stabilizers.
-/

def Faithful (A : Action G r) (U : Fin n → Prop) :=
  ∀ g, U g → (∀ x, A.act g x = x) → g = G.one

def Transitive (A : Action G r) (U : Fin n → Prop) :=
  ∀ x y, Orbit A U x y

def Abelian (G : FinGroup n) (M : Fin n → Prop) :=
  ∀ g h, M g → M h → G.mul g h = G.mul h g

def conjAction (G : FinGroup n) : Action G n :=
  ⟨conjugate G,conjugate_one G,conjugate_mul G⟩

structure Onto (G : FinGroup n) (U : Fin n → Prop) (T : FinGroup m) (π : Fin n → Fin m) : Prop where
  mul : ∀ a b, U a → U b → π (G.mul a b) = T.mul (π a) (π b)
  surj : ∀ t, ∃ g, U g ∧ π g = t

theorem cancel_left (T : FinGroup m) {x y z : Fin m} (e : T.mul x y = T.mul x z) : y = z := by
  have h := congrArg (T.mul (T.inv x)) e
  rwa [← T.mul_assoc,← T.mul_assoc,T.inv_mul,T.one_mul,T.one_mul] at h

theorem cancel_right (T : FinGroup m) {x y z : Fin m} (e : T.mul y x = T.mul z x) : y = z := by
  have h := congrArg (fun u => T.mul u (T.inv x)) e
  change T.mul (T.mul y x) (T.inv x) = T.mul (T.mul z x) (T.inv x) at h
  rwa [T.mul_assoc,T.mul_assoc,T.mul_inv,T.mul_one,T.mul_one] at h

theorem commuting (G : FinGroup n) (g t : Fin n) :
    conjugate G g t = t ↔ G.mul g t = G.mul t g := by
  unfold conjugate
  constructor
  · intro e
    apply cancel_right G (x:=G.inv g)
    rw [e,G.mul_assoc,G.mul_inv,G.mul_one]
  · intro e
    rw [e,G.mul_assoc,G.mul_inv,G.mul_one]

theorem fixed_centralizer (faith : Faithful A U) (tr : Transitive A M)
    (x : Fin r) {g : Fin n} (hg : Stab A U x g)
    (central : ∀ t, M t → G.mul g t = G.mul t g) : g = G.one := by
  apply faith g hg.1
  intro y
  obtain ⟨t,ht,rfl⟩ := tr x y
  rw [← A.mul,central t ht,A.mul,hg.2]

theorem corrected (hu : FiniteSubgroup G U) (sub : ∀ a, M a → U a)
    (tr : Transitive A M) (onto : Onto G U T π) (ker : ∀ a, M a → π a = T.one)
    (x : Fin r) : Onto G (Stab A U x) T π := by
  refine ⟨fun a b ha hb => onto.mul a b ha.1 hb.1,?_⟩
  intro t
  obtain ⟨g,hg,eg⟩ := onto.surj t
  obtain ⟨a,ha,ea⟩ := tr (A.act g x) x
  refine ⟨G.mul a g,⟨hu.2.1 _ _ (sub a ha) hg,by rw [A.mul,ea]⟩,?_⟩
  rw [onto.mul _ _ (sub a ha) hg,ker a ha,T.one_mul,eg]

theorem kernel_order [DecidablePred U] (hu : FiniteSubgroup G U) (onto : Onto G U T π) :
    coreCard U = coreCard (fiber U π T.one) * m := by
  have h (t : Fin m) : coreCard (fiber U π t) = coreCard (fiber U π T.one) := by
    obtain ⟨a,ha,rfl⟩ := onto.surj t
    apply card_reindex (mulLeftBij G a)
    intro x
    change (U (G.mul a x) ∧ π (G.mul a x) = π a) ↔ _
    constructor
    · rintro ⟨mem,e⟩
      have hx := (mul_mem hu ha x).mp mem
      refine ⟨hx,cancel_left T (x:=π a) ?_⟩
      rw [← onto.mul a x ha hx,e,T.mul_one]
    · rintro ⟨hx,e⟩
      exact ⟨(mul_mem hu ha x).mpr hx,by rw [onto.mul _ _ ha hx,e,T.mul_one]⟩
  rw [← fiber_count U π,Probability.sumFin_congr h,Probability.sumFin_const,Nat.mul_comm]

theorem quotient_dvd [DecidablePred U] (hu : FiniteSubgroup G U) (onto : Onto G U T π) :
    m ∣ coreCard U := by
  rw [kernel_order hu onto,Nat.mul_comm]; exact Nat.dvd_mul_right _ _

theorem regular [DecidablePred M] (hm : FiniteSubgroup G M) (sub : ∀ a, M a → U a)
    (faith : Faithful A U) (tr : Transitive A M) (ab : Abelian G M) (x : Fin r) :
    coreCard M = r := by
  have sing : coreCard (Stab A M x) = 1 := by
    apply card_single G.one
    intro g
    exact ⟨fun hg => fixed_centralizer faith tr x ⟨sub _ hg.1,hg.2⟩ (fun t ht => ab _ t hg.1 ht),
      fun e => by rw [e]; exact ⟨hm.1,A.one _⟩⟩
  rw [orbit_stabilizer A hm x,sing,card_full (tr x),Nat.one_mul]

theorem faithful_stabilizer (faith : Faithful A U) (tr : Transitive A M)
    (x : Fin r) {g : Fin n} (hg : Stab A U x g)
    (fixed : ∀ t, M t → (conjAction G).act g t = t) : g = G.one :=
  fixed_centralizer faith tr x hg (fun t ht => (commuting G g t).mp (fixed t ht))

end

end SWP.Counting
