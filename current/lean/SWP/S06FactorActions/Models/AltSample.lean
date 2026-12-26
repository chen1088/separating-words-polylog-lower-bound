import SWP.S05SimpleGroups.PowerHit

/-! # At least d minus three points fixed by each probe -/

namespace SWP.AltSample
open SWP.PositiveWalk SWP.Counting SWP.Pure SWP.Section
open SWP.Support (Action Even Flip)
open SWP.Affine (gp)
open SWP.Extract (Drop drop_le)
open SWP.CosetWords (Whole)
variable {n m d k j r t a l : Nat} {G : FinGroup n} {F : FinGroup m} {A : Action G d}
  {C : Action F t} {S : Fin a → Fin n} {z g h : Fin n} {e : Fin t → Fin d}

def Embeds (e : Fin t → Fin d) := ∀ i j, e i = e j → i = j

theorem available (list : Cycles.Listing A S) (z : Fin a) (le : t+3 ≤ d) :
    ∃ e : Fin t → Fin d, Embeds e ∧ ∀ i, A.act (S z) (e i) = e i := by
  rcases list.only z with unit|⟨c,eq⟩
  · refine ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt
      (Nat.le_trans (Nat.le_add_right _ _) le)⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val d) h),?_⟩
    intro i
    rw [unit,A.one]
  let X := Drop Whole c.a
  let Y := Drop X c.b
  let Z := Drop Y c.c
  have count := drop_le Whole c.a
  rw [card_full (P:=Whole) (fun _ => trivial)] at count
  have u : t+2 ≤ coreCard X := Nat.le_of_succ_le_succ (Nat.le_trans le count)
  have v : t+1 ≤ coreCard Y := Nat.le_of_succ_le_succ (Nat.le_trans u (drop_le X c.b))
  have w : t ≤ coreCard Z := Nat.le_of_succ_le_succ (Nat.le_trans v (drop_le Y c.c))
  cases t with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ t =>
    obtain ⟨x,hx⟩ := card_witness (P:=Z) (Nat.lt_of_lt_of_le (Nat.succ_pos t) w)
    obtain ⟨f,u,h⟩ := number Z hx
    let j := fun i : Fin (t+1) => (⟨i.val,Nat.lt_of_lt_of_le i.isLt w⟩ : Fin (coreCard Z))
    refine ⟨fun i => f (j i),fun _ _ he => Fin.ext (congrArg (@Fin.val (coreCard Z)) (h.inj _ _ he)),?_⟩
    intro i
    have mem := h.valid (j i)
    exact (eq _).trans (cycle_fixed mem.1.1.2 mem.1.2 mem.2)

/-! ## Extending even permutations by the identity -/

def flip (a : Embeds e) (p : Flip t) : Flip d :=
  ⟨e p.a,e p.b,fun h => p.ne (a _ _ h)⟩

theorem flip_on (a : Embeds e) (p : Flip t) (i) :
    (flip a p).act (e i) = e (p.act i) := by
  by_cases x : i = p.a
  · rw [x,p.left]; exact (flip a p).left
  by_cases y : i = p.b
  · rw [y,p.right]; exact (flip a p).right
  rw [p.fixed x y]
  exact (flip a p).fixed (fun h => x (a _ _ h)) (fun h => y (a _ _ h))

theorem on_points (a : Embeds e) (s : List (Flip t)) (i) :
    Support.run (s.map (flip a)) (e i) = e (Support.run s i) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change (flip a p).act (Support.run (s.map (flip a)) (e i)) = _
    rw [ih,flip_on]
    rfl

theorem off_points (a : Embeds e) (s : List (Flip t)) (j : Fin d)
    (out : ∀ i, e i ≠ j) : Support.run (s.map (flip a)) j = j := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change (flip a p).act (Support.run (s.map (flip a)) j) = j
    rw [ih]
    exact (flip a p).fixed (Ne.symm (out _)) (Ne.symm (out _))

def Extends (A : Action G d) (e : Fin t → Fin d) (g : Fin n) (p : Fin t → Fin t) :=
  (∀ i, A.act g (e i) = e (p i)) ∧ ∀ j, (∀ i, e i ≠ j) → A.act g j = j

theorem lift (a : Embeds e) (alt : Alternating A) {p} (even : Support.Even p) :
    ∃ g, Extends A e g p := by
  obtain ⟨s,k,len,eq⟩ := even
  have u : Support.Even (Support.run (s.map (flip a))) :=
    ⟨_,k,(List.length_map _).trans len,fun _ => rfl⟩
  obtain ⟨g,h⟩ := alt.full _ u
  exact ⟨g,fun i => (h _).trans ((on_points _ _ _).trans (congrArg e (eq i))),
    fun j out => (h _).trans (off_points _ _ _ out)⟩

theorem Extends.unique {p} (alt : Alternating A) (u : Extends A e g p) (v : Extends A e h p) :
    g = h := by
  apply alt.faithful
  intro j
  rcases casesOf (fun i => e i = j) with ⟨i,rfl⟩|out
  · exact (u.1 i).trans (v.1 i).symm
  exact (u.2 j out).trans (v.2 j out).symm

/-! ## A commuting copy of the smaller alternating group -/

theorem embedding (a : Embeds e) (alt : Alternating A) (src : Alternating C) :
    ∃ f, KernelTests.Hom F G f ∧ Embeds f ∧ ∀ x, Extends A e (f x) (C.act x) := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ (fun x => lift a alt (src.even x))
  refine ⟨f,?_,?_,h⟩
  · intro x y
    apply Extends.unique alt (h _)
    constructor
    · intro i
      rw [A.mul,(h y).1,(h x).1,C.mul]
    intro j out
    rw [A.mul,(h y).2 _ out,(h x).2 _ out]
  intro x y eq
  apply src.faithful
  intro i
  apply a
  rw [← (h x).1,← (h y).1,eq]

theorem Extends.commutes {p} (alt : Alternating A) (u : Extends A e g p)
    (fix : ∀ i, A.act z (e i) = e i) : G.mul z g = G.mul g z := by
  apply alt.faithful
  intro j
  rw [A.mul,A.mul]
  rcases casesOf (fun i => e i = j) with ⟨i,rfl⟩|out
  · rw [u.1,fix,fix,u.1]
  have next (i) : e i ≠ A.act z j := fun eq =>
    out i (A.inj _ _ _ ((fix i).trans eq))
  rw [u.2 _ out,u.2 _ next]

theorem commute_power (h : G.mul z g = G.mul g z) (k) :
    G.mul (gp G g k) z = G.mul z (gp G g k) := by
  induction k with
  | zero => exact (G.one_mul z).trans (G.mul_one z).symm
  | succ k ih =>
    rw [Affine.gp,G.mul_assoc,← h,← G.mul_assoc,ih,G.mul_assoc]

theorem multiply_power (h : G.mul z g = G.mul g z) (k) :
    gp G (G.mul z g) k = G.mul (gp G z k) (gp G g k) := by
  induction k with
  | zero => exact (G.one_mul _).symm
  | succ k ih =>
    rw [Affine.gp,ih,Affine.gp,Affine.gp,G.mul_assoc,← G.mul_assoc (gp G g k),
      commute_power h,G.mul_assoc,G.mul_assoc]

/-! ## Every short-support target has many power preimages -/

def Hit (G : FinGroup n) (k : Nat) (z x : Fin n) := gp G x k = z

instance hitDec (G : FinGroup n) (k : Nat) (z) : DecidablePred (Hit G k z) :=
  fun x => inferInstanceAs (Decidable (gp G x k = z))

theorem transfer (a : Embeds e) (alt : Alternating A) (src : Alternating C)
    (fix : ∀ i, A.act z (e i) = e i) (keep : gp G z k = z) :
    coreCard (PowerHit.Hit F k) ≤ coreCard (Hit G k z) := by
  obtain ⟨f,hom,inj,good⟩ := embedding a alt src
  apply card_inj (fun y => G.mul z (f y))
  · intro y hy
    change gp F y k = F.one at hy
    unfold Hit
    rw [multiply_power ((good y).commutes alt fix),keep,← Segment.gp_map hom,hy,hom.one,G.mul_one]
  intro x y _ _ h
  exact inj _ _ (cancel_left G h)

theorem ratio (big : 5 ≤ t) (eq : t+3 = d) :
    Label.order d ≤ d^3 * Label.order t := by
  have h : 2 ≤ t := Nat.le_trans (by decide) big
  have l : t+1 ≤ d := Nat.le_trans (Nat.le_add_right (t+1) 2) (Nat.le_of_eq eq)
  have u : t+2 ≤ d := Nat.le_trans (Nat.le_add_right (t+2) 1) (Nat.le_of_eq eq)
  have p := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_refl (Label.order t)) l) u) (Nat.le_of_eq eq)
  have e : Label.order d = Label.order t * (t+1) * (t+2) * (t+3) := by
    rw [← eq,Label.order_step (Nat.le_succ_of_le (Nat.le_succ_of_le h)),
      Label.order_step (Nat.le_succ_of_le h),Label.order_step h]
  rw [e,Nat.mul_comm (d^3),Nat.pow_succ,Nat.pow_two,← Nat.mul_assoc,← Nat.mul_assoc]
  exact p

theorem cost (le : m ≤ 60*t*r) (big : 5 ≤ t) (eq : t+3 = d) (num : m = Label.order t) :
    Label.order d ≤ 60*d^4*r := by
  have td : t ≤ d := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq)
  have a := Nat.le_trans le (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 60 td))
  rw [num] at a
  have p := Nat.le_trans (ratio big eq) (Nat.mul_le_mul_left (d^3) a)
  rw [← Nat.mul_assoc,Nat.mul_left_comm (d^3) 60,← Nat.pow_succ] at p
  exact p

/-! ## Lemma 6.17, a common sampling power for the alternating list -/

theorem sample_at (big : 5 ≤ t) (eq : t+3 = d) (alt : Alternating A)
    (list : Cycles.Listing A S) (i : Fin (k+1))
    (fit : PowerHit.exponent i ≤ t) (near : t ≤ PowerHit.exponent i+5) (z : Fin a) :
    n ≤ 60*d^4*coreCard (Hit G (PowerHit.exponent i) (S z)) := by
  have low := Nat.le_trans (by decide : 2 ≤ 5) big
  obtain ⟨F,C,src⟩ := Gain.alternating low
  have odd : PowerHit.exponent i = 3*i.val+3*i.val+1 := by
    unfold PowerHit.exponent
    rw [← Nat.add_mul]
  have bound := PowerHit.many big src (Nat.succ_pos _) fit near odd
  obtain ⟨e,inj,fix⟩ := available list z (Nat.le_of_eq eq)
  have extra := transfer inj alt src fix (PowerHit.preserves alt list z i)
  have high := Nat.le_trans low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq))
  apply Nat.le_trans (Nat.le_of_eq (PowerHit.count high alt))
  exact cost (Nat.le_trans bound (Nat.mul_le_mul_left _ extra)) big eq rfl

/-- Dividing the last inequality by the group order and by 60 d^4
gives the probability bound, simultaneously for every listed probe. -/
theorem sampling (big : 10 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    ∃ i : Fin (d+1), PowerHit.exponent i + 3 ≤ d ∧ d ≤ PowerHit.exponent i + 8 ∧
      ∀ z, gp G (S z) (PowerHit.exponent i) = S z ∧
        n ≤ 60*d^4*coreCard (Hit G (PowerHit.exponent i) (S z)) := by
  obtain ⟨t,e⟩ := SWP.gap (Nat.le_trans (by decide : 3 ≤ 10) big)
  rw [Nat.add_comm] at e
  have lead : 7+3 ≤ t+3 := Nat.le_trans big (Nat.le_of_eq e.symm)
  have low : 5 ≤ t := Nat.le_trans (by decide : 5 ≤ 7) (Nat.le_of_add_le_add_right lead)
  obtain ⟨i,fit,near⟩ := PowerHit.choose (Nat.lt_of_lt_of_le (by decide) low)
    (Nat.le_trans (Nat.le_add_right t 3) (Nat.le_of_eq e))
  exact ⟨i,Nat.le_trans (Nat.add_le_add_right fit _) (Nat.le_of_eq e),
    Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_right near 3),
    fun z => ⟨PowerHit.preserves alt list z i,sample_at low e alt list i fit near z⟩⟩

end SWP.AltSample
