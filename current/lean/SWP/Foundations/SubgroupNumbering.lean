import SWP.Foundations.FiniteCounting

/-! # Numbering a decidable finite subset and a subgroup

A numbering is constructed by appending the last point exactly when
it belongs. An explicit decoder is available for every inhabited subset.
-/

namespace SWP.Section

section
open SWP.PositiveWalk SWP.Counting
open SWP.Coord (split extend extend_old extend_last)
variable {n k : Nat} {P : Fin n → Prop}

structure Lists (P : Fin n → Prop) (f : Fin k → Fin n) : Prop where
  valid : ∀ i, P (f i)
  inj : ∀ i j, f i = f j → i = j
  cover : ∀ x, P x → ∃ i, f i = x

theorem append_last {P : Fin (n+1) → Prop} {f : Fin k → Fin n}
    (u : Lists (fun i => P i.castSucc) f) (h : P (Fin.last n)) :
    Lists P (extend (fun i => (f i).castSucc) (Fin.last n)) := by
  have ne (i : Fin n) : i.castSucc ≠ Fin.last n :=
    fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val e)
  constructor
  · intro i
    rcases split i with rfl | ⟨j,rfl⟩
    · rw [extend_last]; exact h
    · rw [extend_old]; exact u.valid j
  · intro i j e
    rcases split i with rfl | ⟨i,rfl⟩ <;> rcases split j with rfl | ⟨j,rfl⟩
    · rfl
    · rw [extend_last,extend_old] at e; exact (ne _ e.symm).elim
    · rw [extend_last,extend_old] at e; exact (ne _ e).elim
    · rw [extend_old,extend_old] at e
      exact congrArg Fin.castSucc (u.inj _ _ (Fin.ext (congrArg (fun t : Fin (n+1) => t.val) e)))
  · intro x hx
    rcases split x with rfl | ⟨i,rfl⟩
    · exact ⟨Fin.last _,extend_last _ _⟩
    · obtain ⟨j,e⟩ := u.cover i hx
      exact ⟨j.castSucc,by rw [extend_old,e]⟩

theorem enumerate (P : Fin n → Prop) [DecidablePred P] :
    ∃ f : Fin (coreCard P) → Fin n, Lists P f := by
  induction n with
  | zero => exact ⟨fun i => i,fun i => i.elim0,fun i => i.elim0,fun x => x.elim0⟩
  | succ n ih =>
    let Q : Fin n → Prop := fun i => P i.castSucc
    obtain ⟨f,u⟩ := ih Q
    change ∃ f : Fin (coreCard Q + (if P (Fin.last n) then 1 else 0)) → Fin (n+1), Lists P f
    by_cases h : P (Fin.last n)
    · rw [ite_eq_left h]; exact ⟨_,append_last u h⟩
    · rw [ite_eq_right h]
      refine ⟨fun i => (f i).castSucc,fun i => u.valid i,?_,?_⟩
      · exact fun i j e => u.inj i j (Fin.ext (congrArg (fun t : Fin (n+1) => t.val) e))
      · intro x hx
        rcases split x with rfl | ⟨i,rfl⟩
        · exact (h hx).elim
        · obtain ⟨j,e⟩ := u.cover i hx
          exact ⟨j,congrArg Fin.castSucc e⟩

structure Numbering (P : Fin n → Prop) (f : Fin k → Fin n) (d : Fin n → Fin k) : Prop where
  valid : ∀ i, P (f i)
  decode : ∀ x, P x → f (d x) = x
  encode : ∀ i, d (f i) = i

theorem Numbering.inj {f : Fin k → Fin n} {d : Fin n → Fin k}
    (u : Numbering P f d) (i j) (e : f i = f j) : i = j := by
  have h := congrArg d e
  rwa [u.encode,u.encode] at h

theorem number (P : Fin n → Prop) [DecidablePred P] {x : Fin n} (hx : P x) :
    ∃ (f : Fin (coreCard P) → Fin n) (d : Fin n → Fin (coreCard P)), Numbering P f d := by
  obtain ⟨f,u⟩ := enumerate P
  obtain ⟨a,_⟩ := u.cover x hx
  have sel (y : Fin n) : ∃ i, P y → f i = y := by
    by_cases hy : P y
    · obtain ⟨i,hi⟩ := u.cover y hy; exact ⟨i,fun _ => hi⟩
    · exact ⟨a,fun h => (hy h).elim⟩
  obtain ⟨d,h⟩ := CosetWords.finite_selection _ sel
  exact ⟨f,d,u.valid,h,fun i => u.inj _ _ (h _ (u.valid _))⟩

variable {G : FinGroup n} {V : Fin k → Fin n} {D : Fin n → Fin k}

def subgroupTable (h : FiniteSubgroup G P) (u : Numbering P V D) : FinGroup k where
  one := D G.one
  mul a b := D (G.mul (V a) (V b))
  inv a := D (G.inv (V a))
  one_mul a := by rw [u.decode _ h.1,G.one_mul,u.encode]
  mul_one a := by rw [u.decode _ h.1,G.mul_one,u.encode]
  inv_mul a := by rw [u.decode _ (h.2.2 _ (u.valid _)),G.inv_mul]
  mul_inv a := by rw [u.decode _ (h.2.2 _ (u.valid _)),G.mul_inv]
  mul_assoc a b c := by
    rw [u.decode _ (h.2.1 _ _ (u.valid _) (u.valid _)),
      u.decode _ (h.2.1 _ _ (u.valid _) (u.valid _)),G.mul_assoc]

theorem subgroup [DecidablePred P] (h : FiniteSubgroup G P) :
    ∃ (B : FinGroup (coreCard P)) (f : Fin (coreCard P) → Fin n) (d : Fin n → Fin (coreCard P)),
      Numbering P f d ∧ KernelTests.Hom B G f := by
  obtain ⟨f,d,u⟩ := number P h.1
  exact ⟨subgroupTable h u,f,d,u,fun a b => u.decode _ (h.2.1 _ _ (u.valid _) (u.valid _))⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.SimpleQuotients (Image)
variable {n m : Nat} {G : FinGroup n} {T : FinGroup m} {H U : Fin n → Prop} {π : Fin n → Fin m}

/-! ## Orders of images of subgroups and their kernels -/

def Hom (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (π : Fin n → Fin m) :=
  ∀ x y, H x → H y → π (G.mul x y) = T.mul (π x) (π y)

theorem Hom.restrict (p : Hom G U T π) (sub : ∀ x, H x → U x) : Hom G H T π :=
  fun x y hx hy => p x y (sub x hx) (sub y hy)

theorem Hom.one (p : Hom G H T π) (h : FiniteSubgroup G H) : π G.one = T.one := by
  apply cancel_left T (x:=π G.one)
  rw [← p _ _ h.1 h.1,G.one_mul,T.mul_one]

theorem Hom.inv (p : Hom G H T π) (h : FiniteSubgroup G H) {x} (hx : H x) :
    π (G.inv x) = T.inv (π x) := by
  apply cancel_left T (x:=π x)
  rw [← p _ _ hx (h.2.2 _ hx),G.mul_inv,p.one h,T.mul_inv]

theorem Hom.conj (p : Hom G H T π) (h : FiniteSubgroup G H) {x y} (hx : H x) (hy : H y) :
    π (conjugate G x y) = conjugate T (π x) (π y) := by
  unfold conjugate
  rw [p _ _ (h.2.1 _ _ hx hy) (h.2.2 _ hx),p _ _ hx hy,p.inv h hx]

theorem Hom.group (p : Hom G H T π) (h : FiniteSubgroup G H) :
    FiniteSubgroup T (Image π H) := by
  refine ⟨⟨_,h.1,p.one h⟩,?_,?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,h.2.1 _ _ hx hy,p _ _ hx hy⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.2.2 _ hx,p.inv h hx⟩

theorem Hom.kernel (p : Hom G H T π) (h : FiniteSubgroup G H) :
    FiniteSubgroup G (fiber H π T.one) := by
  refine ⟨⟨h.1,p.one h⟩,?_,?_⟩
  · rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨h.2.1 _ _ hx hy,by rw [p _ _ hx hy,ex,T.one_mul,ey]⟩
  · rintro x ⟨hx,ex⟩
    exact ⟨h.2.2 _ hx,by rw [p.inv h hx,ex,inv_one]⟩

instance imageDec (π : Fin n → Fin m) (H : Fin n → Prop) [DecidablePred H] :
    DecidablePred (Image π H) := fun y => existsDec (fun x => H x ∧ π x = y)

theorem Hom.order [DecidablePred H] (p : Hom G H T π) (h : FiniteSubgroup G H) :
    coreCard H = coreCard (fiber H π T.one) * coreCard (Image π H) := by
  apply fiber_constant π (fun x hx => ⟨x,hx,rfl⟩)
  rintro _ ⟨a,ha,rfl⟩
  apply card_reindex (mulLeftBij G a)
  intro x
  change (H (G.mul a x) ∧ π (G.mul a x) = π a) ↔ _
  constructor
  · rintro ⟨mem,e⟩
    have hx := (mul_mem h ha x).mp mem
    refine ⟨hx,cancel_left T (x:=π a) ?_⟩
    rw [← p a x ha hx,e,T.mul_one]
  · rintro ⟨hx,e⟩
    exact ⟨(mul_mem h ha x).mpr hx,by rw [p _ _ ha hx,e,T.mul_one]⟩

theorem card_inj {B : Fin m → Prop} [DecidablePred H] [DecidablePred B]
    (f : Fin n → Fin m) (maps : ∀ x, H x → B (f x))
    (inj : ∀ x y, H x → H y → f x = f y → x = y) : coreCard H ≤ coreCard B := by
  have sz (y) (hy : Image f H y) : coreCard (fiber H f y) = 1 := by
    obtain ⟨x,hx,rfl⟩ := hy
    apply card_single x
    intro a
    exact ⟨fun h => inj a _ h.1 hx h.2,fun e => by rw [e]; exact ⟨hx,rfl⟩⟩
  rw [fiber_constant f (fun x hx => (show Image f H (f x) from ⟨_,hx,rfl⟩)) sz,Nat.one_mul]
  apply card_mono
  rintro _ ⟨x,hx,rfl⟩
  exact maps _ hx

theorem order_of_lists {k : Nat} {f : Fin k → Fin n} [DecidablePred H]
    (enum : Lists H f) : coreCard H = k := by
  have e : coreCard (fun _ : Fin k => True) = k := card_full (fun _ => trivial)
  have single (y) (hy : H y) : coreCard (fiber (fun _ => True) f y) = 1 := by
    obtain ⟨x,rfl⟩ := enum.cover y hy
    exact card_single x (fun a => ⟨fun h => enum.inj _ _ h.2,
      fun eq => ⟨trivial,congrArg f eq⟩⟩)
  have h := fiber_constant f (fun i _ => enum.valid i) single
  rw [e,Nat.one_mul] at h
  exact h.symm

end

section
open SWP.PositiveWalk SWP.Counting SWP.Support
open SWP.SimpleQuotients (Image)
open SWP.CosetWords (label label_cosets Whole whole_subgroup RightCosets)
variable {n b : Nat} {G : FinGroup n} {H U : Fin n → Prop} [DecidablePred H] [DecidablePred U]

/-! ## Subgroup index and the nontrivial action on cosets

Right cosets are already labeled by the first representative. Restrict
the numbers to attained labels. Right multiplication by the inverse
is a left action on this numbered set.
-/

def index (G : FinGroup n) (U H : Fin n → Prop) [DecidablePred U] [DecidablePred H] :=
  coreCard (Image (label G H) U)

theorem lagrange (hu : FiniteSubgroup G U) (hh : FiniteSubgroup G H)
    (sub : ∀ x, H x → U x) : coreCard U = coreCard H * index G U H := by
  unfold index
  apply fiber_constant (label G H) (fun x hx => ⟨x,hx,rfl⟩)
  rintro _ ⟨a,ha,rfl⟩
  apply card_reindex (mulRightBij G a)
  intro x
  change (U (G.mul x a) ∧ label G H (G.mul x a) = label G H a) ↔ H x
  have e := label_cosets G hh (G.mul x a) a
  rw [G.mul_assoc,G.mul_inv,G.mul_one] at e
  exact ⟨fun t => e.mp t.2,fun hx => ⟨hu.2.1 _ _ (sub _ hx) ha,e.mpr hx⟩⟩

theorem subgroup_dvd (hu : FiniteSubgroup G U) (hh : FiniteSubgroup G H)
    (sub : ∀ x, H x → U x) : coreCard H ∣ coreCard U :=
  ⟨_,lagrange hu hh sub⟩

theorem full_index (hh : FiniteSubgroup G H) : n = coreCard H * index G Whole H := by
  have h := lagrange (whole_subgroup G) hh (fun _ _ => trivial)
  rwa [card_full (P:=Whole) (fun _ => trivial)] at h

theorem numbered_cosets (hh : FiniteSubgroup G H) :
    ∃ c : Fin n → Fin (index G Whole H), RightCosets G H c ∧ ∀ j, ∃ x, c x = j := by
  have hits (x) : Image (label G H) Whole (label G H x) := ⟨x,trivial,rfl⟩
  obtain ⟨s,d,num⟩ := number (Image (label G H) Whole) (hits G.one)
  refine ⟨fun x => d (label G H x),?_,?_⟩
  · intro x y
    constructor
    · intro eq
      have h := congrArg s eq
      rw [num.decode _ (hits x),num.decode _ (hits y)] at h
      exact (label_cosets G hh x y).mp h
    · exact fun mem => congrArg d ((label_cosets G hh x y).mpr mem)
  · intro j
    obtain ⟨x,_,e⟩ := num.valid j
    exact ⟨x,(congrArg d e).trans (num.encode j)⟩

omit [DecidablePred H] in
theorem coset_action {c : Fin n → Fin b} (right : RightCosets G H c)
    (onto : ∀ j, ∃ x, c x = j) :
    ∃ A : Action G b, ∀ g x, A.act g (c x) = c (G.mul x (G.inv g)) := by
  obtain ⟨s,rep⟩ := CosetWords.finite_selection _ onto
  let act := fun g i => c (G.mul (s i) (G.inv g))
  have law (g x) : act g (c x) = c (G.mul x (G.inv g)) :=
    right.right (rep (c x)) _
  refine ⟨⟨act,?_,?_⟩,law⟩
  · intro i
    obtain ⟨x,rfl⟩ := onto i
    rw [law,inv_one,G.mul_one]
  · intro g h i
    obtain ⟨x,rfl⟩ := onto i
    rw [law (G.mul g h) x,law h x,law g,inv_mul_rev,G.mul_assoc]

def Degree (G : FinGroup n) (b : Nat) :=
  2 ≤ b ∧ ∃ A : Action G b, ∃ g x, A.act g x ≠ x

theorem degree_index (hh : FiniteSubgroup G H) {x : Fin n} (miss : ¬H x) :
    Degree G (index G Whole H) := by
  constructor
  · have less := card_lt (P:=H) (Q:=Whole) (fun _ _ => trivial) (i:=x) trivial miss
    rw [card_full (P:=Whole) (fun _ => trivial)] at less
    have gt := Nat.lt_of_lt_of_eq less (full_index hh)
    apply Nat.lt_of_not_le
    intro le
    have h := Nat.mul_le_mul_left (coreCard H) le
    rw [Nat.mul_one] at h
    exact Nat.not_lt_of_ge h gt
  · obtain ⟨c,r,o⟩ := numbered_cosets hh
    obtain ⟨A,h⟩ := coset_action r o
    refine ⟨A,x,c x,?_⟩
    intro eq
    rw [h,G.mul_inv] at eq
    have t := (r _ _).mp eq.symm
    rw [inv_one,G.mul_one] at t
    exact miss t

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.SimpleQuotients (NonabelianSimple Normal Epi Image)
variable {n m k s : Nat} {G : FinGroup n} {T : FinGroup m} {H L : Fin n → Prop} {π : Fin n → Fin m}

/-! ## Simple quotients of subgroups and finite intersections

Apply the independent quotient argument to a subgroup via its numbered
table. The ambient maps only have to respect products in the subgroup.
-/

structure NormalIn (G : FinGroup n) (H L : Fin n → Prop) : Prop where
  group : FiniteSubgroup G L
  sub : ∀ x, L x → H x
  stable : ∀ g, H g → ∀ x, L x → L (conjugate G g x)

theorem normal_self (h : FiniteSubgroup G H) : NormalIn G H H :=
  ⟨h,fun _ e => e,fun g hg _ hx => h.2.1 _ _ (h.2.1 _ _ hg hx) (h.2.2 g hg)⟩

theorem Hom.normal (p : Hom G H T π) (h : FiniteSubgroup G H) :
    NormalIn G H (fiber H π T.one) := by
  refine ⟨p.kernel h,fun _ t => t.1,?_⟩
  rintro g hg x ⟨hx,e⟩
  exact ⟨(normal_self h).stable _ hg _ hx,by rw [p.conj h hg hx,e,conjugate_identity]⟩

theorem NormalIn.image (hl : NormalIn G H L) (h : FiniteSubgroup G H)
    (ep : Onto G H T π) : Normal T (Image π L) := by
  have p : Hom G H T π := ep.mul
  apply SimpleQuotients.normal_of_closed T _ ((p.restrict hl.sub).group hl.group)
  rintro t _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,rfl⟩ := ep.surj t
  exact ⟨_,hl.stable g hg _ hx,p.conj h hg (hl.sub _ hx)⟩

theorem NormalIn.full (hl : NormalIn G H L) (h : FiniteSubgroup G H)
    (ep : Onto G H T π) (hs : NonabelianSimple T)
    (nontriv : ∃ x, L x ∧ π x ≠ T.one) : Onto G L T π := by
  obtain ⟨x,hx,ne⟩ := nontriv
  exact ⟨(show Hom G H T π from ep.mul).restrict hl.sub,
    hs.2 _ (hl.image h ep) ⟨π x,⟨_,hx,rfl⟩,ne⟩⟩

theorem NormalIn.meet {K : Fin n → Prop} (hl : NormalIn G H L) (hk : NormalIn G H K) :
    NormalIn G H (fun x => L x ∧ K x) := by
  refine ⟨⟨⟨hl.group.1,hk.group.1⟩,?_,?_⟩,fun x hx => hl.sub x hx.1,
    fun g hg x hx => ⟨hl.stable _ hg _ hx.1,hk.stable _ hg _ hx.2⟩⟩
  · exact fun _ _ hx hy => ⟨hl.group.2.1 _ _ hx.1 hy.1,hk.group.2.1 _ _ hx.2 hy.2⟩
  · exact fun _ hx => ⟨hl.group.2.2 _ hx.1,hk.group.2.2 _ hx.2⟩

theorem normal_pull {B : FinGroup k} {f : Fin k → Fin n} {d : Fin n → Fin k}
    (u : Numbering H f d) (hom : KernelTests.Hom B G f) (hl : NormalIn G H L) :
    Normal B (fun a => L (f a)) := by
  apply SimpleQuotients.normal_of_closed
  · refine ⟨by change L (f B.one); rw [hom.one]; exact hl.group.1,?_,?_⟩
    · intro x y hx hy; rw [hom]; exact hl.group.2.1 _ _ hx hy
    · intro x hx; rw [hom.inv]; exact hl.group.2.2 _ hx
  · intro g x hx; rw [hom.conj]; exact hl.stable _ (u.valid g) _ hx

theorem intersection_onto [DecidablePred H] (h : FiniteSubgroup G H)
    (hs : NonabelianSimple T) (ep : Onto G H T π)
    {K : Fin s → Fin n → Prop} (norm : ∀ i, NormalIn G H (K i))
    (full : ∀ i, Onto G (K i) T π) (t : Fin m) :
    ∃ x, H x ∧ (∀ i, K i x) ∧ π x = t := by
  obtain ⟨B,f,d,u,hom⟩ := subgroup h
  have epi : Epi B T (fun a => π (f a)) := by
    constructor
    · intro a b
      rw [hom,ep.mul _ _ (u.valid a) (u.valid b)]
    · intro y
      obtain ⟨x,hx,rfl⟩ := ep.surj y
      exact ⟨d x,congrArg π (u.decode _ hx)⟩
  have surj (i : Fin s) (y : Fin m) : ∃ a, K i (f a) ∧ π (f a) = y := by
    obtain ⟨x,hx,rfl⟩ := (full i).surj y
    exact ⟨d x,by rw [u.decode _ ((norm i).sub _ hx)]; exact ⟨hx,rfl⟩⟩
  obtain ⟨x,hx,eq⟩ := epi.intersection_onto hs (A:=fun i a => K i (f a))
    (fun i => normal_pull u hom (norm i)) surj t
  exact ⟨_,u.valid x,hx,eq⟩

end

end SWP.Section
