import SWP.S03GroupWords.SimpleGroups.Mixed
import SWP.S03GroupWords.Permutations.Restrictions
import SWP.S08OrbitComparisons.Classical.Offered
import SWP.S06FactorActions.Models.ReadingShift

/-! # Automorphisms and nonzero maps between simple factors -/

namespace SWP.Readings
open SWP.PositiveWalk SWP.Counting
open SWP.ReadingShift (Vector singleton Automorphism Reading Live)
open SWP.Interval (move move_one along)
open SWP.Outer (Auto)
open SWP.SimpleQuotients (NonabelianSimple)
variable {m a b d e h t k q s u p l : Nat} {T : FinGroup m} {f g α β θ η : Fin m → Fin m}
  {i j v w : Fin d} {C B : Vector m d → Vector m d} {Y : Fin a → Fin m} {r z : Int → Fin a → Fin m}

theorem id_auto (T : FinGroup m) : Auto T id :=
  ⟨fun _ _ => rfl,fun _ _ h => h,fun x => ⟨x,rfl⟩⟩

theorem comp (a : Auto T f) (b : Auto T g) : Auto T (fun x => f (g x)) := by
  refine ⟨fun x y => ?_,fun _ _ h => b.inj _ _ (a.inj _ _ h),?_⟩
  · rw [b.mul,a.mul]
  intro y
  obtain ⟨x,rfl⟩ := a.onto y
  obtain ⟨z,rfl⟩ := b.onto x
  exact ⟨z,rfl⟩

theorem auto_one (h : Auto T f) : f T.one = T.one :=
  (show KernelTests.Hom T T f from h.mul).one

theorem reverse (a : Auto T f) : ∃ g, Auto T g ∧ (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x := by
  obtain ⟨g,h⟩ := CosetWords.finite_selection (fun y x => f x = y) a.onto
  have k (x) : g (f x) = x := a.inj _ _ (h _)
  refine ⟨g,⟨?_,?_,fun x => ⟨f x,k x⟩⟩,k,h⟩
  · intro x y
    apply a.inj
    rw [a.mul,h,h,h]
  intro x y eq
  rw [← h x,← h y,eq]

theorem auto_of_nonzero (simple : NonabelianSimple T) (hom : KernelTests.Hom T T f)
    (ne : ∃ x, f x ≠ T.one) : Auto T f := by
  have normal : SimpleQuotients.Normal T (fun x => f x = T.one) := by
    refine SimpleQuotients.normal_of_closed _ _ ⟨hom.one,?_,?_⟩ ?_
    · intro x y hx hy
      rw [hom,hx,hy,T.one_mul]
    · intro x hx
      rw [hom.inv,hx,inv_one]
    intro g x hx
    rw [hom.conj,hx,conjugate_identity]
  have inj (x y) (eq : f x = f y) : x = y := by
    apply (SimpleQuotients.ratio_one T x y).mp
    by_cases e : T.mul x (T.inv y) = T.one
    · exact e
    obtain ⟨a,h⟩ := ne
    exact False.elim (h (simple.2 _ normal ⟨_,by rw [hom,hom.inv,eq,T.mul_inv],e⟩ a))
  exact ⟨hom,inj,Natural.onto_of_inj inj⟩

/-! ## A nontrivial coordinate map is already onto on some single factor -/

def axis (T : FinGroup m) (C : Vector m d → Vector m d) (v i : Fin d) (x : Fin m) :=
  C (singleton T i x) v

theorem axis_hom (a : Automorphism T C) (v i : Fin d) :
    KernelTests.Hom T T (axis T C v i) := by
  intro x y
  unfold axis
  apply Eq.trans _ (a.1 _ _ _)
  apply a.2.1
  intro j
  unfold ReadingShift.singleton
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,T.one_mul]

theorem at_one (a : Automorphism T C) (v : Fin d) :
    C (fun _ => T.one) v = T.one := by
  apply Eq.trans _ (axis_hom a v v).one
  apply a.2.1
  intro j
  unfold ReadingShift.singleton
  split <;> rfl

theorem all_trivial (a : Automorphism T C) (v : Fin d)
    (zero : ∀ i x, axis T C v i x = T.one) (p : Nat) (bd : p ≤ d)
    (x : Vector m d) (h : ∀ j, p ≤ j.val → x j = T.one) : C x v = T.one := by
  induction p generalizing x with
  | zero =>
    exact (a.2.1 _ _ (fun j => h j (Nat.zero_le _)) v).trans (at_one a v)
  | succ p ih =>
    let i : Fin d := ⟨p,bd⟩
    let y := fun j => if j = i then T.one else x j
    have e (j) : p ≤ j.val → y j = T.one := by
      intro le
      unfold y
      by_cases k : j = i
      · rw [ite_eq_left k]
      rw [ite_eq_right k,h j (Nat.lt_of_le_of_ne le (fun g => k (Fin.ext g.symm)))]
    have eq (j) : x j = T.mul (singleton T i (x i) j) (y j) := by
      unfold ReadingShift.singleton y
      by_cases k : j = i
      · rw [ite_eq_left k,ite_eq_left k,k,T.mul_one]
      rw [ite_eq_right k,ite_eq_right k,T.one_mul]
    exact (a.2.1 _ _ eq v).trans ((a.1 _ _ _).trans (by
      rw [ih (Nat.le_of_succ_le bd) y e,T.mul_one]; exact zero _ _))

theorem active_axis (simple : NonabelianSimple T) (a : Automorphism T C) (v : Fin d) :
    ∃ i, Auto T (axis T C v i) := by
  let P := fun i x => axis T C v i x ≠ T.one
  let _ : DecidablePred (fun i => ∃ x, P i x) := fun i => existsDec (P i)
  rcases casesOf (fun i => ∃ x, P i x) with ⟨i,h⟩|none
  · exact ⟨i,auto_of_nonzero simple (axis_hom a _ _) h⟩
  obtain ⟨t,ne⟩ := Coord.nonidentity simple
  obtain ⟨g,e,_⟩ := a.2.2
  have z (i x) : axis T C v i x = T.one := by
    by_cases eq : axis T C v i x = T.one
    · exact eq
    exact False.elim (none i ⟨x,eq⟩)
  exact False.elim (ne ((e (fun _ => t) v).symm.trans
    (all_trivial a v z d (Nat.le_refl _) _ (fun j h => False.elim (Nat.not_le_of_gt j.isLt h)))))

/-! ## Coordinate permutations and labels for arbitrary product automorphisms -/

theorem kill (simple : NonabelianSimple T) (a : Automorphism T C)
    (act : Auto T (axis T C v i)) (x : Vector m d) (eq : x i = T.one) :
    C x v = T.one := by
  apply Mixed.center simple
  intro z
  obtain ⟨y,rfl⟩ := act.onto z
  have comm : T.mul (C x v) (axis T C v i y) = T.mul (axis T C v i y) (C x v) := by
    unfold axis
    rw [← a.1,← a.1]
    apply a.2.1
    intro j
    by_cases h : j = i
    · rw [h,eq,T.one_mul,T.mul_one]
    unfold ReadingShift.singleton
    rw [ite_eq_right h,T.one_mul,T.mul_one]
  rw [conjugate,comm,T.mul_assoc,T.mul_inv,T.mul_one]

theorem restrict_axis (simple : NonabelianSimple T) (a : Automorphism T C)
    (act : Auto T (axis T C v i)) (x : Vector m d) : C x v = axis T C v i (x i) := by
  let y := fun j => if j = i then T.one else x j
  have eq (j) : x j = T.mul (singleton T i (x i) j) (y j) := by
    unfold ReadingShift.singleton y
    by_cases k : j = i
    · rw [ite_eq_left k,ite_eq_left k,k,T.mul_one]
    rw [ite_eq_right k,ite_eq_right k,T.one_mul]
  apply Eq.trans (a.2.1 _ _ eq v)
  rw [a.1,kill simple a act y (ite_eq_left rfl),T.mul_one]
  rfl

structure Factors (T : FinGroup m) (C : Vector m d → Vector m d)
    (p : Fin d → Fin d) (A : Fin d → Fin m → Fin m) : Prop where
  inj : ∀ i j, p i = p j → i = j
  auto : ∀ i, Auto T (A i)
  project : ∀ x i, C x i = A i (x (p i))

theorem factors (simple : NonabelianSimple T) (a : Automorphism T C) :
    ∃ p A, Factors T C p A := by
  obtain ⟨p,h⟩ := CosetWords.finite_selection _ (fun i => active_axis simple a i)
  let A := fun i => axis T C i (p i)
  have proj (x i) : C x i = A i (x (p i)) := restrict_axis simple a (h i) x
  refine ⟨p,A,?_,h,proj⟩
  intro i j eq
  by_cases e : i = j
  · exact e
  obtain ⟨t,ne⟩ := Coord.nonidentity simple
  obtain ⟨g,hg,_⟩ := a.2.2
  let x := g (singleton T i t)
  have hi : A i (x (p i)) = t := (proj x i).symm.trans ((hg _ i).trans (ite_eq_left rfl))
  have hj : A j (x (p j)) = T.one :=
    (proj x j).symm.trans ((hg _ j).trans (ite_eq_right (Ne.symm e)))
  have one := (h j).inj _ _ (hj.trans (auto_one (h j)).symm)
  rw [eq,one] at hi
  exact False.elim (ne (hi.symm.trans (auto_one (h i))))

section
variable {F : Fin d → Fin d}

/-! ## The first time a factor returns -/

def path (F : Fin d → Fin d) (v : Fin d) : Nat → Fin d
  | 0 => v
  | j+1 => F (path F v j)

theorem path_add (F : Fin d → Fin d) (v : Fin d) (t k : Nat) :
    path F v (t+k) = path F (path F v t) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg F ih

theorem path_inj (inj : ∀ i j, F i = F j → i = j) (k) (e : path F v k = path F w k) :
    v = w := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (inj _ _ e)

theorem no_repeat (inj : ∀ i j, F i = F j → i = j)
    (first : ∀ y, y+1 < h → path F v (y+1) ≠ v) (x y : Fin h)
    (eq : path F v x.val = path F v y.val) : x = y := by
  have ne (a b : Fin h) (lt : a.val < b.val)
      (e : path F v a.val = path F v b.val) : False := by
    obtain ⟨c,w⟩ := gap lt
    have z : c+1+a.val = b.val := by
      rw [Nat.add_comm,Nat.add_comm c 1,← Nat.add_assoc]; exact w
    have bd := Nat.lt_of_le_of_lt (Nat.le_add_right (c+1) a.val)
      (show c+1+a.val < h from z.symm ▸ b.isLt)
    rw [← z,path_add] at e
    exact first c bd (path_inj inj _ e.symm)
  rcases Nat.lt_trichotomy x.val y.val with a|b|c
  · exact False.elim (ne x y a eq)
  · exact Fin.ext b
  exact False.elim (ne y x c eq.symm)

theorem cycle (inj : ∀ i j, F i = F j → i = j) (v : Fin d) :
    ∃ h, 0 < h ∧ h ≤ d ∧ path F v h = v ∧
      ∀ x y : Fin h, path F v x.val = path F v y.val → x = y := by
  rcases casesOf (fun i : Fin d => path F v (i.val+1) = v) with ⟨i,h⟩|none
  · obtain ⟨j,eq,min⟩ := Affine.least (fun t => path F v (t+1) = v) h
    exact ⟨j+1,Nat.succ_pos _,Nat.le_trans (Nat.succ_le_succ (min _ h)) i.isLt,eq,
      no_repeat inj (fun y lt p => Nat.not_le_of_gt (Nat.lt_of_succ_lt_succ lt) (min y p))⟩
  have first (y) (lt : y+1 < d+1) : path F v (y+1) ≠ v :=
    none ⟨y,Nat.lt_of_succ_lt_succ lt⟩
  exact False.elim (Nat.not_succ_le_self d (SimultaneousLinear.count
    (fun i : Fin (d+1) => path F v i.val) (no_repeat inj first)))

end

/-! ## Propagating a complete return window in both directions on the integers -/

theorem propagate (pos : 0 < h) (P : Int → Prop)
    (step : ∀ i, P i ↔ P (move i h))
    (base : ∀ j, j < h → P (move 0 j)) (i : Int) : P i := by
  let A := fun u => ∀ j, j < h → P (move u j)
  have shift (u) : A u ↔ A (u+1) := by
    constructor
    · intro a j lt
      rw [move_one]
      by_cases le : j+1 < h
      · exact a (j+1) le
      have eq := Nat.le_antisymm lt (Nat.le_of_not_gt le)
      have s := (step u).mp (a 0 pos)
      rw [← eq] at s
      exact s
    intro a j lt
    cases j with
    | zero =>
      apply (step u).mpr
      cases h with
      | zero => exact False.elim ((Nat.lt_irrefl 0) pos)
      | succ k =>
        have s := a k (Nat.lt_succ_self k)
        rw [move_one] at s
        exact s
    | succ j =>
      have s := a j (Nat.lt_of_succ_lt lt)
      rw [move_one] at s
      exact s
  exact (along A shift 0 i).mp base 0 pos

structure Window (T : FinGroup m) (Y : Fin a → Fin m) (r : Int → Fin a → Fin m)
    (h t : Nat) (θ α : Fin m → Fin m) : Prop where
  visit : t < h
  ret : Auto T θ
  init : Auto T α
  repeat_at : ∀ i x, r (move i h) x = θ (r i x)
  hit : ∀ x, r (move 0 t) x = α (Y x)
  miss : ∀ j, j < h → j ≠ t → ∀ x, r (move 0 j) x = T.one

theorem Window.live (w : Window T Y r h t θ α) (nz : ∃ x, Y x ≠ T.one) : Live T r := by
  obtain ⟨x,hx⟩ := nz
  refine ⟨move 0 t,x,fun e => hx (w.init.inj _ _ ?_)⟩
  rw [auto_one w.init,← w.hit,e]

theorem Window.equiv (w : Window T Y r h t θ α) (u : Window T Y z h t η β)
    (a : Auto T f) (comm : ∀ x, θ (f x) = f (η x)) (init : ∀ x, α (Y x) = f (β (Y x))) :
    ∀ i x, r i x = f (z i x) := by
  intro i x
  refine propagate (Nat.lt_of_le_of_lt (Nat.zero_le _) w.visit)
    (fun j => r j x = f (z j x)) ?_ ?_ i
  · intro j
    rw [w.repeat_at,u.repeat_at,← comm]
    exact ⟨congrArg θ,w.ret.inj _ _⟩
  intro j hj
  by_cases e : j = t
  · rw [e,w.hit,u.hit,init]
  rw [w.miss j hj e,u.miss j hj e,auto_one a]

/-! ## Recovering the first visit and return automorphism of any live reading -/

theorem advance {F : Fin d → Fin d} {A : Fin d → Fin m → Fin m}
    {B : Int → Vector m d → Vector m d} (f : Factors T C F A)
    (next : ∀ i x j, B (i+1) x j = C (B i x) j) (v : Fin d) (t : Nat) :
    ∃ g, Auto T g ∧ ∀ i x, B (move i t) x v = g (B i x (path F v t)) := by
  induction t with
  | zero => exact ⟨id,id_auto T,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨g,h,e⟩ := ih
    refine ⟨_,comp h (f.auto (path F v t)),?_⟩
    intro i x
    rw [move,← move_one,e,next,f.project,path]

theorem window (simple : NonabelianSimple T) (read : Reading T Y k r) (live : Live T r) :
    ∃ h t θ α, h ≤ k ∧ Window T Y r h t θ α := by
  obtain ⟨d,le,u,v,C,c,B,b,next,e⟩ := read
  obtain ⟨F,A,hf⟩ := factors simple c
  obtain ⟨P,D,hp⟩ := factors simple (b 0)
  obtain ⟨h,pos,bd,back,inj⟩ := cycle hf.inj v
  obtain ⟨θ,aut,re⟩ := advance hf next v h
  have ret (i x) : r (move i h) x = θ (r i x) := by rw [e,re,back,e]
  have miss (j) (ne : P (path F v j) ≠ u) (x) : r (move 0 j) x = T.one := by
    obtain ⟨g,a,t⟩ := advance hf next v j
    rw [e,t,hp.project,ReadingShift.singleton,ite_eq_right ne,auto_one (hp.auto _),auto_one a]
  rcases casesOf (fun j : Fin h => P (path F v j.val) = u) with ⟨t,hit⟩|none
  · obtain ⟨g,a,hg⟩ := advance hf next v t.val
    refine ⟨h,t.val,θ,_,Nat.le_trans bd le,t.isLt,aut,
      comp a (hp.auto (path F v t.val)),ret,?_,?_⟩
    · intro x
      rw [e,hg,hp.project,ReadingShift.singleton,ite_eq_left hit]
    intro j lt ne
    apply miss
    intro y
    exact ne (congrArg Fin.val (inj ⟨j,lt⟩ t (hp.inj _ _ (y.trans hit.symm))))
  obtain ⟨i,x,ne⟩ := live
  apply False.elim (ne _)
  apply propagate pos (fun j => r j x = T.one) _ _ i
  · intro j
    rw [ret]
    exact ⟨fun eq => (congrArg θ eq).trans (auto_one aut),
      fun eq => aut.inj _ _ (eq.trans (auto_one aut).symm)⟩
  exact fun j hj => miss j (none ⟨j,hj⟩) x

/-! ## Product automorphisms from a permutation and individual labels -/

def Reversible (T : FinGroup m) (C : Vector m d → Vector m d) :=
  Automorphism T C ∧ ∃ U, Automorphism T U ∧
    (∀ x i, C (U x) i = x i) ∧ ∀ x i, U (C x) i = x i

theorem inverse_wiring {p : Fin d → Fin d} {A : Fin d → Fin m → Fin m}
    (f : Factors T C p A) : Reversible T C := by
  obtain ⟨g,h⟩ := CosetWords.finite_selection (fun i j => p j = i) (Natural.onto_of_inj f.inj)
  obtain ⟨U,hu⟩ := CosetWords.finite_selection (fun i a => Auto T a ∧
      (∀ x, a (A i x) = x) ∧ ∀ x, A i (a x) = x) (fun i => reverse (f.auto i))
  let V := fun (x : Vector m d) j => U (g j) (x (g j))
  have l (x i) : C (V x) i = x i := by
    rw [f.project]
    unfold V
    rw [f.inj (g (p i)) i (h (p i)), (hu i).2.2]
  have r (x i) : V (C x) i = x i := by
    unfold V
    rw [f.project,(hu _).2.1,h]
  refine ⟨⟨?_,?_,V,l,r⟩,V,⟨?_,?_,C,r,l⟩,l,r⟩
  · intro x y i
    rw [f.project,f.project,f.project,(f.auto i).mul]
  · intro x y e j
    rw [f.project,f.project,e]
  · intro x y i
    exact (hu (g i)).1.mul _ _
  intro x y e j
  exact congrArg (U (g j)) (e (g j))

theorem Reversible.comp (a : Reversible T C) (b : Reversible T B) :
    Reversible T (fun x => C (B x)) := by
  obtain ⟨ca,A,aa,l,r⟩ := a
  obtain ⟨cb,D,dd,u,v⟩ := b
  have q (x i) : C (B (D (A x))) i = x i := (ca.2.1 _ _ (u _) i).trans (l _ _)
  have p (x i) : D (A (C (B x))) i = x i := (dd.2.1 _ _ (r _) i).trans (v _ _)
  have ab {F H : Vector m d → Vector m d} (a : Automorphism T F)
      (b : Automorphism T H) (x y : Vector m d) (i) :
      F (H (fun j => T.mul (x j) (y j))) i = T.mul (F (H x) i) (F (H y) i) :=
    (a.2.1 _ _ (b.1 x y) i).trans (a.1 _ _ i)
  refine ⟨⟨ab ca cb,fun _ _ h => ca.2.1 _ _ (cb.2.1 _ _ h),fun x => D (A x),q,p⟩,?_
    ⟩
  exact ⟨fun x => D (A x),⟨ab dd aa,fun _ _ h => dd.2.1 _ _ (aa.2.1 _ _ h),
    fun x => C (B x),p,q⟩,q,p⟩

/-! ## Two-sided shifts of a product automorphism -/

def times (C B : Vector m d → Vector m d) : Nat → Vector m d → Vector m d
  | 0 => B
  | k+1 => fun x => C (times C B k x)

def shift (C U B : Vector m d → Vector m d) : Int → Vector m d → Vector m d
  | .ofNat k => times C B k
  | .negSucc k => times U B (k+1)

theorem times_rev (c : Reversible T C) (b : Reversible T B) (k) :
    Reversible T (times C B k) := by
  induction k with
  | zero => exact b
  | succ k ih => exact c.comp ih

theorem both_directions (c : Reversible T C) (b : Reversible T B) :
    ∃ P : Int → Vector m d → Vector m d, (∀ i, Automorphism T (P i)) ∧
      (∀ i x j, P (i+1) x j = C (P i x) j) ∧ ∀ x j, P 0 x j = B x j := by
  obtain ⟨U,u,l,r⟩ := c.2
  have inv : Reversible T U := ⟨u,C,c.1,r,l⟩
  refine ⟨shift C U B,?_,?_,fun _ _ => rfl⟩
  · intro i
    cases i with
    | ofNat k => exact (times_rev c b k).1
    | negSucc k => exact (times_rev inv b (k+1)).1
  intro i x j
  cases i with
  | ofNat k => rfl
  | negSucc k =>
    have e := (l (times U B k x) j).symm
    cases k <;> exact e

def diagonal (α : Fin m → Fin m) (x : Vector m d) (i : Fin d) := α (x i)

theorem diagonal_rev (a : Auto T α) : Reversible T (diagonal (d:=d) α) :=
  inverse_wiring (p:=id) (A:=fun _ => α) ⟨fun _ _ e => e,fun _ => a,fun _ _ => rfl⟩

end SWP.Readings
