import SWP.S05SimpleGroups.Recognize
import SWP.S05SimpleGroups.BooleanCircuits

/-! # Detecting the intersection of two three-cycle supports -/

namespace SWP.Points
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Pure SWP.Cycles
open SWP.Support (Action Injective)
open SWP.Recognize (IsThree move_first)
variable {n d a l k t h r u v : Nat} {G : FinGroup n} {A : Action G d} {Y : Fin a → Fin n}
  {x y z s w x' y' : Fin n} {i j b c e f g : Fin d}

def Touch (G : FinGroup n) (x y : Fin n) :=
  G.mul x y ≠ G.mul y x ∨ x = y ∨ x = G.inv y

def Meet (A : Action G d) (x y : Fin n) :=
  ∃ i, A.act x i ≠ i ∧ A.act y i ≠ i

theorem commute (alt : Alternating A) (sep : ¬Meet A x y) : G.mul x y = G.mul y x := by
  apply alt.faithful
  intro i
  rw [A.mul,A.mul]
  by_cases hx : A.act x i = i
  · rw [hx]
    by_cases hy : A.act y i = i
    · rw [hy,hx]
    · exact Decidable.byContradiction (fun e => sep ⟨_,e,Extract.moves_to hy⟩)
  · have hy : A.act y i = i := Decidable.byContradiction (fun e => sep ⟨i,hx,e⟩)
    rw [hy]
    exact Eq.symm (Decidable.byContradiction (fun e => sep ⟨_,Extract.moves_to hx,e⟩))

theorem intersects (alt : Alternating A) (l : IsThree A x)
    (h : Touch G x y) : Meet A x y := by
  rcases casesOf (fun i => A.act x i ≠ i ∧ A.act y i ≠ i) with yes|no
  · exact yes
  have sep : ¬Meet A x y := fun ⟨i,a,b⟩ => no i ⟨a,b⟩
  obtain ⟨i,mv⟩ := moves alt ((Recognize.prime_order Recognize.three).mp
    (Recognize.exact_three alt l)).1
  rcases h with bad|eq|eq
  · exact (bad (commute alt sep)).elim
  · exact ⟨i,mv,eq ▸ mv⟩
  · refine ⟨i,mv,fun e => mv ?_⟩
    rw [eq,← e,A.undo,e]

theorem touch_of_meet (alt : Alternating A) (l : IsThree A x) (r : IsThree A y)
    (h : Meet A x y) : Touch G x y := by
  by_cases eq : G.mul x y = G.mul y x
  · obtain ⟨i,xi,yi⟩ := h
    obtain ⟨b,c,t,tx⟩ := move_first l xi
    obtain ⟨e,f,u,ty⟩ := move_first r yi
    have law (j) : A.act x (A.act y j) = A.act y (A.act x j) := by
      rw [← A.mul,eq,A.mul]
    have y0 := (ty i).trans (cycle_a u)
    have x0 := (tx i).trans (cycle_a t)
    have ne : A.act x e ≠ e := by
      rw [← y0,law]
      exact fun h => xi (A.inj _ _ _ h)
    by_cases eb : e = b
    · subst eb
      have same := law i
      rw [x0,y0,ty,tx,cycle_b,cycle_b] at same
      subst f
      exact .inr (.inl (alt.faithful _ _ (fun j => (tx j).trans (ty j).symm)))
    by_cases ec : e = c
    · rw [ec] at ty y0 u
      have same := law c
      rw [ty,cycle_b,tx c,cycle_c t,y0] at same
      have fb := A.inj x _ _ (same.trans ((tx b).trans (cycle_b _ _ _)).symm)
      subst f
      refine .inr (.inr (alt.faithful _ _ (fun j => A.inj y _ _ ?_)))
      rw [A.redo,tx,ty,cycle_undo]
    · exact (ne ((tx e).trans (cycle_fixed (Ne.symm u.1) eb ec))).elim
  exact .inl eq

section
open Recognize (Away)
variable {p : Three d}

/-! ## A triple through a chosen point avoiding any six others -/

theorem fresh (large : 9 ≤ d) (b c e f g i j w : Fin d) :
    ∃ k, Away b c e k ∧ Away f g i k ∧ k ≠ j ∧ k ≠ w := by
  obtain ⟨k,h⟩ := Tuple.outside (Nat.lt_of_le_of_lt (Down.count [b,c,e,f,g,i,j,w]) large)
  change k ∉ [b,c,e,f,g,i,j,w] at h
  refine ⟨k,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · intro eq; subst k; exact h (.head _)
  · intro eq; subst k; exact h (.tail _ (.head _))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.head _)))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.tail _ (.head _))))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · intro eq; subst k; exact h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem away (p : Three d) (h : p.act i = i) : Away p.a p.b p.c i := by
  change cycle p.a p.b p.c i = i at h
  constructor
  · rintro rfl
    exact p.ok.1 (h.symm.trans (cycle_a p.ok))
  constructor
  · rintro rfl
    exact p.ok.2.2 (h.symm.trans (cycle_b _ _ _))
  · rintro rfl
    exact p.ok.2.1 ((cycle_c p.ok).symm.trans h)

theorem through (big : 9 ≤ d) (cover : Error.Covers A Y)
    (one : Away b c e i) (two : Away f g j i) :
    ∃ r, IsThree A (Y r) ∧ A.act (Y r) i ≠ i ∧
      ∀ k, A.act (Y r) k ≠ k → Away b c e k ∧ Away f g j k := by
  obtain ⟨u,hu,ku,ui,_⟩ := fresh big b c e f g j i i
  obtain ⟨v,hv,kv,vi,vu⟩ := fresh big b c e f g j i u
  have t : Triple i u v := ⟨Ne.symm ui,Ne.symm vi,Ne.symm vu⟩
  obtain ⟨r,act⟩ := cover ⟨i,u,v,t⟩
  refine ⟨r,⟨⟨i,u,v,t⟩,act⟩,fun h => t.1 (h.symm.trans ((act _).trans (cycle_a t))),?_⟩
  intro k mv
  by_cases ki : k = i
  · subst k; exact ⟨one,two⟩
  by_cases ko : k = u
  · subst k; exact ⟨hu,ku⟩
  by_cases kt : k = v
  · subst k; exact ⟨hv,kv⟩
  exact (mv ((act k).trans (cycle_fixed ki ko kt))).elim

end

section
open Recognize (Away)

/-! ## Witnesses for support differences -/

def Pair (A : Action G d) (x y : Fin n) := IsThree A x ∧ IsThree A y

def Diff (A : Action G d) (x y : Fin n) (i : Fin d) :=
  A.act x i ≠ i ∧ A.act y i = i

def Witness (A : Action G d) (x y w : Fin n) :=
  IsThree A w ∧ Touch G w x ∧ ¬Touch G w y

theorem Witness.point (h : Witness A x y w) (alt : Alternating A) (pair : Pair A x y) :
    ∃ i, Diff A x y i ∧ A.act w i ≠ i := by
  obtain ⟨i,mv,xi⟩ := intersects alt h.1 h.2.1
  exact ⟨i,⟨xi,Decidable.byContradiction (fun yi =>
    h.2.2 (touch_of_meet alt h.1 pair.2 ⟨i,mv,yi⟩))⟩,mv⟩

theorem witness (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (pair : Pair A x y) (pt : Diff A x y i) (free : Away b c e i) :
    ∃ r, Witness A x y (Y r) ∧ ∀ k, A.act (Y r) k ≠ k → Away b c e k := by
  obtain ⟨p,hp⟩ := pair.2
  obtain ⟨r,good,mv,ok⟩ := through big cover (away p ((hp i).symm.trans pt.2)) free
  refine ⟨r,⟨good,touch_of_meet alt good pair.1 ⟨i,mv,pt.1⟩,?_⟩,fun k h => (ok k h).2⟩
  intro meet
  obtain ⟨j,jw,jy⟩ := intersects alt good meet
  obtain ⟨a,b,c⟩ := (ok j jw).1
  exact jy ((hp j).trans (cycle_fixed a b c))

theorem exists_witness (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (pair : Pair A x y) (pt : Diff A x y i) : ∃ r, Witness A x y (Y r) := by
  obtain ⟨p,h⟩ := pair.2
  obtain ⟨r,w,_⟩ := witness big alt cover pair pt (away p ((h i).symm.trans pt.2))
  exact ⟨r,w⟩

theorem moved (A : Action G d) (s w : Fin n) (i : Fin d) :
    A.act (conjugate G s w) (A.act s i) ≠ A.act s i ↔ A.act w i ≠ i := by
  rw [conjugate,A.mul,A.mul,A.undo]
  exact ⟨fun h e => h (congrArg (A.act s) e),fun h e => h (A.inj s _ _ e)⟩

end

/-! ## Pairwise witness comparisons test the transport of every point -/

def Cross (A : Action G d) (Y : Fin a → Fin n) (x y x' y' s : Fin n) :=
  ∀ r t, Witness A x y (Y r) → Witness A x' y' (Y t) →
    Touch G (conjugate G s (Y r)) (Y t)

theorem Cross.relates (cross : Cross A Y x y x' y' s)
    (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (l : Pair A x y) (r : Pair A x' y') (u : Diff A x y i) (v : Diff A x' y' j) :
    A.act s i = j := by
  apply Decidable.byContradiction
  intro bad
  have ne : i ≠ A.act (G.inv s) j := fun e => bad ((congrArg (A.act s) e).trans (A.redo _ _))
  obtain ⟨k,a,f⟩ := witness big alt cover l u ⟨ne,ne,ne⟩
  have fixed : A.act (conjugate G s (Y k)) j = j := by
    have fix : A.act (Y k) (A.act (G.inv s) j) = A.act (G.inv s) j :=
      Decidable.byContradiction (fun h => (f _ h).1 rfl)
    rw [conjugate,A.mul,A.mul,fix,A.redo]
  have three := Recognize.conjugated a.1 s
  obtain ⟨p,hp⟩ := three
  obtain ⟨k',b,g⟩ := witness big alt cover r v (away p ((hp j).symm.trans fixed))
  obtain ⟨z,mv,mv'⟩ := intersects alt ⟨p,hp⟩ (cross k k' a b)
  obtain ⟨a',b',c'⟩ := g z mv'
  exact mv ((hp z).trans (cycle_fixed a' b' c'))

theorem cross_of_relation (alt : Alternating A) (l : Pair A x y) (r : Pair A x' y')
    (same : ∀ i j, Diff A x y i → Diff A x' y' j → A.act s i = j) :
    Cross A Y x y x' y' s := by
  intro k t w w'
  obtain ⟨i,u,mv⟩ := w.point alt l
  obtain ⟨j,v,mv'⟩ := w'.point alt r
  apply touch_of_meet alt (Recognize.conjugated w.1 s) w'.1
  exact ⟨_,(moved A s (Y k) i).mpr mv,by rw [same i j u v]; exact mv'⟩

def Name (A : Action G d) (x y : Fin n) (i : Fin d) :=
  Pair A x y ∧ Diff A x y i ∧ ∀ j, Diff A x y j → j = i

theorem compare (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (l : Name A x y i) (r : Name A x' y' j) :
    Cross A Y x y x' y' s ↔ A.act s i = j := by
  refine ⟨fun h => h.relates big alt cover l.1 r.1 l.2.1 r.2.1,fun h => ?_⟩
  exact cross_of_relation alt l.1 r.1 (fun k u a b => by rw [l.2.2 k a,r.2.2 u b,h])

section

/-! ## Singleton support differences give all point names -/

def Good (A : Action G d) (Y : Fin a → Fin n) (x y : Fin n) :=
  Pair A x y ∧ (∃ r, Witness A x y (Y r)) ∧ Cross A Y x y x y G.one

theorem good (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y) :
    Good A Y x y ↔ ∃ i, Name A x y i := by
  constructor
  · rintro ⟨pair,⟨_,w⟩,cross⟩
    obtain ⟨i,h,_⟩ := w.point alt pair
    refine ⟨i,pair,h,fun j hj => ?_⟩
    exact (A.one j).symm.trans (cross.relates big alt cover pair pair hj h)
  · rintro ⟨i,n⟩
    exact ⟨n.1,exists_witness big alt cover n.1 n.2.1,(compare big alt cover n n).mpr (A.one _)⟩

theorem name_exists (big : 5 ≤ d) (cover : Error.Covers A Y) (i : Fin d) :
    ∃ u v, Name A (Y u) (Y v) i := by
  obtain ⟨b,bi,_,_,_⟩ := outside_four big i i i i
  obtain ⟨c,ci,cb,_,_⟩ := outside_four big i b b b
  obtain ⟨e,ei,eb,ec,_⟩ := outside_four big i b c c
  have first : Triple i b c := ⟨Ne.symm bi,Ne.symm ci,Ne.symm cb⟩
  have second : Triple b c e := ⟨Ne.symm cb,Ne.symm eb,Ne.symm ec⟩
  obtain ⟨u,hu⟩ := cover ⟨i,b,c,first⟩
  obtain ⟨v,hv⟩ := cover ⟨b,c,e,second⟩
  refine ⟨u,v,⟨⟨⟨i,b,c,first⟩,hu⟩,⟨⟨b,c,e,second⟩,hv⟩⟩,
    ⟨fun h => bi (((hu i).trans (cycle_a first)).symm.trans h),
      (hv i).trans (cycle_fixed (Ne.symm bi) (Ne.symm ci) (Ne.symm ei))⟩,?_⟩
  rintro j ⟨mv,fix⟩
  have out := away (⟨b,c,e,second⟩ : Three d) ((hv j).symm.trans fix)
  exact Decidable.byContradiction (fun ne => mv ((hu j).trans (cycle_fixed ne out.1 out.2.1)))

variable {L : Gain.Pair a a} {o p : Fin (a*a)}

def Names (A : Action G d) (Y : Fin a → Fin n) (L : Gain.Pair a a) (o : Fin (a*a)) (i : Fin d) :=
  Name A (Y (L.left o)) (Y (L.right o)) i

theorem Names.unique (u : Names A Y L o i) (v : Names A Y L o j) : i = j := v.2.2 _ u.2.1

theorem Names.total (big : 5 ≤ d) (cover : Error.Covers A Y) (L : Gain.Pair a a) (i : Fin d) :
    ∃ o, Names A Y L o i := by
  obtain ⟨u,v,h⟩ := name_exists big cover i
  exact ⟨Extract.pack u v,by rw [Names,L.fst,L.snd]; exact h⟩

end

section
variable {L : Gain.Pair a a} {o p : Fin (a*a)} {ρ : Fin d → Fin (a*a)}

/-! ## The first name of each point is determined by tests on the list -/

def valid (A : Action G d) (Y : Fin a → Fin n) (L : Gain.Pair a a) (o : Fin (a*a)) :=
  Good A Y (Y (L.left o)) (Y (L.right o))

def link (A : Action G d) (Y : Fin a → Fin n) (L : Gain.Pair a a)
    (o p : Fin (a*a)) (s : Fin n) :=
  Cross A Y (Y (L.left o)) (Y (L.right o)) (Y (L.left p)) (Y (L.right p)) s

def first (A : Action G d) (Y : Fin a → Fin n) (L : Gain.Pair a a) (o : Fin (a*a)) :=
  valid A Y L o ∧ ∀ p, p.val < o.val → valid A Y L p → ¬link A Y L p o G.one

structure Reps (A : Action G d) (Y : Fin a → Fin n) (L : Gain.Pair a a)
    (ρ : Fin d → Fin (a*a)) : Prop where
  names : ∀ i, Names A Y L (ρ i) i
  least : ∀ i o, Names A Y L o i → (ρ i).val ≤ o.val

theorem Reps.inj (h : Reps A Y L ρ) (i j) (e : ρ i = ρ j) : i = j :=
  (h.names i).unique (e.symm ▸ h.names j)

def Kept (ρ : Fin d → Fin (a*a)) (o) := ∃ i, ρ i = o

instance keptDec (ρ : Fin d → Fin (a*a)) : DecidablePred (Kept ρ) :=
  fun o => existsDec (fun i => ρ i = o)

theorem Reps.kept (h : Reps A Y L ρ) (big : 9 ≤ d) (alt : Alternating A)
    (cover : Error.Covers A Y) (o) : first A Y L o ↔ Kept ρ o := by
  constructor
  · rintro ⟨ok,early⟩
    obtain ⟨i,hi⟩ := (good big alt cover).mp ok
    refine ⟨i,Fin.ext (Nat.le_antisymm (h.least _ _ hi) (Nat.le_of_not_gt ?_))⟩
    intro lt
    exact early (ρ i) lt ((good big alt cover).mpr ⟨i,h.names i⟩)
      ((compare big alt cover (h.names i) hi).mpr (A.one _))
  · rintro ⟨i,rfl⟩
    refine ⟨(good big alt cover).mpr ⟨i,h.names i⟩,?_⟩
    intro j lt ok same
    obtain ⟨k,hk⟩ := (good big alt cover).mp ok
    have eq := (A.one k).symm.trans ((compare big alt cover hk (h.names i)).mp same)
    subst k
    exact Nat.not_lt_of_le (h.least i j hk) lt

/-! ## Finite choice of the least index for each singleton -/

def recognizes (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (x : Fin n) : Decidable (IsThree A x) := by
  have h := Recognize.powers (Nat.le_trans (by decide) big) alt cover x
  letI : DecidablePred (Recognize.Short G) := fun x => by unfold Recognize.Short; infer_instance
  exact decidable_of_iff _ h.symm

def decides (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (L : Gain.Pair a a) (i : Fin d) (o) : Decidable (Names A Y L o i) := by
  letI : DecidablePred (IsThree A) := recognizes big alt cover
  unfold Names Name Pair Diff
  infer_instance

theorem choose (big : 9 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (L : Gain.Pair a a) : ∃ ρ, Reps A Y L ρ := by
  let P := fun i o => Names A Y L o i ∧ ∀ k, Names A Y L k i → o.val ≤ k.val
  have available (i) : ∃ o, P i o := by
    let R := fun j => ∃ o, o.val = j ∧ Names A Y L o i
    let _ : DecidablePred (fun o => Names A Y L o i) := decides big alt cover L i
    let _ : DecidablePred R := fun j => existsDec (fun o => o.val = j ∧ Names A Y L o i)
    obtain ⟨o,e⟩ := Names.total (Nat.le_trans (by decide) big) cover L i
    obtain ⟨j,⟨k,rfl,hk⟩,least⟩ := Affine.least R (i:=o.val) ⟨o,rfl,e⟩
    exact ⟨k,hk,fun v h => least v.val ⟨v,rfl,h⟩⟩
  obtain ⟨ρ,h⟩ := CosetWords.finite_selection P available
  exact ⟨ρ,fun i => (h i).1,fun i => (h i).2⟩

/-! ## Prefix counts give a permutation of the underlying points -/

def Earlier (ρ : Fin d → Fin (a*a)) (o p : Fin (a*a)) := Kept ρ p ∧ p.val < o.val

instance earlierDec (ρ : Fin d → Fin (a*a)) (o) : DecidablePred (Earlier ρ o) :=
  fun p => inferInstanceAs (Decidable (Kept ρ p ∧ p.val < o.val))

def rank (ρ : Fin d → Fin (a*a)) (o) := coreCard (Earlier ρ o)

theorem Reps.count (h : Reps A Y L ρ) : coreCard (Kept ρ) = d := by
  have eq := fiber_constant (P:=fun _ => True) (Q:=Kept ρ) (c:=1)
    ρ (fun i _ => ⟨i,rfl⟩) (by
      rintro _ ⟨j,rfl⟩
      apply card_single j
      exact fun i => ⟨fun a => h.inj i j a.2,fun e => ⟨trivial,congrArg ρ e⟩⟩)
  rw [card_full (P:=fun _ => True) (fun _ => trivial),Nat.one_mul] at eq
  exact eq.symm

theorem before (ho : Kept ρ o) (lt : o.val < p.val) : rank ρ o < rank ρ p :=
  card_lt (i:=o) (P:=Earlier ρ o) (Q:=Earlier ρ p)
    (fun _ a => ⟨a.1,Nat.lt_trans a.2 lt⟩) ⟨ho,lt⟩ (fun h => Nat.lt_irrefl _ h.2)

theorem Reps.lt (h : Reps A Y L ρ) (i) : rank ρ (ρ i) < d := by
  apply Nat.lt_of_lt_of_le _ (Nat.le_of_eq h.count)
  exact card_lt (i:=ρ i) (P:=Earlier ρ (ρ i)) (Q:=Kept ρ)
    (fun _ a => a.1) ⟨i,rfl⟩ (fun e => Nat.lt_irrefl _ e.2)

theorem Reps.number (h : Reps A Y L ρ) :
    ∃ N : FinBij d, ∀ i, (N.toFun i).val = rank ρ (ρ i) := by
  let F := fun i => (⟨_,h.lt i⟩ : Fin d)
  have inj (i j) (e : F i = F j) : i = j := by
    have eq : rank ρ (ρ i) = rank ρ (ρ j) := congrArg Fin.val e
    exact h.inj _ _ (Fin.ext (Nat.le_antisymm
      (Nat.le_of_not_gt (fun l => Nat.ne_of_lt (before ⟨j,rfl⟩ l) eq.symm))
      (Nat.le_of_not_gt (fun l => Nat.ne_of_lt (before ⟨i,rfl⟩ l) eq))))
  obtain ⟨B,u⟩ := CosetWords.finite_selection (fun y i => F i = y) (Natural.onto_of_inj inj)
  exact ⟨⟨F,B,u,fun x => inj _ _ (u (F x))⟩,fun _ => rfl⟩

end

section
variable {L : Gain.Pair a a} {o p : Fin (a*a)} {ρ : Fin d → Fin (a*a)}
open Support (Even Flip)

/-! ## Renumbering the underlying points preserves a full alternating action -/

def rev (N : FinBij d) : FinBij d := ⟨N.invFun,N.toFun,N.right_inv,N.left_inv⟩

theorem inj (N : FinBij d) : Injective N.toFun := by
  intro i j h
  exact (N.right_inv i).symm.trans ((congrArg N.invFun h).trans (N.right_inv j))

def move (N : FinBij d) (s : Flip d) : Flip d :=
  ⟨N.toFun s.a,N.toFun s.b,fun e => s.ne (inj N _ _ e)⟩

theorem move_run (N : FinBij d) (xs : List (Flip d)) (j) :
    Support.run (xs.map (move N)) (N.toFun j) = N.toFun (Support.run xs j) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.map_cons,Support.run,Support.run,ih]
    exact (move_trans (inj N) s.a s.b _).symm

theorem move_even (N : FinBij d) {f : Fin d → Fin d} (h : Support.Even f) :
    Support.Even (fun i => N.toFun (f (N.invFun i))) := by
  obtain ⟨xs,k,len,e⟩ := h
  refine ⟨xs.map (move N),k,(List.length_map _).trans len,fun i => ?_⟩
  exact (congrArg (Support.run (xs.map (move N))) (N.left_inv i).symm).trans
    ((move_run _ _ _).trans (congrArg N.toFun (e _)))

def rename (A : Action G d) (N : FinBij d) : Action G d where
  act g i := N.toFun (A.act g (N.invFun i))
  one i := by rw [A.one,N.left_inv]
  mul x y i := by rw [A.mul,N.right_inv]

theorem rename_full (alt : Alternating A) (N : FinBij d) : Alternating (rename A N) := by
  constructor
  · intro x y eq
    apply alt.faithful
    intro i
    have h := inj N _ _ (eq (N.toFun i))
    rwa [N.right_inv] at h
  · exact fun x => move_even _ (alt.even x)
  · intro f even
    obtain ⟨x,h⟩ := alt.full _ (move_even (rev N) even)
    refine ⟨x,fun i => ?_⟩
    change N.toFun (A.act x (N.invFun i)) = _
    change ∀ j, A.act x j = N.invFun (f (N.toFun j)) at h
    rw [h,N.left_inv,N.left_inv]

end

section
variable {L : Gain.Pair a a} {o p : Fin (a*a)} {ρ : Fin d → Fin (a*a)}

/-! ## A numbering of the points that is independent of the queried element -/

set_option genInjectivity false in
structure Frame {a : Nat} (L : Gain.Pair a a) where
  n : Nat
  d : Nat
  G : FinGroup n
  A : Action G d
  Y : Fin a → Fin n
  big : 9 ≤ d
  alt : Alternating A
  cover : Error.Covers A Y
  rep : Fin d → Fin (a*a)
  reps : Reps A Y L rep
  N : FinBij d
  numbered : ∀ i, (N.toFun i).val = rank rep (rep i)

def Frame.label (f : Frame L) := rename f.A f.N

def Entry (A : Action G d) (x : Fin n) (u v : Nat) :=
  ∃ i j, i.val = u ∧ j.val = v ∧ A.act x i = j

def Read (f : Frame L) (x : Fin f.n) (u v : Nat) :=
  ∃ o p, Kept f.rep o ∧ rank f.rep o = u ∧ Kept f.rep p ∧ rank f.rep p = v ∧
    link f.A f.Y L o p x

theorem Frame.read (f : Frame L) (x : Fin f.n) (u v : Nat) :
    Read f x u v ↔ Entry f.label x u v := by
  constructor
  · rintro ⟨_,_,⟨i,rfl⟩,e,⟨j,rfl⟩,g,h⟩
    have eq := (compare f.big f.alt f.cover (f.reps.names i) (f.reps.names j)).mp h
    refine ⟨_,_,(f.numbered i).trans e,(f.numbered j).trans g,?_⟩
    change f.N.toFun (f.A.act x (f.N.invFun (f.N.toFun i))) = _
    rw [f.N.right_inv,eq]
  · rintro ⟨i,j,e,g,h⟩
    refine ⟨_,_,⟨f.N.invFun i,rfl⟩,?_,⟨f.N.invFun j,rfl⟩,?_,?_⟩
    · rw [← f.numbered,f.N.left_inv,e]
    · rw [← f.numbered,f.N.left_inv,g]
    · apply (compare f.big f.alt f.cover (f.reps.names _) (f.reps.names _)).mpr
      apply inj f.N
      rw [f.N.left_inv]
      exact h

set_option genInjectivity false in
structure View {a : Nat} (L : Gain.Pair a a) where
  f : Frame L
  s : Fin f.n

abbrev View.env (v : View L) : Wires.Env (a+1) :=
  ⟨v.f.n,v.f.G,Coord.extend v.f.Y v.s⟩

abbrev Wire (L : Gain.Pair a a) (h : Nat) := Wires.Wire (View.env (L:=L)) 20 h
abbrev Term (L : Gain.Pair a a) := (v : View L) → Fin v.f.n

def letter (L : Gain.Pair a a) (i : Fin a) : Term L := fun v => v.f.Y i
def identity (L : Gain.Pair a a) : Term L := fun v => v.f.G.one
def extra (L : Gain.Pair a a) : Term L := fun v => v.s

end

end SWP.Points
