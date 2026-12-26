import SWP.S06FactorActions.Dictionaries.LocalActionsLift

/-! # Cover every transition table whose hit probability meets the threshold -/

namespace SWP.LocalActions
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Probability.StopLaw (Atom)
open SWP.Section (Hom index numbered_cosets)
open SWP.Support (Action)
open SWP.Affine (gp)
open SWP.CosetWords (Whole SignedGenerates diam)
variable {n m a b c d f l r K D u v h j k t q e w L N B R p : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin 2 → Fin n} {H : Fin n → Prop} {F : Action G b}
  {σ : Fin n → Fin b → Fin m → Fin m} {x y : Fin n} {π τ : Fin n → Fin m} {z : Fin m}
set_option exponentiation.threshold 1000

def accept (T : FinGroup m) (p : Table b m) (k : Nat) (z : Fin m) (x : Atom 2) :=
  decide (p.accepts T k z (endWord x))

def Frequent (xs : List (Atom 2)) (q : Nat) (f : Atom 2 → Bool) :=
  wsum Prod.snd xs ≤ q * masked Prod.snd f xs

instance decFrequent (xs : List (Atom 2)) (q : Nat) (f : Atom 2 → Bool) :
    Decidable (Frequent xs q f) :=
  inferInstanceAs (Decidable (wsum Prod.snd xs ≤ q * masked Prod.snd f xs))

def filterTest (xs : List (Atom 2)) (q : Nat) (f : Atom 2 → Bool) (x : Atom 2) :=
  if Frequent xs q f then f x else true

theorem frequency_filter (xs : List (Atom 2)) (pq : 2 ≤ q) (f : Atom 2 → Bool) :
    Frequent xs q (filterTest xs q f) := by
  unfold Frequent masked
  by_cases h : Frequent xs q f
  · apply Nat.le_trans h
    apply Nat.mul_le_mul_left
    apply wsum_le
    intro x _
    unfold maskWeight
    rw [filterTest,ite_eq_left h]
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) pq))
  apply Nat.mul_le_mul_left
  apply wsum_le
  intro x _
  unfold maskWeight
  rw [filterTest,ite_eq_right h]

theorem universal (T : FinGroup m) (k b : Nat) (order : m ≤ 2^B)
    (xs : List (Atom 2)) (pos : 0 < wsum Prod.snd xs) (pq : 2 ≤ q) :
    ∃ us : List (Atom 2), us.length = q*bits b B ∧ (∀ x ∈ us, x ∈ xs) ∧
      ∀ p : Table b m, ∀ z, Frequent xs q (accept T p k z) →
        ∃ x ∈ us, p.accepts T k z (endWord x) := by
  obtain ⟨N,len,V,Y,all⟩ := enumerate b m
  let f := fun i => filterTest xs q (accept T (V i) k (Y i))
  let reqs := (Catalog.points N).map f
  have few : reqs.length < 2^bits b B := by
    rw [List.length_map,catalog_points_length]
    exact Nat.lt_of_le_of_lt len (count b order)
  have ok (p) (hp : p ∈ reqs) : Frequent xs q p := by
    obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases hp
    exact frequency_filter xs pq _
  obtain ⟨us,size,sub,cov,_⟩ := weighted_cover _ _ reqs _ _ pq pos ok few
  refine ⟨us,size,sub,?_⟩
  intro p z freq
  obtain ⟨i,same,rfl⟩ := all p z
  have test (x) : accept T (V i) k (Y i) x = accept T p k (Y i) x := by
    unfold accept
    by_cases h : p.accepts T k (Y i) (endWord x)
    · rw [decide_eq_true ((same.test _ _ _ _).mpr h),decide_eq_true h]
    rw [decide_eq_false (fun e => h ((same.test _ _ _ _).mp e)),decide_eq_false h]
  have big : Frequent xs q (accept T (V i) k (Y i)) := by
    apply Nat.le_trans freq
    apply Nat.mul_le_mul_left
    apply wsum_le
    intro x _
    unfold maskWeight
    rw [test]
  obtain ⟨x,hx,e⟩ := cov _ (Sweep.mem_map_of (Catalog.point i) f)
  change filterTest xs q (accept T (V i) k (Y i)) x = true at e
  rw [filterTest,ite_eq_left big,test] at e
  exact ⟨x,hx,of_decide_eq_true e⟩

/-! ## One common list for every local subgroup with the given target group -/

theorem power (group : FiniteSubgroup G H) (hom : Hom G H T π) (hx : H x) (k) :
    π (gp G x k) = gp T (π x) k := by
  induction k with
  | zero => exact hom.one group
  | succ k ih =>
    rw [Affine.gp_add,Affine.gp_add,Affine.gp_one,Affine.gp_one,
      hom _ _ (Affine.gp_mem group hx _) hx,ih]

def amount (b R B : Nat) := 2*(b*R)*bits b B
def bound (b R B D : Nat) := Enlarge.horizon 2 B (liftCost b D) (b*R)

def Supplies (T : FinGroup m) (k b R B : Nat) (ws : List (PositiveWord 2)) :=
  ∀ n (G : FinGroup n) (S : Fin 2 → Fin n) (H : Fin n → Prop) [DecidablePred H]
    (π : Fin n → Fin m), FiniteSubgroup G H → SignedGenerates G S → index G Whole H ≤ b →
    Onto G H T π → n ≤ 2^B → ∀ z, m ≤ R*coreCard (AltSample.Hit T k z) →
      ∃ w ∈ ws, H (evalPositive G S w) ∧ π (evalPositive G S w) = z

theorem supply (T : FinGroup m) (k : Nat) (order : m ≤ 2^B) (dia : diam T ≤ D)
    (pb : 0 < b) (pr : 0 < R) :
    ∃ ws : List (PositiveWord 2), ws.length = amount b R B ∧
      (∀ w ∈ ws, k ≤ w.length ∧ w.length ≤ k*bound b R B D) ∧ Supplies T k b R B ws := by
  have pq := Nat.le_mul_of_pos_right 2 (Nat.mul_pos pb pr)
  have pd : 0 < liftCost b D := Nat.lt_of_lt_of_le pb (Nat.le_add_left _ _)
  let xs := Enlarge.samples 2 B (liftCost b D) (b*R)
  obtain ⟨us,len,sub,cov⟩ := universal T k b order xs
    (Enlarge.positive _ _ pd (Nat.mul_pos pb pr)) pq
  let out := fun x => WordMerge.copies (endWord x) k
  refine ⟨us.map out,(List.length_map _).trans len,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Sweep.mem_map_cases hw
    unfold out
    rw [WordMerge.copies_length]
    refine ⟨Nat.le_mul_of_pos_right _ ?_,Nat.mul_le_mul_left k (end_length (sub x hx))⟩
    rw [endWord,List.length_append]
    exact Nat.succ_pos _
  intro n G S H inst π group gen fit ep size z hit
  obtain ⟨r⟩ := repsAt group fit
  have freq : Frequent xs (2*(b*R)) (accept T (r.table S π) k z) := by
    apply Nat.le_trans (likelihood group gen fit ep dia hit size pb pr)
    apply Nat.mul_le_mul_left
    apply wsum_le
    intro x _
    rw [Signature.mask]
    by_cases h : Reads H π (AltSample.Hit T k z) (evalPositive G S (endWord x))
    · have e : accept T (r.table S π) k z x = true :=
        decide_eq_true ((r.test group ep.mul S k z _).mpr h)
      rw [ite_eq_left h,ite_eq_left e]
    rw [ite_eq_right h]
    exact Nat.zero_le _
  obtain ⟨x,hx,e⟩ := cov _ _ freq
  obtain ⟨mem,eq⟩ := (r.test group ep.mul S k z _).mp e
  refine ⟨out x,Sweep.mem_map_of hx out,?_⟩
  unfold out
  rw [Inverse.copies_eval]
  exact ⟨Affine.gp_mem group mem k,(power group ep.mul mem k).trans eq⟩

section
open SWP.Extract (pack)
variable (T : FinGroup m) (L : Gain.Pair m m)

/-! ## Two-coordinate readings and the diameter of the direct square -/

def square (T : FinGroup m) (L : Gain.Pair m m) : FinGroup (m*m) where
  mul x y := pack (T.mul (L.left x) (L.left y)) (T.mul (L.right x) (L.right y))
  one := pack T.one T.one
  inv x := pack (T.inv (L.left x)) (T.inv (L.right x))
  mul_assoc x y z := by rw [L.fst,L.snd,L.fst,L.snd,T.mul_assoc,T.mul_assoc]
  mul_one x := by rw [L.fst,L.snd,T.mul_one,T.mul_one,L.recover]
  one_mul x := by rw [L.fst,L.snd,T.one_mul,T.one_mul,L.recover]
  mul_inv x := by rw [L.fst,L.snd,T.mul_inv,T.mul_inv]
  inv_mul x := by rw [L.fst,L.snd,T.inv_mul,T.inv_mul]

theorem left : KernelTests.Hom (square T L) T L.left := fun _ _ => L.fst _ _
theorem right : KernelTests.Hom (square T L) T L.right := fun _ _ => L.snd _ _

def squareCost (D : Nat) := (1+2*D)*(1+2*D)

theorem square_diam (dia : diam T ≤ D) : diam (square T L) ≤ squareCost D := by
  let f := fun (x : Fin m) => pack T.one x
  have hom : KernelTests.Hom T (square T L) f := by
    intro x y
    dsimp only [f,square]
    rw [L.fst,L.fst,L.snd,L.snd,T.one_mul]
  have inj (x y) (h : f x = f y) : x = y := by
    unfold f at h
    have e := congrArg L.right h
    rwa [L.snd,L.snd] at e
  have ker (x) : L.left x = T.one ↔ ∃ y, f y = x := by
    constructor
    · intro h
      exact ⟨L.right x,by unfold f; rw [← h]; exact L.recover x⟩
    rintro ⟨y,rfl⟩
    exact L.fst _ _
  have h := CosetWords.diam_exact_sequence (square T L) T _ (left T L)
    (fun y => ⟨pack y T.one,L.fst _ _⟩) T f hom inj ker
  have le := Nat.add_le_add_left (Nat.mul_le_mul_left 2 dia) 1
  exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.le_add_left _ _)) (Nat.le_trans h (Nat.mul_le_mul le le))

theorem value (x y : Fin m) (k) :
    gp (square T L) (pack x y) k = pack (gp T x k) (gp T y k) := by
  have h := L.recover (gp (square T L) (pack x y) k)
  rw [Segment.gp_map (left T L),Segment.gp_map (right T L),L.fst,L.snd] at h
  exact h.symm

end

section
open SWP.Extract (pack)
open SWP.AltSample (Hit)
variable (T : FinGroup m) (L : Gain.Pair m m)

/-! ## Exact multiplicativity of power-hit counts for two coordinates -/

theorem hit_count (z y : Fin m) (k : Nat) :
    coreCard (Hit (square T L) k (pack z y)) =
      coreCard (Hit T k y) * coreCard (Hit T k z) := by
  let E := Hit (square T L) k (pack z y)
  have fst (x) (h : E x) : Hit T k z (L.left x) := by
    have e := congrArg L.left (show gp (square T L) x k = pack z y from h)
    rwa [Segment.gp_map (left T L),L.fst] at e
  have snd (x) (h : E x) : Hit T k y (L.right x) := by
    have e := congrArg L.right (show gp (square T L) x k = pack z y from h)
    rwa [Segment.gp_map (right T L),L.snd] at e
  apply fiber_constant L.left fst
  intro x hx
  apply Nat.le_antisymm
  · apply Section.card_inj L.right (fun a ha => snd a ha.1)
    intro u v hu hv e
    exact (L.recover u).symm.trans (by rw [hu.2,← hv.2,e,L.recover])
  apply Section.card_inj (pack x)
  · intro a ha
    refine ⟨?_,L.fst _ _⟩
    change gp (square T L) (pack x a) k = _
    rw [value,show gp T x k = z from hx,show gp T a k = y from ha]
  intro u v _ _ e
  have h := congrArg L.right e
  rwa [L.snd,L.snd] at h

theorem hits (z y : Fin m) (hz : m ≤ R*coreCard (Hit T k z))
    (hy : m ≤ R*coreCard (Hit T k y)) :
    m*m ≤ R*R*coreCard (Hit (square T L) k (pack z y)) := by
  rw [hit_count,Nat.mul_assoc]
  have h := Nat.mul_le_mul hy hz
  rw [Nat.mul_assoc R (coreCard _),Nat.mul_left_comm (coreCard _)] at h
  exact h

end

section

/-! ## The inner stabilizer at a point and its unique coordinate reading -/

def ActsBy (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i : Fin b) (x : Fin n) (t : Fin m) :=
  F.act x i = i ∧ ∀ a, σ x i a = conjugate T t a

variable {i j : Fin b} {v u : Fin m}

theorem ActsBy.unit (w : OrbitAction.Wreath G T F σ) (i) : ActsBy F σ T i G.one T.one :=
  ⟨F.one _,fun _ => (w.one _ _).trans (conjugate_one T _).symm⟩

theorem ActsBy.mul (w : OrbitAction.Wreath G T F σ) (p : ActsBy F σ T i x u)
    (q : ActsBy F σ T i y v) : ActsBy F σ T i (G.mul x y) (T.mul u v) :=
  ⟨by rw [F.mul,q.1,p.1],fun t => by rw [w.mul,q.1,p.2,q.2,conjugate_mul]⟩

theorem ActsBy.inv (w : OrbitAction.Wreath G T F σ) (p : ActsBy F σ T i x u) :
    ActsBy F σ T i (G.inv x) (T.inv u) := by
  have h := F.undo x i
  rw [p.1] at h
  refine ⟨h,fun t => ?_⟩
  have e := w.mul (G.inv x) x i (conjugate T (T.inv u) t)
  rw [G.inv_mul,w.one,p.1,p.2,← conjugate_mul,T.mul_inv,conjugate_one] at e
  exact e.symm

theorem ActsBy.unique (simple : SimpleQuotients.NonabelianSimple T) (p : ActsBy F σ T i x u)
    (q : ActsBy F σ T i x v) : u = v := by
  apply (SimpleQuotients.ratio_one T u v).mp
  apply Mixed.center simple
  intro t
  rw [conjugate_mul,← p.2,q.2,← conjugate_mul,T.mul_inv,conjugate_one]

def Inner (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i : Fin b) (x : Fin n) := ∃ t, ActsBy F σ T i x t

instance decBy (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i : Fin b) (x : Fin n) : DecidablePred (ActsBy F σ T i x) :=
  fun t => inferInstanceAs (Decidable (F.act x i = i ∧ ∀ a, σ x i a = conjugate T t a))

instance decInner (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i : Fin b) : DecidablePred (Inner F σ T i) := fun x => existsDec (ActsBy F σ T i x)

theorem inner_group (w : OrbitAction.Wreath G T F σ) (i) :
    FiniteSubgroup G (Inner F σ T i) := by
  refine ⟨⟨_,ActsBy.unit w i⟩,?_,?_⟩
  · rintro _ _ ⟨a,h⟩ ⟨b,h'⟩
    exact ⟨_,ActsBy.mul w h h'⟩
  rintro _ ⟨a,h⟩
  exact ⟨_,ActsBy.inv w h⟩

end

section
open SWP.Extract (pack)

/-! ## Bound the stabilizer index by destination points and outer classes -/

theorem label_index [DecidablePred H] (group : FiniteSubgroup G H)
    (f : Fin n → Fin r) (same : ∀ x y, f x = f y → H (G.mul x (G.inv y))) :
    index G Whole H ≤ r := by
  obtain ⟨c,cos,onto⟩ := numbered_cosets group
  obtain ⟨v,hv⟩ := CosetWords.finite_selection _ onto
  apply SimultaneousLinear.count (fun i => f (v i))
  intro i j e
  exact (hv i).symm.trans (((cos _ _).mpr (same _ _ e)).trans (hv j))

theorem equal_label (w : OrbitAction.Wreath G T F σ) (i : Fin b) {a : Fin m → Fin m}
    {u v : Fin m} (dest : F.act (G.inv x) i = F.act (G.inv y) i)
    (hx : ∀ t, σ (G.inv x) i t = conjugate T u (a t))
    (hy : ∀ t, σ (G.inv y) i t = conjugate T v (a t)) :
    Inner F σ T i (G.mul x (G.inv y)) := by
  let j := F.act (G.inv x) i
  have hom : KernelTests.Hom T T (σ x j) := (w.auto x j).mul
  refine ⟨σ x j (T.mul v (T.inv u)),?_,?_⟩
  · rw [F.mul,← dest,← F.mul,G.mul_inv,F.one]
  intro t
  have eq : σ x j (conjugate T u (a t)) = t := by
    unfold j
    rw [← hx,← w.mul,G.mul_inv,w.one]
  rw [w.mul,← dest,hy]
  change σ x j (conjugate T v (a t)) = _
  have f := hom.conj (T.mul v (T.inv u)) (conjugate T u (a t))
  rw [← conjugate_mul,T.mul_assoc,T.inv_mul,T.mul_one,eq] at f
  exact f

theorem labels (w : OrbitAction.Wreath G T F σ) (i : Fin b)
    {a : Fin k → Fin m → Fin m} (cover : Outer.Covers T a) :
    ∃ f : Fin n → Fin (b*k), ∀ x y, f x = f y → Inner F σ T i (G.mul x (G.inv y)) := by
  obtain ⟨p,hp⟩ := CosetWords.finite_selection _ (fun x => cover _ (w.auto (G.inv x) i))
  obtain ⟨L⟩ := Gain.pairs b k
  refine ⟨fun x => pack (F.act (G.inv x) i) (p x),?_⟩
  intro x y e
  have e₁ := congrArg L.left e
  have e₂ := congrArg L.right e
  rw [L.fst,L.fst] at e₁
  rw [L.snd,L.snd] at e₂
  obtain ⟨u,hx⟩ := hp x
  obtain ⟨v,hy⟩ := hp y
  rw [e₂] at hx
  exact equal_label w i e₁ hx hy

/-! ## One or two fixed coordinates and the uniform polynomial index bound -/

def Stabilizer (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) (T : FinGroup m)
    (i j : Fin b) (x : Fin n) := Inner F σ T i x ∧ Inner F σ T j x

instance decStab (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m)
    (T : FinGroup m) (i j) : DecidablePred (Stabilizer F σ T i j) :=
  fun x => inferInstanceAs (Decidable (Inner F σ T i x ∧ Inner F σ T j x))

theorem subgroup (w : OrbitAction.Wreath G T F σ) (i j) :
    FiniteSubgroup G (Stabilizer F σ T i j) := by
  have h := inner_group w i
  have h' := inner_group w j
  exact ⟨⟨h.1,h'.1⟩,fun _ _ a b => ⟨h.2.1 _ _ a.1 b.1,h'.2.1 _ _ a.2 b.2⟩,
    fun _ a => ⟨h.2.2 _ a.1,h'.2.2 _ a.2⟩⟩

structure Local (K : Nat) (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m)
    (T : FinGroup m) : Prop where
  simple : SimpleQuotients.NonabelianSimple T
  wreath : OrbitAction.Wreath G T F σ
  full : ∀ v : Fin b → Fin m, ∃ x, ∀ i, ActsBy F σ T i x (v i)
  points : b ≤ K^2
  outer : ∃ k, k ≤ K^2 ∧ ∃ A : Fin k → Fin m → Fin m, Outer.Covers T A

def slots (K : Nat) := K^2*K^2*(K^2*K^2)

theorem Local.index (l : Local K F σ T) (i j) :
    Section.index G Whole (Stabilizer F σ T i j) ≤ slots K := by
  obtain ⟨k,bound,a,cover⟩ := l.outer
  obtain ⟨f,h⟩ := labels l.wreath i cover
  obtain ⟨g,r⟩ := labels l.wreath j cover
  obtain ⟨L⟩ := Gain.pairs (b*k) (b*k)
  have le := Nat.mul_le_mul l.points bound
  apply Nat.le_trans _ (Nat.mul_le_mul le le)
  apply label_index (subgroup l.wreath i j) (fun x => pack (f x) (g x))
  intro x y e
  have e₁ := congrArg L.left e
  have e₂ := congrArg L.right e
  rw [L.fst,L.fst] at e₁
  rw [L.snd,L.snd] at e₂
  exact ⟨h _ _ e₁,r _ _ e₂⟩

theorem Local.read (l : Local K F σ T) {i : Fin b}
    (sub : ∀ x, H x → Inner F σ T i x) (group : FiniteSubgroup G H) :
    ∃ π, Hom G H T π ∧ ∀ x, H x → ActsBy F σ T i x (π x) := by
  have pick (x) : ∃ t, Inner F σ T i x → ActsBy F σ T i x t := by
    by_cases e : Inner F σ T i x
    · obtain ⟨t,h⟩ := e
      exact ⟨t,fun _ => h⟩
    exact ⟨T.one,fun h => (e h).elim⟩
  obtain ⟨π,h⟩ := CosetWords.finite_selection _ pick
  refine ⟨π,?_,fun x hx => h x (sub x hx)⟩
  intro x y hx hy
  exact ActsBy.unique l.simple (h _ (sub _ (group.2.1 _ _ hx hy)))
    (ActsBy.mul l.wreath (h _ (sub _ hx)) (h _ (sub _ hy)))

/-! ## Surjectivity on each inner coordinate and on any distinct pair -/

theorem Local.single (l : Local K F σ T) (i) :
    ∃ π, Onto G (Stabilizer F σ T i i) T π ∧
      ∀ x, Stabilizer F σ T i i x → ActsBy F σ T i x (π x) := by
  obtain ⟨π,h,c⟩ := l.read (i:=i) (fun _ h => h.1) (subgroup l.wreath i i)
  refine ⟨π,⟨h,?_⟩,c⟩
  intro z
  obtain ⟨x,e⟩ := l.full (fun _ => z)
  have hx : Stabilizer F σ T i i x := ⟨⟨_,e i⟩,⟨_,e i⟩⟩
  exact ⟨x,hx,ActsBy.unique l.simple (c _ hx) (e i)⟩

theorem Local.double (l : Local K F σ T) {i j : Fin b} (ne : i ≠ j)
    (L : Gain.Pair m m) :
    ∃ π, Onto G (Stabilizer F σ T i j) (square T L) π ∧
      ∀ x, Stabilizer F σ T i j x →
        ActsBy F σ T i x (L.left (π x)) ∧ ActsBy F σ T j x (L.right (π x)) := by
  obtain ⟨π,h,c⟩ := l.read (i:=i) (fun _ h => h.1) (subgroup l.wreath i j)
  obtain ⟨τ,g,d⟩ := l.read (i:=j) (fun _ h => h.2) (subgroup l.wreath i j)
  refine ⟨fun x => pack (π x) (τ x),⟨?_,?_⟩,?_⟩
  · intro x y hx hy
    dsimp only [square]
    rw [L.fst,L.snd,L.fst,L.snd,h x y hx hy,g x y hx hy]
  · intro z
    obtain ⟨x,e⟩ := l.full (fun p => if i = p then L.left z else L.right z)
    have hx : Stabilizer F σ T i j x := ⟨⟨_,e i⟩,⟨_,e j⟩⟩
    have a := ActsBy.unique l.simple (c _ hx) (e i)
    have b := ActsBy.unique l.simple (d _ hx) (e j)
    rw [ite_eq_left rfl] at a
    rw [ite_eq_right ne] at b
    refine ⟨x,hx,?_⟩
    rw [a,b,L.recover]
  intro x hx
  dsimp only
  rw [L.fst,L.snd]
  exact ⟨c x hx,d x hx⟩

end

end SWP.LocalActions
