import SWP.S03GroupWords.Classical.RestrictionJoin

/-! # The number of disjoint moves is bounded by rank change -/

namespace SWP.Restriction
open SWP.PositiveWalk SWP.Pairing
open SWP.Rank (Rows mv Independent tr zeros)
variable {R : Type} [Field R] {a b n d e k m s r : Nat} {G : FinGroup n} {U A P : Fin n → Prop}
  {g x y z t : Fin n}

section
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}
open Rank (weighted distribute)

theorem one_term (X Y : Fin a → Vec R b) (w : Vec R a) (j : Fin a)
    (e : ∀ i, weighted X w i = weighted Y w i)
    (x : ∀ l, l ≠ j → ∀ i, X l i = 0) (y : ∀ l i, Y l i = 0)
    (ne : w j ≠ 0) (nz : NZ (X j)) : False := by
  apply nz
  intro i
  apply mul_left_cancel₀ ne
  have p : weighted X w i = w j * X j i :=
    total_one (f:=fun k => w k * X k i) j (fun k h => by rw [x k h,mul_zero])
  have q : weighted Y w i = w j * Y j i :=
    total_one (f:=fun k => w k * Y k i) j (fun k _ => by rw [y,mul_zero])
  rw [← p,e,q,y]

theorem apply_both {X Y : Fin a → Vec R b} {w : Vec R a}
    (e : ∀ i, weighted X w i = weighted Y w i) (M : Mat R b) (i) :
    weighted (fun j => mv M (X j)) w i = weighted (fun j => mv M (Y j)) w i :=
  (distribute M X w i).symm.trans ((Rank.mv_congr _ e i).trans (distribute M Y w i))

variable [DecidableEq R]

theorem no_sum (D : Rep G U L) (N : Normal G U A) (h : Simple L A V)
    {f g : Fin a → Fin n} (mem : ∀ i, U (f i)) (mem' : ∀ i, U (g i))
    (inj : ∀ i j, Rel G L A V (f i) (f j) → i = j)
    (dis : ∀ i j, ¬Rel G L A V (f i) (g j)) {X Y : Fin a → Vec R b}
    (p : ∀ i, Fib G L V (f i) (X i)) (q : ∀ i, Fib G L V (g i) (Y i))
    {w : Vec R a} (j : Fin a) (ne : w j ≠ 0) (nz : NZ (X j))
    (e : ∀ i, weighted X w i = weighted Y w i) : False := by
  apply isolate D N h (mem j) (p j) nz f mem
  intro B keep live kill
  apply isolate D N h (mem j) (keep _ (mem j) _ (p j)) live g mem'
  intro C _ nz' kill'
  apply one_term _ _ w j (apply_both (apply_both e B) C) _ _ ne nz'
  · intro l ne' i
    have z := kill l (fun r => ne' (inj j l r).symm) _ (p l)
    exact (Rank.mv_congr _ z i).trans (Rank.mv_zeros _ _)
  exact fun l => kill' l (dis _ _) _ (keep _ (mem' l) _ (q l))

theorem disjoint_moves (D : Rep G U L) (N : Normal G U A) (h : Simple L A V)
    (ht : U t) (B : Rank.Change (L t) k) (f : Fin a → Fin n) (mem : ∀ i, U (f i))
    (inj : ∀ i j, Rel G L A V (f i) (f j) → i = j)
    (dis : ∀ i j, ¬Rel G L A V (f i) (G.mul t (f j))) : a ≤ k := by
  obtain ⟨X,hX⟩ := CosetWords.finite_selection _ (fun i => (h.fib D N (mem i)).live)
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨w,z,j,ne⟩ := Rank.null_vector (Rank.mm B.coord (tr X)) lt
  have fix : Rank.FixedBy (L t) (weighted X w) := by
    apply (B.kernel _).mpr
    intro i
    rw [Rank.mv_congr _ (Rank.weighted_mv X w),← Rank.mv_mm,z]
  exact no_sum D N h mem (fun i => D.prod ht (mem i)) inj dis (fun i => (hX i).1)
    (fun i => D.shift h.toSubspace ht (mem i) (hX i).1) j ne (hX j).2
    (fun i => (fix i).symm.trans (distribute _ _ _ i))

end

section

/-! ## A greedy choice of disjoint directed edges -/

def Plenty (D : Fin a → Prop) (k : Nat) :=
  ∀ ⦃m⦄, k < m → ∀ f : Fin m → Fin a, (∀ i j, f i = f j → i = j) → ∃ i, D (f i)

theorem Plenty.omit_one {D B : Fin a → Prop} (h : Plenty D k) [DecidablePred B]
    (uniq : ∀ i j, B i → B j → i = j) : Plenty (fun x => ¬B x ∧ D x) (k+1) := by
  intro m gt f inj
  obtain ⟨i,p⟩ := h (Nat.lt_of_succ_lt gt) f inj
  by_cases b : B (f i)
  · cases m with
    | zero => exact i.elim0
    | succ m =>
      obtain ⟨j,hj⟩ := h (Nat.lt_of_succ_lt_succ gt) (fun x => f (Rank.skip i x))
        (fun u v e => inject i u v (inj _ _ e))
      exact ⟨_,fun q => miss i j (inj _ _ (uniq _ _ q b)),hj⟩
  exact ⟨i,b,p⟩

variable {E : Fin n → Fin n → Prop} {f : Fin a → Fin n}

def Away (G : FinGroup n) (t : Fin n) (E : Fin n → Fin n → Prop)
    (f : Fin a → Fin n) (i j : Fin a) :=
  i ≠ j ∧ ¬E (f i) (G.mul t (f j)) ∧ ¬E (f j) (G.mul t (f i))

theorem available [DecidableRel E] (C : Compatible G U E) (ht : U t) (mem : ∀ i, U (f i))
    (inj : ∀ i j, E (f i) (f j) → i = j) (g : Fin k → Fin a) :
    Plenty (fun x => ∀ j, Away G t E f x (g j)) (3*k) := by
  induction k with
  | zero =>
    intro m gt p _
    exact ⟨⟨0,gt⟩,fun j => j.elim0⟩
  | succ k ih =>
    let p := g (Rank.first k)
    have h := ih (fun j => g j.succ)
    have b := h.omit_one (B:=fun i => E (f p) (G.mul t (f i)))
      (fun i j u v => inj i j ((C.act ht (mem i) (mem j)).mp (C.trans (C.symm u) v)))
    have c := b.omit_one (B:=fun i => E (f i) (G.mul t (f p)))
      (fun i j u v => inj i j (C.trans u (C.symm v)))
    have d := c.omit_one (B:=fun i => i = p) (fun i j u v => u.trans v.symm)
    intro m gt z iz
    obtain ⟨i,u,v,w,r⟩ := d gt z iz
    exact ⟨i,Rank.allRows ⟨u,v,w⟩ r⟩

theorem pack [DecidableRel E] (C : Compatible G U E) (ht : U t) (mem : ∀ i, U (f i))
    (inj : ∀ i j, E (f i) (f j) → i = j) (moved : ∀ i, ¬E (G.mul t (f i)) (f i))
    (fit : ∀ l, l < k → 3*l < a) :
    ∃ g : Fin k → Fin n, (∀ i, U (g i)) ∧ (∀ i j, E (g i) (g j) → i = j) ∧
      (∀ i j, ¬E (g i) (G.mul t (g j))) := by
  suffices h : ∃ g : Fin k → Fin a, (∀ i j, g i = g j → i = j) ∧
      ∀ i j, ¬E (f (g i)) (G.mul t (f (g j))) by
    obtain ⟨g,hg,d⟩ := h
    exact ⟨fun i => f (g i),fun i => mem _,fun i j e => hg i j (inj _ _ e),d⟩
  induction k with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨g,hg,d⟩ := ih (fun l h => fit l (Nat.lt_succ_of_lt h))
    obtain ⟨x,p⟩ := available C ht mem inj g (fit k (Nat.lt_succ_self _)) id (fun _ _ h => h)
    refine ⟨Rank.cons x g,?_,?_⟩
    · refine Rank.allRows (Rank.allRows (fun _ => rfl) ?_) (fun i => Rank.allRows ?_ ?_)
      · exact fun j e => ((p j).1 e).elim
      · exact fun e => ((p i).1 e.symm).elim
      exact fun j e => congrArg Fin.succ (hg i j e)
    exact Rank.allRows (Rank.allRows (fun e => moved x (C.symm e)) (fun i => (p i).2.1))
      (fun i => Rank.allRows (p i).2.2 (d i))

end

section
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}
variable [DecidableEq R]

/-! ## All translates of a simple submodule have the same kernel -/

theorem few (D : Rep G U L) (N : Normal G U A) (h : Simple L A V)
    [DecidableRel (Rel G L A V)] (ht : U t) (r : Bound (L t) 2) :
    Few G U t (Rel G L A V) := by
  intro f mem moved
  let P := fun i j => i ≠ j ∧ Rel G L A V (f i) (f j)
  have dec (i) : (∃ j, P i j) ∨ ¬∃ j, P i j := by
    rcases Rank.finite (P:=P i) (fun _ => Decidable.em _) with l|r
    · exact .inl l
    exact .inr (fun ⟨j,p⟩ => r j p)
  rcases Rank.finite (P:=fun i => ∃ j, P i j) dec with ok|no
  · exact ok
  have inj : ∀ i j, Rel G L A V (f i) (f j) → i = j := fun i j e =>
    Decidable.byContradiction (fun ne => no i ⟨j,ne,e⟩)
  obtain ⟨g,mem',inj',dis⟩ := pack (k:=3) (compatible D N h.toSubspace) ht mem inj moved
    (fun _ lt => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ lt)) (by decide))
  obtain ⟨k,le,⟨B⟩⟩ := r
  exact (Nat.not_succ_le_self 2 (Nat.le_trans (disjoint_moves D N h ht B g mem' inj' dis) le)).elim

theorem same_decidable (S : Source G U L) (N : Normal G U A) (h : Simple L A V)
    [DecidableRel (Rel G L A V)] (hx : U x) (hy : U y) : Rel G L A V x y := by
  have C := compatible S.toRep N h.toSubspace
  have every : ∀ g, U g → ∀ x, U x → Rel G L A V (G.mul g x) x := by
    intro g hg
    apply S.induct (fun a => ∀ x, U x → Rel G L A V (G.mul a x) x) _ _ _ hg
    · intro z _
      rw [G.one_mul]
      exact C.refl _
    · intro u v _ hv p q z hz
      rw [G.mul_assoc]
      exact C.trans (p _ (S.toRep.prod hv hz)) (q z hz)
    intro t ht B r z hz
    exact B.fixes S.group C ht (few S.toRep N h ht r) hz
  have a := every (G.mul x (G.inv y)) (S.toRep.prod hx (S.toRep.inv hy)) y hy
  rwa [G.mul_assoc,G.inv_mul,G.mul_one] at a

theorem same_kernel (S : Source G U L) (N : Normal G U A) (h : Simple L A V)
    (hx : U x) (hy : U y) (hz : K G L A V x z) : K G L A V y z := by
  refine ⟨hz.1,?_⟩
  intro v hv i
  apply Decidable.byContradiction
  intro no
  apply decisions (Rel G L A V)
  intro dec
  exact no (((same_decidable S N h hx hy z).mp hz).2 v hv i)

end

section
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}

/-! ## Dimension of proper simple submodules and the span of translates -/

theorem translate_span (D : Rep G U L) (irr : Irreducible L U)
    (h : Subspace V) (live : Live V) (k : Subspace W) (closed : Closed W)
    (incl : ∀ x, U x → ∀ v, Fib G L V x v → W v) : ∀ v, W v := by
  let T := fun v => ∀ x, U x → W (mv (L x) v)
  have q : Module L U T := by
    refine ⟨⟨fun x _ => (k.pre L x).zero,?_,?_⟩,?_⟩
    · exact fun {_ _} e p x hx => (k.pre L x).same e (p x hx)
    · exact fun {_ _} s p r x hx => (k.pre L x).add s (p x hx) (r x hx)
    exact fun {y} hy {w} p x hx => k.same (D.mul hx hy w) (p _ (D.prod hx hy))
  obtain ⟨w,hw,nz⟩ := live
  have t : T w := fun x hx => incl x hx _ (h.same (fun i => (D.cancel hx w i).symm) hw)
  intro v
  apply closed
  intro no
  exact irr T q ⟨w,t,nz⟩ v (fun p => no (k.same (D.one v) (p _ D.group.1)))

variable [DecidableEq R]

theorem proper_small (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (out : ¬V v) : Capacity V 2 := by
  intro a F ind col
  apply Nat.le_of_not_gt
  intro gt
  apply irr V ⟨h.toSubspace,?_⟩ h.live v out
  intro x hx
  apply S.induct (fun x => ∀ w, V w → V (mv (L x) w)) _ _ _ hx
  · exact fun w hw => h.same (fun i => (S.one w i).symm) hw
  · exact fun _ _ hy hz p q w hw => h.same (fun i => (S.mul hy hz w i).symm) (p _ (q _ hw))
  intro t ht _ r
  obtain ⟨k,le,⟨B⟩⟩ := r
  obtain ⟨z,eq,i,ne⟩ := Rank.null_vector (Rank.mm B.coord F) (Nat.lt_of_le_of_lt le gt)
  have p := h.weighted col z
  have fix := (B.kernel (mv F z)).mpr (fun i => (Rank.mv_mm _ _ _ i).symm.trans (eq i))
  have nz : NZ (mv F z) := fun e => ne (ind _ e i)
  have m := h.pre S.toRep N ht
  exact h.meet m.toModule m.closed p (h.same (fun j => (fix j).symm) p) nz

theorem translate_small (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (out : ¬V v) (hx : U x) : Capacity (Fib G L V x) 2 :=
  proper_small S N irr (h.fib S.toRep N hx) (v:=mv (L x) v)
    (fun p => out (h.same (S.toRep.cancel hx v) p))

theorem cap_range (F : Rows R b a) : Capacity (Rank.Range F) a := by
  intro m M ind col
  obtain ⟨Y,hY⟩ := CosetWords.finite_selection _ col
  apply Independent.bound (M:=tr Y)
  intro v eq
  apply ind v
  intro i
  have e : ∀ j, M i j = Rank.mm F (tr Y) i j := fun j => (hY j i).symm
  exact (dot_congr e (fun _ => rfl)).trans ((Rank.mv_mm _ _ _ i).trans
    ((Rank.mv_congr _ eq i).trans (Rank.mv_zeros _ _)))

theorem Bound.limit (p : Bound M d) : Capacity (Rank.Range (Rank.diff M)) d := by
  obtain ⟨k,le,⟨B⟩⟩ := p
  intro a F ind col
  apply Nat.le_trans _ le
  apply cap_range B.out F ind
  intro j
  obtain ⟨x,h⟩ := col j
  exact ⟨mv B.coord x,fun i => (B.value x i).symm.trans (h i)⟩

end

section
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}
variable [DecidableEq R]

/-! ## Moving one vector in each independent simple translate -/

omit [DecidableEq R] in
theorem outside_translate (D : Rep G U L) (irr : Irreducible L U)
    (h : Simple L A V) (k : Subspace W) (c : Closed W) (cap : Capacity W m)
    (small : m < b) (run : ∀ x, U x → ∀ w, Fib G L V x w → ¬W w → False) : False := by
  have p := translate_span D irr h.toSubspace h.live k c (fun x hx w hw => c _ (run x hx w hw))
  exact cap.proper small c (fun v no => no (p v))

theorem everywhere (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (hx : U x) (fix : K G L A V x z) :
    ∀ v, Rank.FixedBy (L z) v := by
  let P := fun y => y = z
  have p : ∀ y, U y → ∀ w, Fib G L V y w → Fixed L P w := by
    intro y hy w hw a ha
    change a = z at ha
    subst a
    exact (same_kernel S N h hx hy fix).2 w hw
  exact fun v => translate_span S.toRep irr h.toSubspace h.live
    (fixed_space L P) (fixed_closed _ _) p v z rfl

theorem another (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (hz : A z) (ne : ¬Rank.FixedBy (L z) u)
    (k : Module L A W) (c : Closed W) (cap : Capacity W m) (small : m < b)
    (run : ∀ x, U x → ∀ v, Fib G L V x v → Rank.Range (Rank.diff (L z)) v → ¬W v → False) :
    False := by
  apply outside_translate S.toRep irr h k.toSubspace c cap small
  intro x hx w hw no
  have d := h.fib S.toRep N hx
  apply ne
  apply everywhere S N irr h hx _ u
  refine ⟨hz,?_⟩
  intro y hy i
  apply Decidable.byContradiction
  intro q
  have live : NZ (mv (Rank.diff (L z)) y) :=
    fun r => q (((Rank.fixed_kernel _ _).mpr r) i)
  have p := d.diff (d.stable hz hy) hy
  exact run _ hx _ p ⟨y,fun _ => rfl⟩ (fun a => no (d.meet k c p a live w hw))

def Copies (L : Fin n → Mat R b) (A : Fin n → Prop) (z) (a : Nat) :=
  ∃ W, Module L A W ∧ Closed W ∧ Capacity W (2*a) ∧
    ∃ F : Rows R b a, Independent F ∧ ∀ i, W (tr F i) ∧ Rank.Range (Rank.diff (L z)) (tr F i)

theorem copies_zero (L : Fin n → Mat R b) (A : Fin n → Prop) (z) : Copies L A z 0 := by
  let F := fun _ : Fin b => zeros R 0
  have B := empty_indep R b
  refine ⟨Rank.Range F,⟨range_space F,?_⟩,range_closed B,cap_range F,
    F,B,fun i => Fin.elim0 i⟩
  rintro g _ v ⟨x,p⟩
  exact ⟨x,fun i => ((Rank.mv_congr (L g) (fun j => (p j).symm) i).trans
    (Rank.mv_zeros _ _)).symm⟩

theorem copies (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (out : ¬V v) (hz : A z) (ne : ¬Rank.FixedBy (L z) u)
    (size : 2*a ≤ b) (run : Copies L A z a → False) : False := by
  induction a with
  | zero => exact run (copies_zero _ _ _)
  | succ a ih =>
    have lt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self a)
      (show 0 < 2 by decide)) size
    apply ih (Nat.le_of_lt lt)
    rintro ⟨W,k,c,cap,F,ind,col⟩
    apply another S N irr h hz ne k c cap lt
    intro x hx y p r q
    have m := (h.fib S.toRep N hx).toModule
    have t := k.plus m
    have cp : Capacity (Plus W (Fib G L V x)) (2*a+2) := cap.plus (translate_small S N irr h out hx) k.toSubspace m.toSubspace
    have neq : ¬Rank.Range F y := fun d => q (k.in_range (fun i => (col i).1) d)
    apply run
    refine ⟨_,t.complete,complete_closed _,cp.complete,extend y F,extend_indep ind neq,?_⟩
    exact Rank.allRows ⟨fun no => no (in_right k.toSubspace p),r⟩
      (fun i => ⟨fun no => no (in_left (col i).1 m.toSubspace),(col i).2⟩)

theorem low_change (S : Source G U L) (N : Normal G U A) (irr : Irreducible L U)
    (h : Simple L A V) (out : ¬V v) (hz : A z) (low : Bound (L z) 4) :
    ∀ w, Rank.FixedBy (L z) w := by
  intro w i
  apply Decidable.byContradiction
  intro no
  apply copies (a:=5) S N irr h out hz (u:=w) (fun p => no (p i))
    (Nat.le_trans (by decide) S.size)
  rintro ⟨_,_,_,_,F,ind,col⟩
  exact Nat.not_succ_le_self 4 (low.limit F ind (fun i => (col i).2))

end

section
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}

/-! ## Commutator ranks and commuting operators -/

def Commute (M T : Mat R b) := ∀ v i, mv M (mv T v) i = mv T (mv M v) i

theorem Normal.comm (N : Normal G U A) (hx : A x) (ht : U t) :
    A (SimpleQuotients.comm G x t) := by
  have h := N.group.2.1 _ _ hx (N.conj ht (N.group.2.2 _ hx))
  unfold SimpleQuotients.comm conjugate
  unfold conjugate at h
  rwa [G.mul_assoc,G.mul_assoc,← G.mul_assoc t]

theorem Rep.inv_fixed (D : Rep G U L) (ht : U t) (p : Rank.FixedBy (L t) v) :
    Rank.FixedBy (L (G.inv t)) v :=
  fun i => (Rank.mv_congr _ (fun j => (p j).symm) i).trans (D.cancel ht v i)

theorem Rep.comm_fixed (D : Rep G U L) (hx : U x) (ht : U t)
    (a : Rank.FixedBy (L t) v) (b : Rank.FixedBy (L t) (mv (L (G.inv x)) v)) :
    Rank.FixedBy (L (SimpleQuotients.comm G x t)) v := by
  intro i
  exact (D.mul (D.conj hx ht) (D.inv ht) v i).trans
    ((Rank.mv_congr _ (D.inv_fixed ht a) i).trans (D.fix_conj hx ht b i))

theorem comm_bound [DecidableEq R] (D : Rep G U L) (hx : U x) (ht : U t)
    (small : Bound (L t) m) : Bound (L (SimpleQuotients.comm G x t)) (m+m) := by
  obtain ⟨k,le,⟨B⟩⟩ := small
  obtain ⟨r,_,⟨C⟩⟩ := Rank.rank_exists (L (SimpleQuotients.comm G x t))
  refine ⟨r,Nat.le_trans ?_ (Nat.add_le_add le le),⟨C⟩⟩
  apply Rank.combined (Rank.mm B.coord C.lift) (Rank.mm B.coord (Rank.mm (L (G.inv x)) C.lift))
  intro z p q i
  have f := (B.kernel (mv C.lift z)).mpr (fun j => (Rank.mv_mm _ _ _ j).symm.trans (p j))
  have g : Rank.FixedBy (L t) (mv (L (G.inv x)) (mv C.lift z)) := by
    apply (B.kernel _).mpr
    intro j
    exact (Rank.mv_congr _ (fun i => (Rank.mv_mm _ _ _ i).symm) j).trans
      ((Rank.mv_mm _ _ _ j).symm.trans (q j))
  exact (C.section_eq z i).symm.trans ((C.kernel _).mp (D.comm_fixed hx ht f g) i)

theorem commute_of_comm (D : Rep G U L) (hx : U x) (ht : U t)
    (fix : ∀ v, Rank.FixedBy (L (SimpleQuotients.comm G x t)) v) : Commute (L x) (L t) := by
  have prod : G.mul (SimpleQuotients.comm G x t) (G.mul t x) = G.mul x t := by
    rw [SimpleQuotients.comm,conjugate,G.mul_assoc _ (G.inv t),move_back,G.mul_assoc _ (G.inv x),
      G.inv_mul,G.mul_one]
  have u : U (SimpleQuotients.comm G x t) := D.prod (D.conj hx ht) (D.inv ht)
  intro v i
  rw [← D.mul hx ht,← prod,D.mul u (D.prod ht hx),fix _,D.mul ht hx]

theorem central (S : Source G U L) (M : Mat R b)
    (gen : ∀ t, U t → Grid G U t → Bound (L t) 2 → Commute M (L t))
    (hy : U y) : Commute M (L y) := by
  apply S.induct (fun z => Commute M (L z)) _ _ gen hy
  · exact fun v i => (Rank.mv_congr M (S.one v) i).trans (S.one _ _).symm
  intro x z hx hz p q v i
  rw [Rank.mv_congr _ (S.mul hx hz v),p,Rank.mv_congr _ (q v),← S.mul hx hz]

/-! ## From a commuting action to a scalar by an invariant eigenspace -/

def Eig (M : Mat R b) (c : R) (v : Vec R b) := ∀ i, mv M v i = c * v i
def HasEigen (M : Mat R b) := ∃ c, Live (Eig M c)
def IsScalar (M : Mat R b) := ∃ c, ∀ v, Eig M c v
def Nonscalar (L : Fin n → Mat R b) (A : Fin n → Prop) := ∃ x, A x ∧ ¬IsScalar (L x)

theorem eig_space (M : Mat R b) (c : R) : Subspace (Eig M c) := by
  refine ⟨fun i => (Rank.mv_zeros M i).trans (mul_zero c).symm,?_,?_⟩
  · intro u v e p i
    rw [Rank.mv_congr _ (fun j => (e j).symm),p i,e]
  intro u v s p q i
  rw [Rank.mv_linear,p i,q i,combine,mul_add,← mul_assoc,← mul_assoc c,mul_comm s c]

theorem eig_stable {T : Mat R b} {c : R} (p : Commute M T) (h : Eig M c v) :
    Eig M c (mv T v) := by
  have eq : ∀ j, mv M v j = combine c v (zeros R b) j :=
    fun j => (h j).trans (add_zero _).symm
  intro i
  rw [p v i,Rank.mv_congr _ eq,Rank.mv_linear]
  exact (congrArg (fun z => c * mv T v i + z) (Rank.mv_zeros T i)).trans (add_zero _)

theorem schur [DecidableEq R] (irr : Irreducible L A) (eigen : HasEigen M)
    (p : ∀ x, A x → Commute M (L x)) : IsScalar M := by
  obtain ⟨c,live⟩ := eigen
  have m : Module L A (Eig M c) :=
    ⟨eig_space _ _,fun {_} hx {_} h => eig_stable (p _ hx) h⟩
  exact ⟨c,fun v i => Decidable.byContradiction
    (fun no => irr _ m live v (fun q => no (q i)))⟩

theorem central_scalar [DecidableEq R] (S : Source G U L)
    (irr : Irreducible L U) (hx : U x) (eigen : HasEigen (L x))
    (p : ∀ t, U t → Grid G U t → Bound (L t) 2 →
      ∀ v, Rank.FixedBy (L (SimpleQuotients.comm G x t)) v) : IsScalar (L x) :=
  schur irr eigen (fun _ hy => central S _ (fun _ ht B r =>
    commute_of_comm S.toRep hx ht (p _ ht B r)) hy)

theorem live (L : Fin n → Mat R b) (h : Nonscalar L A) (incl : ∀ x, A x → U x)
    [DecidableEq R] : ∃ x, U x ∧ ∃ v, ¬Rank.FixedBy (L x) v := by
  obtain ⟨x,hx,ne⟩ := h
  have step : ∃ j : Fin b, ¬Rank.FixedBy (L x) (unit j) := by
    have dec (j : Fin b) : (¬Rank.FixedBy (L x) (unit j)) ∨ ¬¬Rank.FixedBy (L x) (unit j) := by
      rcases Rank.finite (P:=fun i => mv (L x) (unit j) i ≠ unit j i)
        (fun _ => Decidable.em _) with ⟨i,no⟩|all
      · exact .inl (fun p => no (p i))
      exact .inr (fun no => no (fun i => Decidable.byContradiction (all i)))
    rcases Rank.finite (P:=fun j : Fin b => ¬Rank.FixedBy (L x) (unit j))
      dec with a|p
    · exact a
    apply False.elim
    apply ne
    refine ⟨1,?_⟩
    intro v i
    rw [one_mul]
    have eq : ∀ j, L x i j = unit i j := by
      intro j
      have f : Rank.FixedBy (L x) (unit j) := fun i => Decidable.byContradiction
        (fun no => p j (fun f => no (f i)))
      exact (Rank.mv_unit _ _ i).symm.trans ((f i).trans (eye_at j i))
    exact (dot_congr eq (fun _ => rfl)).trans (unit_dot _ _)
  obtain ⟨j,q⟩ := step
  exact ⟨x,incl _ hx,_,q⟩

end

section
variable {L : Fin n → Mat R b} [DecidableEq R]

/-! ## Restriction to a nonscalar normal subgroup -/

/-- Only an eigenvalue for one nonscalar element is used. -/
theorem irreducible (S : Source G U L) (N : Normal G U A)
    (irr : Irreducible L U) (hx : A x) (ne : ¬IsScalar (L x)) (eigen : HasEigen (L x)) :
    Irreducible L A := by
  intro V m h v no
  have p : Live (fun u => ¬V u → False) := by
    obtain ⟨u,hu,nz⟩ := h
    exact ⟨u,fun q => q hu,nz⟩
  apply minimal (m:=b) m.complete (complete_closed V) p (capacity (fun u => ¬V u → False))
  intro W simple incl
  have out : ¬W v := fun a => incl v a no
  apply ne
  apply central_scalar S irr (N.sub hx) eigen
  intro t ht _ r
  exact low_change S N irr simple out (N.comm hx ht) (comm_bound S.toRep (N.sub hx) ht r)

/-- Lemma 3.22 for the paired action, with the eigenvalue property
of the coefficient field explicit. A normal subgroup of the image
is represented by its inverse image in the generating group. -/
theorem constituent_normal {H : Ambient G R 64 e} {Δ : Mat R 64 → R}
    (W : Constituent.Quot H b) (full : Full H) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p)) (L : Fin n → Mat R b)
    (act : ∀ x, Constituent.Group H Δ P x → Constituent.Acts W x (L x))
    (eigen : ∀ x, Constituent.Group H Δ P x → HasEigen (L x))
    (irr : Irreducible L (Constituent.Group H Δ P))
    (N : Normal G (Constituent.Group H Δ P) A) (ns : Nonscalar L A) : Irreducible L A := by
  have S := source W full det lin act (live L ns (fun _ h => N.sub h))
  obtain ⟨x,hx,ne⟩ := ns
  exact irreducible S N irr hx ne (eigen _ (N.sub hx))

end

end SWP.Restriction
