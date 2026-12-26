import SWP.S03GroupWords.Classical.RestrictionGrid

/-! # Independent columns and descent to a simple submodule -/

namespace SWP.Restriction
open SWP.PositiveWalk SWP.Pairing
open SWP.Rank (Rows mv Independent Basis tr zeros)
variable {R : Type} [Field R] {a b n d e k m s r : Nat} {G : FinGroup n} {U A P : Fin n → Prop}
  {g x y z t : Fin n}
variable {L : Fin n → Mat R b} {V W Y : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}

section

def extend (v : Vec R b) (F : Rows R b a) : Rows R b (a+1) :=
  fun i => Rank.cons (v i) (F i)

theorem extend_at (v : Vec R b) (F : Rows R b a) (x : Vec R (a+1)) (i) :
    mv (extend v F) x i = v i*x (Rank.first a) + mv F (Rank.tail x) i := rfl

theorem extend_indep [DecidableEq R] (p : Independent F) (q : ¬Rank.Range F v) :
    Independent (extend v F) := by
  intro x z
  have h : x (Rank.first a) = 0 := by
    apply Decidable.byContradiction
    intro ne
    exact q ((range_space F).recover (w:=mv F (Rank.tail x)) ne ⟨_,fun _ => rfl⟩ z)
  refine Rank.allRows h (p (Rank.tail x) ?_)
  intro i
  have e := z i
  rwa [extend_at,h,mul_zero,zero_add] at e

def Capacity (V : Vec R b → Prop) (m : Nat) :=
  ∀ {a}, ∀ F : Rows R b a, Independent F → (∀ i, V (tr F i)) → a ≤ m

variable [DecidableEq R]

theorem capacity (V : Vec R b → Prop) : Capacity V b := fun _ h _ => h.bound

theorem Capacity.drop (h : Capacity V (m+1)) (k : Subspace W)
    (incl : ∀ x, W x → V x) (p : V v) (q : ¬W v) : Capacity W m := by
  intro a F ind col
  exact Nat.le_of_succ_le_succ (h (extend v F)
    (extend_indep ind (fun r => q (k.in_range col r)))
    (Rank.allRows p (fun i => incl _ (col i))))

theorem empty_indep (R : Type) [Field R] (b : Nat) :
    Independent (fun _ : Fin b => zeros R 0) := fun _ _ i => Fin.elim0 i

theorem Capacity.not_live (h : Capacity V 0) (p : Live V) : False := by
  obtain ⟨v,hv,nz⟩ := p
  have ne : ¬Rank.Range (fun _ : Fin b => zeros R 0) v := by
    rintro ⟨x,h⟩
    exact nz (fun i => (h i).symm)
  exact Nat.not_succ_le_zero 0 (h _ (extend_indep (empty_indep R b) ne)
    (Rank.allRows hv (fun i => Fin.elim0 i)))

omit [DecidableEq R] in
theorem Module.complete (h : Module L A V) : Module L A (fun v => ¬V v → False) := by
  refine ⟨⟨fun no => no h.zero,?_,?_⟩,?_⟩
  · exact fun {_ _} eq p no => p (fun u => no (h.same eq u))
  · exact fun {_ _} s p q no => p (fun u => q (fun v => no (h.add s u v)))
  exact fun {_} hg {_} p no => p (fun v => no (h.stable hg v))

omit [DecidableEq R] [Field R] in
theorem complete_closed (V : Vec R b → Prop) : Closed (fun v => ¬V v → False) :=
  fun _ k no => k (fun h => h no)

/-- Descend by strict dimension loss. The continuation expresses
existence inside a proof by contradiction, without choosing a basis. -/
theorem minimal (h : Module L A V) (c : Closed V) (p : Live V) (cap : Capacity V m)
    (k : ∀ W, Simple L A W → (∀ v, W v → V v) → False) : False := by
  induction m generalizing V with
  | zero => exact cap.not_live p
  | succ m ih =>
    apply k V _ (fun _ hv => hv)
    refine ⟨h,p,c,?_⟩
    intro W modW cw live incl v hv
    apply cw
    intro no
    exact ih modW cw live (cap.drop modW.toSubspace incl hv no)
      (fun Y sy sub => k Y sy (fun _ hy => incl _ (sub _ hy)))

end

section

/-! ## Bases and dimension comparisons without a global choice principle -/

theorem cols (h : Basis V F) (i) : V (tr F i) :=
  (h.span _).mpr ⟨unit i,Rank.mv_unit _ i⟩

theorem columns_zero (F : Rows R b 0) (x) (i) : mv F x i = 0 := rfl

variable [DecidableEq R]

theorem dependence (ne : ¬Independent F) :
    ∃ x, Rank.Kernel F x ∧ NZ x := by
  obtain ⟨f,r,⟨D⟩⟩ := Rank.resolve F
  cases f with
  | zero =>
    apply False.elim
    apply ne
    intro v e
    obtain ⟨x,h⟩ := (D.basis.span v).mp e
    exact fun i => (h i).symm.trans (columns_zero _ _ _)
  | succ f =>
    let i := Rank.first f
    refine ⟨tr D.free i,cols D.basis i,?_⟩
    intro z
    have e := D.basis.indep (unit i) (fun j => (Rank.mv_unit _ _ j).trans (z j)) i
    exact zero_ne_one (e.symm.trans (unit_eq _))

theorem range_closed (p : Independent F) : Closed (Rank.Range F) := by
  intro v h
  have ne : ¬Independent (extend v F) := by
    intro ind
    apply h
    rintro ⟨x,e⟩
    have a := ind (Rank.cons (-1) x) (by
      intro i
      rw [extend_at]
      change v i*(-1)+mv F x i = 0
      rw [mul_neg,mul_one,e,neg_add_cancel]) (Rank.first a)
    have eq : (-1:R) = 0 := a
    exact zero_ne_one ((zero_add 1).symm.trans
      ((congrArg (fun z : R => z+1) eq.symm).trans (neg_add_cancel 1))).symm
  obtain ⟨x,z,nz⟩ := dependence ne
  have live : x (Rank.first a) ≠ 0 := by
    intro q
    apply nz
    refine Rank.allRows q (p (Rank.tail x) ?_)
    intro i
    have e := z i
    rwa [extend_at,q,mul_zero,zero_add] at e
  exact (range_space F).recover (w:=mv F (Rank.tail x)) live ⟨_,fun _ => rfl⟩ z

theorem basis (h : Subspace V) (cap : Capacity V m)
    (k : ∀ {a}, ∀ F : Rows R b a, a ≤ m → Basis V F → False) : False := by
  induction m with
  | zero =>
    let F := fun _ : Fin b => zeros R 0
    apply k F (Nat.le_refl _)
    refine ⟨empty_indep _ _,fun v => ⟨?_,h.in_range (fun i => Fin.elim0 i)⟩⟩
    intro p
    exact ⟨zeros R 0,fun i => (Decidable.byContradiction (fun ne : v i ≠ 0 =>
      cap.not_live ⟨v,p,fun z => ne (z i)⟩)).symm⟩
  | succ m ih =>
    apply split (∃ F : Rows R b (m+1), Independent F ∧ ∀ i, V (tr F i))
    intro branch
    cases branch with
    | isTrue yes =>
      obtain ⟨F,ind,col⟩ := yes
      apply k F (Nat.le_refl _)
      refine ⟨ind,fun v => ⟨?_,h.in_range col⟩⟩
      intro p
      apply range_closed ind
      intro q
      exact Nat.not_succ_le_self _ (cap _ (extend_indep ind q) (Rank.allRows p (fun i => col i)))
    | isFalse no =>
      apply ih _ (fun F le t => k F (Nat.le_succ_of_le le) t)
      intro a F ind col
      rcases Nat.eq_or_lt_of_le (cap F ind col) with e|lt
      · subst a
        exact (no ⟨F,ind,col⟩).elim
      exact Nat.le_of_lt_succ lt

omit [DecidableEq R] in
theorem Capacity.proper (cap : Capacity V a) (small : a < b) (c : Closed V)
    (k : ∀ v, ¬V v → False) : False := by
  have i : Independent (eye R b) := fun x z j => (Rank.mv_eye x j).symm.trans (z j)
  exact Nat.not_le_of_lt small (cap _ i (fun _ => c _ (k _)))

end

/-! ## Adding invariant subspaces with an upper bound on dimension -/

def Plus (V W : Vec R b → Prop) (z : Vec R b) :=
  ∃ v w, V v ∧ W w ∧ ∀ i, z i = v i + w i

theorem Module.plus (h : Module L A V) (k : Module L A W) : Module L A (Plus V W) := by
  refine ⟨⟨⟨_,_,h.zero,k.zero,fun _ => (add_zero _).symm⟩,?_,?_⟩,?_⟩
  · rintro _ _ eq ⟨v,w,p,q,e⟩
    exact ⟨v,w,p,q,fun i => (eq i).symm.trans (e i)⟩
  · rintro _ _ s ⟨u,v,p,q,a⟩ ⟨x,y,r,t,d⟩
    exact ⟨_,_,h.add s p r,k.add s q t,fun i => by
      rw [combine,a,d,mul_add,add_add_add_comm,combine,combine]⟩
  rintro x hx v ⟨u,w,p,q,e⟩
  refine ⟨_,_,h.stable hx p,k.stable hx q,?_⟩
  intro i
  have a : ∀ j, v j = combine 1 u w j := fun j => by rw [e,combine,one_mul]
  rw [Rank.mv_congr _ a,Rank.mv_linear,one_mul]

theorem in_left (h : V v) (k : Subspace W) : Plus V W v :=
  ⟨_,_,h,k.zero,fun _ => (add_zero _).symm⟩

theorem in_right (h : Subspace V) (k : W w) : Plus V W w :=
  ⟨_,_,h.zero,k,fun _ => (zero_add _).symm⟩

theorem Capacity.complete (h : Capacity V m) : Capacity (fun v => ¬V v → False) m := by
  intro a F ind col
  apply Nat.le_of_not_gt
  intro gt
  apply finite_cases (X:=fun i => Decidable (V (tr F i))) (fun i => split _)
  intro dec
  exact Nat.not_le_of_lt gt (h F ind (fun i => @Decidable.byContradiction _ (dec i) (col i)))

theorem Capacity.plus [DecidableEq R] (h : Capacity V m) (k : Capacity W d)
    (p : Subspace V) (q : Subspace W) : Capacity (Plus V W) (m+d) := by
  intro l T ind col
  apply Nat.le_of_not_gt
  intro gt
  apply basis p h
  intro a M ma bm
  apply basis q k
  intro c N dc bn
  obtain ⟨f,hf⟩ := CosetWords.finite_selection
    (fun i (x : Vec R a × Vec R c) => ∀ j, T j i = mv M x.1 j + mv N x.2 j) (by
      intro i
      obtain ⟨v,w,hv,hw,e⟩ := col i
      obtain ⟨x,hx⟩ := (bm.span _).mp hv
      obtain ⟨y,hy⟩ := (bn.span _).mp hw
      exact ⟨(x,y),fun j => by rw [hx,hy]; exact e j⟩)
  let D := tr (fun i => (f i).1)
  let E := tr (fun i => (f i).2)
  apply Nat.not_le_of_lt gt
  apply Nat.le_trans _ (Nat.add_le_add ma dc)
  apply Rank.combined D E
  intro x dx ex
  apply ind x
  intro i
  have r : ∀ j, T i j = combine 1 (Rank.mm M D i) (Rank.mm N E i) j := by
    intro j
    rw [combine,one_mul]
    exact hf j i
  have z : mv (Rank.mm M D) x i = 0 := by
    rw [Rank.mv_mm,Rank.mv_congr M dx,Rank.mv_zeros]
  have t : mv (Rank.mm N E) x i = 0 := by
    rw [Rank.mv_mm,Rank.mv_congr N ex,Rank.mv_zeros]
  exact (dot_congr r (fun _ => rfl)).trans ((Rank.dot_combine _ _ _ _).trans (by
    change 1 * mv (Rank.mm M D) x i + mv (Rank.mm N E) x i = _
    rw [z,t,mul_zero,add_zero]))

/-! ## Translates of submodules under the ambient linear action -/

structure Normal (G : FinGroup n) (U A : Fin n → Prop) : Prop where
  group : FiniteSubgroup G A
  sub : ∀ {x}, A x → U x
  conj : ∀ {x y}, U x → A y → A (conjugate G x y)

theorem Rep.prod (D : Rep G U L) (hx : U x) (hy : U y) : U (G.mul x y) :=
  D.group.2.1 _ _ hx hy

theorem Rep.inv (D : Rep G U L) (hx : U x) : U (G.inv x) := D.group.2.2 _ hx

theorem Rep.conj (D : Rep G U L) (hx : U x) (hy : U y) : U (conjugate G x y) :=
  D.prod (D.prod hx hy) (D.inv hx)

theorem Rep.cancel (D : Rep G U L) (hx : U x) (v) (i) :
    mv (L (G.inv x)) (mv (L x) v) i = v i := by
  rw [← D.mul (D.inv hx) hx,G.inv_mul,D.one]

theorem Rep.undo (D : Rep G U L) (hx : U x) (v) (i) :
    mv (L x) (mv (L (G.inv x)) v) i = v i := by
  rw [← D.mul hx (D.inv hx),G.mul_inv,D.one]

theorem Rep.nz (D : Rep G U L) (hx : U x) (p : NZ v) : NZ (mv (L x) v) := by
  intro h
  exact p (fun i => (D.cancel hx v i).symm.trans
    ((Rank.mv_congr _ h i).trans (Rank.mv_zeros _ _)))

theorem Rep.swap (D : Rep G U L) (hx : U x) (hy : U y) (v) (i) :
    mv (L (conjugate G x y)) (mv (L x) v) i = mv (L x) (mv (L y) v) i := by
  rw [← D.mul (D.conj hx hy) hx,conjugate,G.mul_assoc _ (G.inv x),G.inv_mul,G.mul_one,D.mul hx hy]

def pre (L : Fin n → Mat R b) (x : Fin n) (V : Vec R b → Prop) (v : Vec R b) :=
  V (mv (L x) v)

theorem Subspace.pre (h : Subspace V) (L : Fin n → Mat R b) (x) :
    Subspace (Restriction.pre L x V) :=
  ⟨h.same (fun i => (Rank.mv_zeros (L x) i).symm) h.zero,
    fun e hv => h.same (Rank.mv_congr _ e) hv,
    fun s hv hw => h.same (fun i => (Rank.mv_linear _ s _ _ i).symm) (h.add s hv hw)⟩

theorem Module.pre (h : Module L A V) (D : Rep G U L) (N : Normal G U A)
    (hx : U x) : Module L A (Restriction.pre L x V) := by
  refine ⟨h.toSubspace.pre _ _,?_⟩
  intro y hy v p
  exact h.same (D.swap hx (N.sub hy) v) (h.stable (N.conj hx hy) p)

theorem Module.pre_live (h : Module L A V) (D : Rep G U L) (hx : U x) (p : Live V) :
    Live (Restriction.pre L x V) := by
  obtain ⟨v,hv,nz⟩ := p
  exact ⟨_,h.same (fun i => (D.undo hx v i).symm) hv,D.nz (D.inv hx) nz⟩

theorem Simple.pre (h : Simple L A V) (D : Rep G U L) (N : Normal G U A)
    (hx : U x) : Simple L A (Restriction.pre L x V) := by
  refine ⟨h.toModule.pre D N hx,h.toModule.pre_live D hx h.live,fun _ => h.closed _,?_⟩
  intro W modW cw live incl v hv
  have j : ∀ w, Restriction.pre L (G.inv x) W w → V w :=
    fun w hw => h.same (D.undo hx w) (incl _ hw)
  have p := h.minimal _ (modW.pre D N (D.inv hx)) (fun _ => cw _)
    (modW.pre_live D (D.inv hx) live) j (mv (L x) v) hv
  exact modW.same (D.cancel hx v) p

abbrev Fib (G : FinGroup n) (L : Fin n → Mat R b) (V : Vec R b → Prop) (x : Fin n) :=
  pre L (G.inv x) V

theorem Rep.shift (D : Rep G U L) (h : Subspace V) (hg : U g) (hx : U x)
    (p : Fib G L V x v) : Fib G L V (G.mul g x) (mv (L g) v) := by
  unfold Fib pre
  rw [inv_mul_rev]
  exact h.same (fun i => ((D.mul (D.inv hx) (D.inv hg) (mv (L g) v) i).trans
    (Rank.mv_congr _ (D.cancel hg v) i)).symm) p

/-! ## Kernels on simple translates form an antichain -/

def TrivialOn (L : Fin n → Mat R b) (A : Fin n → Prop) (V : Vec R b → Prop) (y : Fin n) :=
  A y ∧ ∀ v, V v → Rank.FixedBy (L y) v

abbrev K (G : FinGroup n) (L : Fin n → Mat R b) (A : Fin n → Prop)
    (V : Vec R b → Prop) (x) := TrivialOn L A (Fib G L V x)

def Rel (G : FinGroup n) (L : Fin n → Mat R b) (A : Fin n → Prop)
    (V : Vec R b → Prop) (x y) := ∀ z, K G L A V x z ↔ K G L A V y z

theorem Rep.fix_conj (D : Rep G U L) (hg : U g) (hy : U y)
    (p : Rank.FixedBy (L y) (mv (L (G.inv g)) v)) : Rank.FixedBy (L (conjugate G g y)) v := by
  intro i
  exact (Rank.mv_congr _ (fun j => (D.undo hg v j).symm) i).trans
    ((D.swap hg hy _ i).trans ((Rank.mv_congr _ p i).trans (D.undo hg v i)))

theorem Module.normal (h : Module L A V) (D : Rep G U L) (N : Normal G U A)
    (hg : A g) (hy : TrivialOn L A V y) : TrivialOn L A V (conjugate G g y) :=
  ⟨N.conj (N.sub hg) hy.1,fun _ p => D.fix_conj (N.sub hg) (N.sub hy.1)
    (hy.2 _ (h.stable (N.group.2.2 _ hg) p))⟩

theorem move_back (G : FinGroup n) (g x) : G.mul (G.inv g) (G.mul g x) = x := by
  rw [← G.mul_assoc,G.inv_mul,G.one_mul]

theorem conj_back (G : FinGroup n) (g x) :
    conjugate G g (conjugate G (G.inv g) x) = x := by
  rw [← conjugate_mul,G.mul_inv,conjugate_one]

theorem k_map (D : Rep G U L) (N : Normal G U A) (h : Subspace V)
    (hg : U g) (hx : U x) (hy : K G L A V x y) :
    K G L A V (G.mul g x) (conjugate G g y) := by
  refine ⟨N.conj hg hy.1,?_⟩
  intro v hv
  have q := D.shift h (D.inv hg) (D.prod hg hx) hv
  rw [move_back] at q
  exact D.fix_conj hg (N.sub hy.1) (hy.2 _ q)

theorem k_iff (D : Rep G U L) (N : Normal G U A) (h : Subspace V)
    (hg : U g) (hx : U x) (y) :
    K G L A V (G.mul g x) y ↔ K G L A V x (conjugate G (G.inv g) y) := by
  constructor
  · intro p
    have q := k_map D N h (D.inv hg) (D.prod hg hx) p
    rwa [move_back] at q
  intro p
  have q := k_map D N h hg hx p
  rwa [conj_back] at q

theorem compatible (D : Rep G U L) (N : Normal G U A) (h : Subspace V) :
    Compatible G U (Rel G L A V) := by
  refine ⟨fun _ _ => Iff.rfl,fun a z => (a z).symm,fun a b z => (a z).trans (b z),?_⟩
  intro g x y hg hx hy
  constructor
  · intro eq z
    have u := ((k_iff D N h hg hx _).symm.trans (eq (conjugate G g z))).trans (k_iff D N h hg hy _)
    rwa [← conjugate_mul,G.inv_mul,conjugate_one] at u
  exact fun e z => (k_iff D N h hg hx z).trans ((e _).trans (k_iff D N h hg hy z).symm)

/-- In a finite group a forward invariant subset is also invariant
under the inverse, even if we do not have a membership test. -/
theorem antichain (D : Rep G U L) (N : Normal G U A) (h : Subspace V)
    (hx : U x) (hy : U y) (incl : ∀ z, K G L A V y z → K G L A V x z) :
    Rel G L A V x y := by
  let T := fun u => ∀ z, K G L A V x z → K G L A V x (conjugate G u z)
  have sub : FiniteSubgroup G T := by
    apply monoid
    · intro z p
      rwa [conjugate_one]
    intro u v l r z p
    rw [conjugate_mul]
    exact l _ (r _ p)
  let g := G.mul y (G.inv x)
  have hg := D.prod hy (D.inv hx)
  have eq : G.mul g x = y := by rw [show g = _ from rfl,G.mul_assoc,G.inv_mul,G.mul_one]
  have f : ∀ z, K G L A V x z → K G L A V y (conjugate G g z) := by
    intro z p
    have q := k_map D N h hg hx p
    rwa [eq] at q
  have inv := sub.2.2 g (fun z p => incl _ (f z p))
  intro z
  refine ⟨?_,incl z⟩
  intro p
  have q := f _ (inv z p)
  rwa [conj_back] at q

/-! ## Separating different kernels by a group element -/

def Fixed (L : Fin n → Mat R b) (P : Fin n → Prop) (v : Vec R b) :=
  ∀ g, P g → Rank.FixedBy (L g) v

theorem fixed_space (L : Fin n → Mat R b) (P : Fin n → Prop) : Subspace (Fixed L P) := by
  refine ⟨fun _ _ => Rank.mv_zeros _,?_,?_⟩
  · intro u v e h g hg i
    exact (Rank.mv_congr _ (fun j => (e j).symm) i).trans ((h g hg i).trans (e i))
  intro u v s p q g hg i
  rw [Rank.mv_linear,p g hg,q g hg,combine]

theorem fixed_closed [DecidableEq R] (L : Fin n → Mat R b) (P : Fin n → Prop) :
    Closed (Fixed L P) := by
  intro v h x hx i
  exact Decidable.byContradiction (fun no => h (fun q => no (q x hx i)))

theorem fixed_module (D : Rep G U L) (N : Normal G U A) (sub : ∀ g, P g → A g)
    (norm : ∀ g y, A g → P y → P (conjugate G g y)) : Module L A (Fixed L P) := by
  refine ⟨fixed_space _ _,?_⟩
  intro g hg v hv y hy i
  have p := norm _ y (N.group.2.2 _ hg) hy
  have h := D.swap (N.sub hg) (N.sub (sub _ p)) v i
  rw [conj_back] at h
  exact h.trans (Rank.mv_congr _ (hv _ p) _)

theorem Simple.fib (h : Simple L A V) (D : Rep G U L) (N : Normal G U A)
    (hx : U x) : Simple L A (Fib G L V x) := h.pre D N (D.inv hx)

theorem separate [DecidableEq R] (D : Rep G U L) (N : Normal G U A)
    (h : Simple L A V) (hx : U x) (hy : U y) (p : Fib G L V x v)
    (live : NZ v) (ne : ¬Rel G L A V x y)
    (k : ∀ a, K G L A V y a → NZ (mv (Rank.diff (L a)) v) → False) : False := by
  have sy := h.fib D N hy
  have modF := fixed_module (P:=K G L A V y) D N (fun _ hz => hz.1)
    (fun _ _ hg hz => sy.toModule.normal D N hg hz)
  have fix : Fixed L (K G L A V y) v := by
    intro g hg i
    apply Decidable.byContradiction
    intro no
    apply k g hg
    intro z
    exact no (Rank.sub_zero.mp ((Rank.mv_diff _ _ i).symm.trans (z i)))
  have m := (h.fib D N hx).meet modF (fixed_closed _ _) p fix live
  exact ne (antichain D N h.toSubspace hx hy (fun _ hz => ⟨hz.1,fun _ hu => m _ hu _ hz⟩))

/-! ## Annihilating the other translates in a relation -/

def Keeps (G : FinGroup n) (U : Fin n → Prop) (L : Fin n → Mat R b)
    (V : Vec R b → Prop) (M : Mat R b) :=
  ∀ y, U y → ∀ v, Fib G L V y v → Fib G L V y (mv M v)

def Kills (G : FinGroup n) (L : Fin n → Mat R b) (V : Vec R b → Prop)
    (M : Mat R b) (y) := ∀ v, Fib G L V y v → ∀ i, mv M v i = 0

theorem zero_after {F : Mat R b} (z : ∀ i, mv F v i = 0) (M : Mat R b) (i) :
    mv (Rank.mm M F) v i = 0 :=
  (Rank.mv_mm _ _ _ i).trans ((Rank.mv_congr _ z i).trans (Rank.mv_zeros _ _))

/-- Given a nonzero vector in one translate, compose differences of group
elements. The product does not kill this vector, yet kills every translate
in the list whose kernel differs from the chosen one. -/
theorem isolate [DecidableEq R] (D : Rep G U L) (N : Normal G U A) (h : Simple L A V)
    (hx : U x) (p : Fib G L V x v) (live : NZ v) (f : Fin m → Fin n)
    (mem : ∀ i, U (f i))
    (k : ∀ M, Keeps G U L V M → NZ (mv M v) →
      (∀ j, ¬Rel G L A V x (f j) → Kills G L V M (f j)) → False) : False := by
  induction m with
  | zero =>
    exact k (eye R b)
      (fun y hy w hw => (h.fib D N hy).same (fun i => (Rank.mv_eye w i).symm) hw)
      (fun z => live (fun i => (Rank.mv_eye _ i).symm.trans (z i))) (fun j => j.elim0)
  | succ m ih =>
    apply ih (fun i => f i.succ) (fun i => mem _)
    intro B keep nz kill
    let j := Rank.first m
    apply split (Rel G L A V x (f j))
    intro dec
    by_cases same : Rel G L A V x (f j)
    · exact k B keep nz (Rank.allRows (fun ne => (ne same).elim) kill)
    apply separate D N h hx (mem j) (keep _ hx v p) nz same
    intro g hg new
    let C := Rank.diff (L g)
    apply k (Rank.mm C B)
    · intro y hy w hw
      have sy := h.fib D N hy
      have l := keep y hy w hw
      exact sy.same (fun i => (Rank.mv_mm _ _ _ i).symm) (sy.diff (sy.stable hg.1 l) l)
    · exact fun z => new (fun i => (Rank.mv_mm _ _ _ i).symm.trans (z i))
    refine Rank.allRows ?_ (fun i ne w hw => zero_after (kill i ne _ hw) C)
    intro _ w hw i
    rw [Rank.mv_mm,show C = Rank.diff (L g) from rfl,Rank.mv_diff]
    exact Rank.sub_zero.mpr (hg.2 _ (keep _ (mem j) _ hw) i)

end SWP.Restriction
