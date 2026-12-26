import SWP.S03GroupWords.Classical.Minimal
import SWP.S03GroupWords.Classical.Nonabelian

/-! # Small rank change on a normal factor -/

namespace SWP.Projective
open SWP.PositiveWalk SWP.Pairing
open SWP.Restriction SWP.Nonabelian
open SWP.Rank (Rows mv Independent tr)
open SWP.CosetWords (Whole)
variable {R : Type} [Field R] {a n b d e k m : Nat} {G : FinGroup n} {T : FinGroup m}
  {U A J : Fin n → Prop} {M B : Fin m → Prop} {π : Fin n → Fin m} {x y z t : Fin n}
  {L : Fin n → Mat R b} {V W : Vec R b → Prop} {u v w : Vec R b}

section

/-- The rank inequality is propagated from a submodule to its translates. -/
theorem capacity_pre [DecidableEq R] (D : Rep G U L) (hx : U x)
    (cap : Capacity V d) : Capacity (pre L x V) d := by
  intro k F ind col
  apply cap (Rank.mm (L x) F) _ col
  intro z h
  apply ind z
  have p : ∀ i, mv (L x) (mv F z) i = 0 :=
    fun i => (Rank.mv_mm _ _ _ i).symm.trans (h i)
  exact fun i => (D.cancel hx _ i).symm.trans
    ((Rank.mv_congr _ p i).trans (Rank.mv_zeros _ _))

theorem restrict_rep (D : Rep G U L) (N : Normal G U A) : Rep G A L :=
  ⟨N.group,D.one,fun {_ _} hx hy => D.mul (N.sub hx) (N.sub hy)⟩

/-- No nonzero invariant subspace is fixed pointwise by this element. -/
def Moves (L : Fin n → Mat R b) (J : Fin n → Prop) (z) :=
  ∀ W, Module L J W → Live W → (∀ v, W v → Rank.FixedBy (L z) v) → False

variable [DecidableEq R]

theorem more (D : Rep G A L) (N : Normal G A J) (irr : Irreducible L A)
    (h : Simple L J V) (hz : J z) (move : Moves L J z)
    (k : Module L J W) (c : Closed W) (cap : Capacity W d) (small : d < b)
    (run : ∀ x, A x → ∀ v, Fib G L V x v → Rank.Range (Rank.diff (L z)) v → ¬W v → False) :
    False := by
  apply outside_translate D irr h k.toSubspace c cap small
  intro x hx w hw no
  have s := h.fib D N hx
  apply move _ s.toModule s.live
  intro y hy i
  apply Decidable.byContradiction
  intro q
  have live : NZ (mv (Rank.diff (L z)) y) :=
    fun r => q (((Rank.fixed_kernel _ _).mpr r) i)
  have p := s.diff (s.stable hz hy) hy
  exact run _ hx _ p ⟨y,fun _ => rfl⟩ (fun a => no (s.meet k c p a live w hw))

/-- If every simple translate contributes, the change has rank at
least the number of independent translates one can fit. -/
theorem lower (D : Rep G A L) (N : Normal G A J) (irr : Irreducible L A)
    (h : Simple L J V) (bound : Capacity V k) (hz : J z) (move : Moves L J z)
    (size : k*a ≤ b)
    (run : ∀ W, Module L J W → Closed W → Capacity W (k*a) →
      ∀ F : Rows R b a, Independent F → (∀ i, W (tr F i) ∧
        Rank.Range (Rank.diff (L z)) (tr F i)) → False) : False := by
  induction a with
  | zero =>
    obtain ⟨W,p,c,cap,F,ind,col⟩ := copies_zero L J z
    exact run W p c cap F ind col
  | succ a ih =>
    have kp : 0 < k := Nat.pos_of_ne_zero (fun e => by
      subst k
      exact bound.not_live h.live)
    have lt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self a) kp) size
    apply ih (Nat.le_of_lt lt)
    intro W p c cap F ind col
    apply more D N irr h hz move p c cap lt
    intro x hx y hy r q
    have m := (h.fib D N hx).toModule
    have t := p.plus m
    have cp : Capacity (Plus W (Fib G L V x)) (k*a+k) :=
      cap.plus (capacity_pre D (D.inv hx) bound) p.toSubspace m.toSubspace
    have neq : ¬Rank.Range F y := fun d => q (p.in_range (fun i => (col i).1) d)
    apply run _ t.complete (complete_closed _) cp.complete (extend y F) (extend_indep ind neq)
    exact Rank.allRows ⟨fun no => no (in_right p.toSubspace hy),r⟩
      (fun i => ⟨fun no => no (in_left (col i).1 m.toSubspace),(col i).2⟩)

end

section
variable [DecidablePred M] [DecidablePred B]

/-! ## Pointwise fixed submodules and inner conjugation -/

omit [DecidablePred B] in
theorem central_part (r : FiniteSubgroup T B) {u v : Fin m} (hv : B v)
    (e : Minimal.Agrees T B u v) (w) (hw : B w) :
    T.mul (T.mul u (T.inv v)) w = T.mul w (T.mul u (T.inv v)) := by
  apply (Counting.commuting _ _ _).mp
  rw [conjugate_mul,e _ ((Section.normal_self r).stable _ (r.2.2 _ hv) _ hw),conj_back]

theorem action_inner (H : Nonabelian.Projective G U L T π) (D : Rep G U L)
    (a : Minimal.Atom T Whole M) (b : Minimal.Atom T M B)
    (hx : Pull U π M x) : ∃ j y, U j ∧ Pull U π B y ∧ G.mul j y = x ∧
      ∀ w, B w → T.mul (π j) w = T.mul w (π j) := by
  obtain ⟨v,hv,p⟩ := Minimal.all_inner a b _ hx.2
  obtain ⟨y,hy,rfl⟩ := H.onto.surj v
  refine ⟨_,y,D.prod hx.1 (D.inv hy),⟨hy,hv⟩,?_,?_⟩
  · rw [G.mul_assoc,G.inv_mul,G.mul_one]
  rw [H.onto.mul _ _ hx.1 (D.inv hy),H.hom.inv D.group hy]
  exact central_part b.normal.group hv p

omit [DecidablePred M] [DecidablePred B] in
theorem fixed_transfer (C : Restriction.Commute (L y) (L z)) (p : Rank.FixedBy (L z) v) :
    Rank.FixedBy (L z) (mv (L y) v) :=
  fun i => (C v i).symm.trans (Rank.mv_congr _ p i)

theorem moves [DecidableEq R] (H : Nonabelian.Projective G U L T π)
    (S : Source G U L) (a : Minimal.Atom T Whole M) (b' : Minimal.Atom T M B)
    (irr : Irreducible L (Pull U π M)) (hz : Pull U π B z)
    (p : π z ≠ T.one) (small : Bound (L z) 8) : Moves L (Pull U π B) z := by
  intro W modW live fix
  let F := fun g => g = z
  have N := H.normal S.toRep a.full_normal
  have D := restrict_rep S.toRep N
  apply p
  apply (H.kernel _ hz.1).mpr
  refine ⟨1,?_⟩
  have h : ∀ x, Pull U π M x → ∀ v, Fib G L W x v → Fixed L F v := by
    intro x hx v hv g hg
    change g = z at hg
    subst g
    obtain ⟨j,y,hj,hy,rfl,com⟩ := action_inner H S.toRep a b' hx
    have c := unscale H S.toRep hj hz.1 small (Nat.lt_of_lt_of_le (by decide) S.size) (com _ hz.2)
    have q := fixed_transfer c (fix _ (modW.stable hy hv))
    have e (i) := ((S.mul hj hy.1 (mv (L (G.inv (G.mul j y))) v) i).symm.trans
      (S.toRep.undo hx.1 v i))
    exact fun i => (Rank.mv_congr _ (fun l => (e l).symm) i).trans ((q i).trans (e i))
  have all := translate_span D irr modW.toSubspace live (fixed_space L F) (fixed_closed _ _) h
  exact fun v i => (all v z rfl i).trans (one_mul _).symm

end

/-! ## Separated conjugates commute and give a low-rank double commutator -/

def Separated (T : FinGroup m) (B : Fin m → Prop) (g) :=
  ∀ x y, B x → B y → T.mul x (conjugate T g y) = T.mul (conjugate T g y) x

theorem separate [DecidablePred B] (a : Minimal.Atom T Whole M) (b : Minimal.Atom T M B)
    {g u} (hu : B u) (out : ¬B (conjugate T g u)) : Separated T B g := by
  let C := Outer.Transport T (T.inv g) B
  have c := Outer.transport_normal a.full_normal b.normal (T.inv g)
  have atC (v) (hv : B v) : C (conjugate T g v) := by
    unfold C Outer.Transport
    rwa [← conjugate_mul,T.inv_mul,conjugate_one]
  intro x y hx hy
  apply (SimpleQuotients.comm_one _ _ _).mp
  apply Decidable.byContradiction
  intro ne
  have both := Minimal.common_comm b.normal c hx (atC _ hy)
  have incl : ∀ t, B t → C t := by
    have p := b.minimal (fun t => B t ∧ C t) (b.normal.meet c)
      (fun _ e => e.1) ⟨_,both,ne⟩
    exact fun t ht => (p t ht).2
  exact out (Counting.card_of_equal incl (Outer.transport_size T B (T.inv g)).symm _ (atC _ hu))

theorem Separated.inv {g} (h : Separated T B g) : Separated T B (T.inv g) := by
  intro x y hx hy
  have e := congrArg (conjugate T (T.inv g)) (h y x hy hx)
  rw [conjugate_product,conjugate_product,← conjugate_mul,T.inv_mul,conjugate_one] at e
  exact e.symm

theorem comm_double (T : FinGroup m) (x y g)
    (eq : T.mul x (conjugate T g (T.inv y)) = T.mul (conjugate T g (T.inv y)) x) :
    SimpleQuotients.comm T x (SimpleQuotients.comm T y g) = SimpleQuotients.comm T x y := by
  rw [SimpleQuotients.comm_alt T y g,SimpleQuotients.comm,conjugate_product,(Counting.commuting _ _ _).mpr eq,
    inv_mul_rev,T.mul_assoc,← T.mul_assoc (conjugate T g (T.inv y)),T.mul_inv,T.one_mul]
  rfl

theorem noncommuting [DecidablePred M] [DecidablePred B]
    (a : Minimal.Atom T Whole M) (b : Minimal.Atom T M B) (ab : ¬Counting.Abelian T M) :
    ∃ x y, B x ∧ B y ∧ T.mul x y ≠ T.mul y x := by
  apply witnesses
  intro p
  obtain ⟨x,hx,ne⟩ := b.live
  exact ne (Minimal.factor_centerless a b ab hx
    (fun y hy => (Counting.commuting _ _ _).mpr (p _ _ hx hy)))

theorem small_element [DecidableEq R] [DecidablePred M] [DecidablePred B]
    (H : Nonabelian.Projective G U L T π) (D : Rep G U L)
    (a : Minimal.Atom T Whole M) (b : Minimal.Atom T M B) (ab : ¬Counting.Abelian T M)
    (ht : U t) (r : Bound (L t) 2) (sep : Separated T B (π t)) :
    ∃ z, Pull U π B z ∧ π z ≠ T.one ∧ Bound (L z) 8 := by
  obtain ⟨u,v,p,q,ne⟩ := noncommuting a b ab
  obtain ⟨x,hx,rfl⟩ := H.onto.surj u
  obtain ⟨y,hy,rfl⟩ := H.onto.surj v
  have hz : U (SimpleQuotients.comm G y t) := D.prod (D.conj hy ht) (D.inv ht)
  have eq : π (SimpleQuotients.comm G x (SimpleQuotients.comm G y t)) = SimpleQuotients.comm T (π x) (π y) := by
    rw [H.comm D hx hz,H.comm D hy ht,comm_double _ _ _ _ (sep _ _ p (b.normal.group.2.2 _ q))]
  refine ⟨SimpleQuotients.comm G x (SimpleQuotients.comm G y t),⟨D.prod (D.conj hx hz) (D.inv hz),?_⟩,?_,comm_bound D hx hz (comm_bound D hy ht r)⟩
  · rw [eq]
    exact (Minimal.common_comm b.normal b.normal p q).1
  intro e
  exact ne ((SimpleQuotients.comm_one _ _ _).mp (eq.symm.trans e))

/-! ## A large simple submodule is invariant under a conjugate factor -/

theorem fixed_in [DecidableEq R] {F : Rows R b a} {Y : Mat R b}
    (s : Subspace V) (ind : Independent F) (col : ∀ j, V (tr F j))
    (low : Bound Y k) (lt : k < a) : ∃ v, V v ∧ NZ v ∧ Rank.FixedBy Y v := by
  obtain ⟨l,le,⟨C⟩⟩ := low
  obtain ⟨w,p,i,ne⟩ := Rank.null_vector (Rank.mm C.coord F) (Nat.lt_of_le_of_lt le lt)
  exact ⟨_,s.weighted col w,fun h => ne (ind _ h i),
    (C.kernel _).mpr (fun j => (Rank.mv_mm _ _ _ j).symm.trans (p j))⟩

theorem fixed_exists [DecidableEq R] {Y : Mat R b} (low : Bound Y k) (lt : k < b) :
    ∃ v, NZ v ∧ Rank.FixedBy Y v := by
  obtain ⟨l,le,⟨C⟩⟩ := low
  obtain ⟨w,h,i,ne⟩ := Rank.null_vector C.coord (Nat.lt_of_le_of_lt le lt)
  exact ⟨w,fun p => ne (p i),(C.kernel _).mpr h⟩

theorem intersection (D : Rep G U L) (N : Normal G U A) (K : Normal G A J)
    (s : Simple L J V) (ht : U t) (hx : J x) (p : V v) (nz : NZ v)
    (fix : Rank.FixedBy (L (SimpleQuotients.comm G x t)) v) :
    ∀ w, V w → V (mv (L (conjugate G t x)) w) := by
  let c := conjugate G t x
  have hc : A c := N.conj ht (K.sub hx)
  have h := s.pre (restrict_rep D N) K hc
  let u := mv (L (G.inv c)) v
  have he : ∀ i, mv (L x) u i = v i := by
    intro i
    have e := fix i
    rw [SimpleQuotients.comm_alt,conjugate_inverse] at e
    exact (D.mul (N.sub (K.sub hx)) (D.inv (N.sub hc)) v i).symm.trans e
  have hu : V u := by
    apply s.same _ (s.stable (K.group.2.2 _ hx) p)
    intro i
    exact (Rank.mv_congr _ (fun j => (he j).symm) i).trans (D.cancel (N.sub (K.sub hx)) u i)
  have u' : pre L c V u := s.same (fun i => (D.undo (N.sub hc) v i).symm) p
  exact s.meet h.toModule h.closed hu u' (D.nz (D.inv (N.sub hc)) nz)

theorem small_submodule [DecidableEq R] (D : Rep G U L) (N : Normal G U A)
    (K : Normal G A J) (s : Simple L J V) (ht : U t) (r : Bound (L t) 2)
    (move : Moves L J z) (inc : ∀ v, V v → Rank.FixedBy (L z) (mv (L (G.inv t)) v)) :
    Capacity V 4 := by
  intro a F ind col
  apply Nat.le_of_not_gt
  intro lt
  have m : Module L J (pre L t V) := by
    refine ⟨s.toSubspace.pre _ _,?_⟩
    intro x hx w hw
    obtain ⟨v,p,nz,fix⟩ := fixed_in s.toSubspace ind col
      (comm_bound D (N.sub (K.sub hx)) ht r) lt
    exact s.same (D.swap ht (N.sub (K.sub hx)) w) (intersection D N K s ht hx p nz fix _ hw)
  apply move _ m (s.toModule.pre_live D ht s.live)
  intro w hw i
  have e := inc _ hw
  exact (Rank.mv_congr _ (fun j => (D.cancel ht w j).symm) i).trans
    ((e i).trans (D.cancel ht w i))

section
variable [DecidableEq R]

/-! ## Every elementary generator normalizes the factor -/

theorem fixed_pre (H : Nonabelian.Projective G U L T π) (S : Source G U L)
    (ht : U t) (sep : Separated T B (π t)) (hz : Pull U π B z) (r : Bound (L z) 8) :
    Module L (Pull U π B) (pre L (G.inv t) (Fixed L (fun y => y = z))) := by
  have D := S.toRep
  refine ⟨(fixed_space _ _).pre _ _,?_⟩
  intro x hx w p y e
  change y = z at e
  subst y
  have c : T.mul (π (conjugate G (G.inv t) x)) (π z) =
      T.mul (π z) (π (conjugate G (G.inv t) x)) := by
    rw [H.hom.conj D.group (D.inv ht) hx.1,H.hom.inv D.group ht]
    exact (sep.inv _ _ hz.2 hx.2).symm
  have com := unscale H D (D.conj (D.inv ht) hx.1) hz.1 r
    (Nat.lt_of_lt_of_le (by decide) S.size) c
  have q := fixed_transfer com (p _ rfl)
  have eq := D.swap (D.inv ht) hx.1 w
  exact fun i => (Rank.mv_congr _ (fun j => (eq j).symm) i).trans ((q i).trans (eq i))

theorem no_separation [DecidablePred M] [DecidablePred B]
    (H : Nonabelian.Projective G U L T π) (S : Source G U L) (a : Minimal.Atom T Whole M)
    (b' : Minimal.Atom T M B) (irr : Irreducible L (Pull U π M))
    (ab : ¬Counting.Abelian T M) (ht : U t) (r : Bound (L t) 2)
    (sep : Separated T B (π t)) : False := by
  have D := S.toRep
  have N := H.normal D a.full_normal
  have K := H.normal_in D b'.normal
  obtain ⟨z,hz,ne,small⟩ := small_element H D a b' ab ht r sep
  have move := moves H S a b' irr hz ne small
  have f := fixed_pre H S ht sep hz small
  obtain ⟨v,nz,fv⟩ := fixed_exists small (Nat.lt_of_lt_of_le (by decide) S.size)
  have live : Live (pre L (G.inv t) (Fixed L (fun y => y = z))) := by
    refine ⟨_,?_,D.nz ht nz⟩
    exact (fixed_space L (fun y => y = z)).same (fun i => (D.cancel ht v i).symm)
      (fun y h => by change y = z at h; subst y; exact fv)
  apply minimal (m:=b) f (fun _ => fixed_closed _ _ _) live (capacity _)
  intro V s incl
  have cap : Capacity V 4 := small_submodule D N K s ht r move (fun _ hv => incl _ hv _ rfl)
  apply lower (a:=9) (restrict_rep D N) K irr s cap hz move (Nat.le_trans (by decide) S.size)
  intro W _ _ _ F ind col
  exact Nat.not_succ_le_self 8 (small.limit F ind (fun i => (col i).2))

theorem invariant [DecidablePred M] [DecidablePred B]
    (H : Nonabelian.Projective G U L T π) (S : Source G U L) (a : Minimal.Atom T Whole M)
    (b' : Minimal.Atom T M B) (irr : Irreducible L (Pull U π M))
    (ab : ¬Counting.Abelian T M) : SimpleQuotients.Normal T B := by
  apply SimpleQuotients.normal_of_closed _ _ b'.normal.group
  intro g
  obtain ⟨x,hx,rfl⟩ := H.onto.surj g
  apply S.induct (fun y => ∀ u, B u → B (conjugate T (π y) u)) _ _ _ hx
  · intro u hu
    rwa [H.hom.one S.group,conjugate_one]
  · intro y z hy hz p q u hu
    rw [H.onto.mul _ _ hy hz,conjugate_mul]
    exact p _ (q _ hu)
  intro t ht _ r u hu
  exact Decidable.byContradiction (fun no =>
    no_separation H S a b' irr ab ht r (separate a b' hu no))

/-! ## The projective centralizer of a nontrivial normal subgroup -/

theorem restriction (H : Nonabelian.Projective G U L T π) (S : Source G U L)
    (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (h : SimpleQuotients.Normal T M) (act : Active T M) : Irreducible L (Pull U π M) := by
  obtain ⟨x,hx,ne⟩ := H.nonscalar act
  exact irreducible S (H.normal S.toRep h) irr hx ne (eigen x hx.1)

theorem centralizer (H : Nonabelian.Projective G U L T π) (S : Source G U L)
    (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (h : SimpleQuotients.Normal T M) (act : Active T M) (g) (c : Minimal.Commutes T M g) :
    g = T.one := by
  apply Decidable.byContradiction
  intro ne
  have norm := SimpleQuotients.normal_of_closed T _ (Minimal.comm_group T M)
    (fun u _ p => Minimal.commutes_conj h p u)
  have ic := restriction H S eigen irr norm ⟨g,c,ne⟩
  obtain ⟨x,hx,non⟩ := H.nonscalar act
  apply non
  apply central_scalar S irr hx.1 (eigen x hx.1)
  intro t ht _ r
  have hz := (H.normal S.toRep h).comm hx ht
  exact small_central H S ic hz.1 (eigen _ hz.1)
    (fun y hy => (Counting.commuting _ _ _).mp (hy _ hz.2)) (comm_bound S.toRep hx.1 ht r)

theorem inner_only (H : Nonabelian.Projective G U L T π) (S : Source G U L)
    (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (h : SimpleQuotients.Normal T M) (act : Active T M) (g) (p : Minimal.Inner T M g) : M g := by
  obtain ⟨x,hx,e⟩ := p
  have eq := centralizer H S eigen irr h act (T.mul g (T.inv x))
    (fun y hy => (Counting.commuting _ _ _).mpr (central_part h.1 hx e y hy))
  rwa [(SimpleQuotients.ratio_one _ _ _).mp eq]

end

section

/-! ## The Schreier input as a derived-series condition on automorphisms -/

def Inverses (f g : Fin d → Fin d) := (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i)

def Auto (K : FinGroup d) (f : Fin d → Fin d) :=
  (∃ g, Inverses f g) ∧ ∀ x y, f (K.mul x y) = K.mul (f x) (f y)

/-- Elements of the derived series of the automorphism group. Each
step is generated by commutators of elements at the previous level.
Swapping the inputs inverts a commutator. Products and inverses are
expressed pointwise, so the definition needs no function extensionality. -/
inductive Derived (K : FinGroup d) : Nat → (Fin d → Fin d) → Prop where
  | start {f} (a : Auto K f) : Derived K 0 f
  | one {k f} (e : ∀ x, f x = x) : Derived K k f
  | mul {k f g h} (p : Derived K k f) (q : Derived K k g)
      (e : ∀ x, h x = f (g x)) : Derived K k h
  | comm {k f g f' g' h} (p : Derived K k f) (q : Derived K k g)
      (a : Inverses f f') (b : Inverses g g')
      (e : ∀ x, h x = f (g (f' (g' x)))) : Derived K (k+1) h

/-- External A.4. A term of the derived series of Aut(K) is
contained in Inn(K), i.e. the outer automorphism group is soluble. -/
def Schreier :=
  ∀ {d} (K : FinGroup d), SimpleQuotients.NonabelianSimple K →
    ∃ r, ∀ f, Derived K r f → ∃ y, ∀ i, f i = conjugate K y i

structure Action (T : FinGroup m) (K : FinGroup d) (f : Fin m → Fin d → Fin d) : Prop where
  one : ∀ i, f T.one i = i
  mul : ∀ x y i, f (T.mul x y) i = f x (f y i)
  hom : ∀ x i j, f x (K.mul i j) = K.mul (f x i) (f x j)

variable {K : FinGroup d} {f : Fin m → Fin d → Fin d}

theorem Action.inv (a : Action T K f) (x) : Inverses (f x) (f (T.inv x)) :=
  ⟨fun i => by rw [← a.mul,T.mul_inv,a.one],fun i => by rw [← a.mul,T.inv_mul,a.one]⟩

theorem Action.derived (a : Action T K f) (p : Perfect T Whole) (k) :
    ∀ x, Derived K k (f x) := by
  induction k with
  | zero => exact fun x => .start ⟨⟨_,a.inv x⟩,a.hom x⟩
  | succ k ih =>
    have sub : FiniteSubgroup T (fun x => Derived K (k+1) (f x)) :=
      monoid (.one a.one) (fun x y h j => .mul h j (a.mul x y))
    intro x
    apply p.generated _ sub _ x trivial
    intro u v _ _
    exact .comm (ih u) (ih v) (a.inv u) (a.inv v)
      (fun i => by rw [SimpleQuotients.comm,conjugate,a.mul,a.mul,a.mul])

theorem Action.inner (a : Action T K f) (sch : Schreier)
    (s : SimpleQuotients.NonabelianSimple K) (p : Perfect T Whole) (x) :
    ∃ y, ∀ i, f x i = conjugate K y i := by
  obtain ⟨r,h⟩ := sch K s
  exact h _ (a.derived p r x)

theorem perfect (H : Nonabelian.Projective G U L T π) (S : Source G U L) :
    Perfect T Whole := by
  refine ⟨CosetWords.whole_subgroup T,?_⟩
  intro V sub gen y _
  obtain ⟨x,hx,rfl⟩ := H.onto.surj y
  apply S.induct (fun x => V (π x)) _ _ _ hx
  · rw [H.hom.one S.group]
    exact sub.1
  · intro a b ha hb p q
    rw [H.onto.mul _ _ ha hb]
    exact sub.2.1 _ _ p q
  intro t _ B _
  let i : Slot := (⟨0,by decide⟩,⟨0,by decide⟩)
  have eq : SimpleQuotients.comm G (B.l i) (B.r i) = t := by
    rw [SimpleQuotients.comm,conjugate,B.diag,G.mul_assoc t,G.mul_assoc (B.r i),G.mul_inv,
      G.mul_one,G.mul_assoc,G.mul_inv,G.mul_one]
  rw [← eq,H.comm S.toRep (B.left _) (B.right _)]
  exact gen _ _ trivial trivial

end

section
variable {K : FinGroup d} {f : Fin d → Fin m} {p : Fin m → Fin d}

/-! ## Conjugation on the numbered minimal normal subgroup -/

def action (T : FinGroup m) (f : Fin d → Fin m) (p : Fin m → Fin d) (g i) :=
  p (conjugate T g (f i))

theorem encoded (h : SimpleQuotients.Normal T M) (u : Section.Numbering M f p) (g i) :
    f (action T f p g i) = conjugate T g (f i) := u.decode _ ((h.2 _ _).mpr (u.valid i))

theorem conjugation (h : SimpleQuotients.Normal T M) (u : Section.Numbering M f p)
    (hom : KernelTests.Hom K T f) : Action T K (action T f p) := by
  constructor
  · intro i
    apply u.inj
    rw [encoded h u,conjugate_one]
  · intro x y i
    apply u.inj
    rw [encoded h u,conjugate_mul,encoded h u,encoded h u]
  intro x i j
  apply u.inj
  rw [encoded h u,hom,hom,encoded h u,encoded h u,conjugate_product]

theorem by_inner (h : SimpleQuotients.Normal T M) (u : Section.Numbering M f p)
    (hom : KernelTests.Hom K T f) (sch : Schreier) (simple : SimpleQuotients.NonabelianSimple K)
    (perf : Perfect T Whole) (x) : Minimal.Inner T M x := by
  obtain ⟨y,e⟩ := (conjugation h u hom).inner sch simple perf x
  refine ⟨_,u.valid y,?_⟩
  intro z hz
  have q := congrArg f (e (p z))
  rwa [encoded h u,hom.conj,u.decode _ hz] at q

theorem whole_normal (h : SimpleQuotients.Normal T M) : Section.NormalIn T Whole M :=
  ⟨h.1,fun _ _ => trivial,fun x _ y hy => (h.2 x y).mpr hy⟩

theorem image_simple [DecidableEq R] [DecidablePred M]
    (H : Nonabelian.Projective G U L T π) (S : Source G U L)
    (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (a : Minimal.Atom T Whole M) (u : Section.Numbering M f p)
    (hom : KernelTests.Hom K T f) : SimpleQuotients.NonabelianSimple K := by
  obtain ⟨r,b',_⟩ := Minimal.select (Section.normal_self a.normal.group) a.live
  have ab := nonabelian H S eigen irr a.full_normal a.live
  have i := restriction H S eigen irr a.full_normal a.live
  have h := invariant H S a b' i ab
  have sub := a.minimal _ (whole_normal h) b'.normal.sub b'.live
  have atom : Minimal.Atom T M M := by
    refine ⟨Section.normal_self a.normal.group,a.live,?_⟩
    intro N dec n incl act x hx
    exact b'.minimal N n (fun y hy => sub y (incl y hy)) act _ (sub x hx)
  exact Minimal.factor_simple a atom ab u hom

theorem no_others [DecidablePred M] (a : Minimal.Atom T Whole M)
    (all : ∀ g, M g) (ab : ¬Counting.Abelian T M) : SimpleQuotients.NonabelianSimple T := by
  obtain ⟨x,y,_,_,ne⟩ := witnesses ab
  refine ⟨⟨x,y,ne⟩,?_⟩
  rintro N norm ⟨g,hg,ng⟩ z
  have c := a.minimal _ (whole_normal (Minimal.closure_normal T g))
    (fun _ _ => all _) ⟨_,Minimal.closure_self T g,ng⟩
  exact Minimal.closure_sub norm hg z (c _ (all z))

end

end SWP.Projective
