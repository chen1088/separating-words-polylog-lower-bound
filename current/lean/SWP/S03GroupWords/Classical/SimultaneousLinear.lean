import SWP.S03GroupWords.Classical.RootLinearKernels

/-! # A small generator surviving in each nontrivial constituent -/

namespace SWP.SimultaneousLinear
variable {a b c d e h i j k l m n p q r s u v w : Nat}

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Reps)
open SWP.Affine (gp)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A H : Fin n → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (mv sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}

set_option genInjectivity false in
/-- A nontrivial irreducible subquotient, with its dimension, a volume
form, and the finite group table of its projective image. -/
structure Factor (G : FinGroup n) (S : Fin a → Fin n)
    (Y : Fin s → Fin n → Mat R r) (ι : R → E) where
  C : Coordinate G S Y ι
  dim : Nat
  W : Constituent.Quot C.H dim
  L : Fin C.order → Mat E dim
  act : ∀ g, C.group g → Constituent.Acts W g (L g)
  live : ∃ g, C.group g ∧ ∃ w, ¬Rank.FixedBy (L g) w
  irr : Restriction.Irreducible L C.group
  eigen : ∀ g, C.group g → Restriction.HasEigen (L g)
  Δ : Mat E dim → E
  det : Volume Δ
  size : Nat
  T : FinGroup size
  π : Fin C.order → Fin size
  proj : Nonabelian.Projective C.Z C.group L T π

variable (B : Factor G S Y ι)

def Factor.reading (x) := B.π (B.C.ρ x)

def Factor.linear (x) := B.L (B.C.ρ x)

omit [Field R] in
theorem Factor.epi (gen : CosetWords.SignedGenerates G S) : SimpleQuotients.Epi G B.T B.reading := by
  constructor
  · intro x y
    unfold Factor.reading
    rw [B.C.hom _ _ trivial trivial]
    exact B.proj.onto.mul _ _ (B.C.mem gen x) (B.C.mem gen y)
  intro z
  obtain ⟨g,hg,e⟩ := B.proj.onto.surj z
  obtain ⟨x,rfl⟩ := B.C.surj _ hg
  exact ⟨x,e⟩

variable [DecidableEq E]

omit [Field R] in
theorem Factor.source : Restriction.Source B.C.Z B.C.group B.L :=
  Restriction.sourceOfAvailable B.W B.C.available B.C.det B.C.lin B.act B.live

omit [Field R] in
theorem Factor.simple (sch : Projective.Schreier) : SimpleQuotients.NonabelianSimple B.T :=
  Projective.simple B.proj B.source B.eigen B.irr sch

theorem Factor.generator [DecidableEq R] (f : Embedding ι) (gen : CosetWords.SignedGenerates G S) :
    ∃ i, Bound (Y B.C.slot (S i)) 2 ∧ B.reading (S i) ≠ B.T.one := by
  have split : ∀ i, (Bound (Y B.C.slot (S i)) 2 ∧ B.reading (S i) ≠ B.T.one) ∨
      ¬(Bound (Y B.C.slot (S i)) 2 ∧ B.reading (S i) ≠ B.T.one) := by
    intro i
    obtain ⟨k,_,⟨D⟩⟩ := Rank.rank_exists (Y B.C.slot (S i))
    by_cases le : k ≤ 2
    · by_cases e : B.reading (S i) = B.T.one
      · exact .inr (fun h => h.2 e)
      exact .inl ⟨⟨k,le,⟨D⟩⟩,e⟩
    refine .inr ?_
    rintro ⟨⟨l,hl,⟨A⟩⟩,_⟩
    exact le (Nat.le_trans (D.compare A) hl)
  rcases Rank.finite split with h|no
  · exact h
  obtain ⟨z,_,ne⟩ := Projective.nontrivial B.proj B.source B.irr
  obtain ⟨g,hg,rfl⟩ := B.proj.onto.surj z
  have sub := B.proj.hom.kernel B.C.sub
  have all := B.C.generators f sub (fun i h =>
    ⟨B.C.mem gen _,Decidable.byContradiction (fun q => no i ⟨h,q⟩)⟩)
  exact (ne (all g hg).2).elim

theorem Factor.diameter [DecidableEq R] (width : ClassWidth u) (sch : Projective.Schreier)
    (gen : CosetWords.SignedGenerates G S) (f : Embedding ι)
    (U : Tables G Y) (alpha : Alphabet R q label) (hq : 0 < q) :
    Reads G S B.reading (single u (bits q r s) q r) := by
  obtain ⟨i,little,ne⟩ := B.generator f gen
  exact one_image width gen (B.epi gen) (B.simple sch) (log_order alpha U) (U.rep B.C.slot)
    alpha hq (fun x y e => congrArg B.π (B.C.coord _ _ e)) little (letter _ _ i) ne

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Reps)
open SWP.Affine (gp)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A H : Fin n → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (mv sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}
variable {B : Fin b → Factor G S Y ι} {Z : Fin s → Fin n → Mat E r}

/-! ## Simultaneous scalar and linear kernels -/

theorem identity_iff {M : Mat E r} : Identity M ↔ ∀ i j, M i j = unit i j := by
  constructor
  · intro h i j
    exact (Rank.mv_unit M j i).symm.trans ((h _ i).trans (eye_at i j).symm)
  intro h v i
  exact (dot_congr (h i) (fun _ => rfl)).trans (Rank.mv_eye _ _)

instance identityDec [DecidableEq E] (M : Mat E r) : Decidable (Identity M) :=
  decidable_of_iff _ identity_iff.symm

theorem comm_identity {M : Fin n → Mat E r} (D : Rep G Whole M)
    (a : Restriction.IsScalar (M x)) (b : Restriction.IsScalar (M y)) :
    Identity (M (comm G x y)) := by
  obtain ⟨s,p⟩ := a
  obtain ⟨t,q⟩ := b
  have hx : Whole x := trivial
  have hy : Whole y := trivial
  have e (u : Vec E r) (i) : mv (M x) (mv (M y) u) i = mv (M y) (mv (M x) u) i := by
    rw [p _ i,q _ i,q _ i,p _ i,← mul_assoc,← mul_assoc,mul_comm s]
  intro u i
  rw [SimpleQuotients.comm,D.mul (D.conj hx hy) (D.inv hy),conjugate,D.mul (D.prod hx hy) (D.inv hx),
    D.mul hx hy,e,Rank.mv_congr _ (D.undo hx _),D.undo hy]

variable (B)

def scalarKernel := SimpleQuotients.jointKernel (fun i => (B i).T) (fun i => (B i).reading)

def linearKernel (x) := ∀ i, Identity ((B i).linear x)

instance scalarDec : DecidablePred (scalarKernel B) := fun _ => by
  unfold scalarKernel SimpleQuotients.jointKernel SimpleQuotients.Meet SimpleQuotients.Kernel
  infer_instance

instance linearDec [DecidableEq E] : DecidablePred (linearKernel B) := fun _ => by
  unfold linearKernel
  infer_instance

theorem scalar_iff (gen : CosetWords.SignedGenerates G S) : scalarKernel B x ↔
    ∀ i, Restriction.IsScalar ((B i).linear x) :=
  ⟨fun h i => ((B i).proj.kernel _ ((B i).C.mem gen x)).mp (h i),
    fun h i => ((B i).proj.kernel _ ((B i).C.mem gen x)).mpr (h i)⟩

variable [DecidableEq E]

theorem Factor.rep (D : Factor G S Y ι) (gen : CosetWords.SignedGenerates G S) :
    Rep G Whole D.linear := by
  refine ⟨CosetWords.whole_subgroup _,?_,?_⟩
  · unfold Factor.linear
    rw [D.C.hom.one (CosetWords.whole_subgroup _)]
    exact D.source.one
  intro x y _ _
  unfold Factor.linear
  rw [D.C.hom _ _ trivial trivial]
  exact D.source.mul (D.C.mem gen x) (D.C.mem gen y)

theorem scalar_section (gen : CosetWords.SignedGenerates G S) :
    AbelianOver G (scalarKernel B) (linearKernel B) := by
  refine ⟨(SimpleQuotients.jointKernel_normal (fun i => (B i).epi gen)).1,?_,?_,?_⟩
  · apply monoid
    · exact fun i => ((B i).rep gen).one
    intro x y hx hy i v j
    rw [((B i).rep gen).mul (x:=x) (y:=y) trivial trivial,hx i _,hy i _]
  · intro x h
    exact (scalar_iff B gen).mpr (fun i => ⟨1,fun v j => (h i v j).trans (one_mul _).symm⟩)
  intro x y hx hy i
  exact comm_identity ((B i).rep gen) ((scalar_iff B gen).mp hx i) ((scalar_iff B gen).mp hy i)

omit [DecidableEq E] in
theorem Factor.map_power (D : Factor G S Y ι) (x) (c) :
    D.C.ρ (gp G x c) = gp D.C.Z (D.C.ρ x) c := by
  induction c with
  | zero => exact D.C.hom.one (CosetWords.whole_subgroup _)
  | succ c ih => rw [gp,gp,D.C.hom _ _ trivial trivial,ih]

theorem scalar_exponent (gen : CosetWords.SignedGenerates G S) (h : Multiple r c)
    (dim : ∀ i, (B i).dim ≤ r) (x) (hx : scalarKernel B x) :
    linearKernel B (gp G x c) := by
  intro i
  unfold Factor.linear
  rw [(B i).map_power]
  exact root (B i).source (B i).det ((B i).C.mem gen x) ((scalar_iff B gen).mp hx i)
    (h.2 _ (Nat.lt_of_lt_of_le (by decide) (B i).source.size) (dim i))

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Reps)
open SWP.Affine (gp)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A H : Fin n → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (mv sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}
variable {B : Fin b → Factor G S Y ι} {Z : Fin s → Fin n → Mat E r}

/-! ## Disjoint diagonal blocks and the unitriangular kernel -/

set_option genInjectivity false in
/-- Bases respecting the composition series. Entries on and below the
diagonal are either those of the identity or in a named nontrivial block. -/
structure Adapted (B : Fin b → Factor G S Y ι) (Z : Fin s → Fin n → Mat E r) where
  tables : Tables G Z
  start : Fin b → Fin r
  fits : ∀ l, (start l).val + (B l).dim ≤ r
  unique : ∀ l t, (B l).C.slot = (B t).C.slot → start l = start t → l = t
  below : ∀ k (i j : Fin r), j.val ≤ i.val →
    (∀ x, Z k x i j = unit i j) ∨
    ∃ l, (B l).C.slot = k ∧ ∃ a b : Fin (B l).dim,
      i.val = (start l).val + a.val ∧ j.val = (start l).val + b.val ∧
        ∀ x, Z k x i j = (B l).linear x a b

theorem Adapted.dimension (A : Adapted B Z) (l) : (B l).dim ≤ r :=
  Nat.le_trans (Nat.le_add_left _ _) (A.fits l)

theorem Adapted.number (A : Adapted B Z) : b ≤ r*s :=
  count (fun l => pack (B l).C.slot (A.start l)) (fun l t h =>
    A.unique l t (unpack h).1 (unpack h).2)

theorem unit_offset {i j : Fin r} {u v : Fin d}
    (e : i.val = k+u.val) (f : j.val = k+v.val) : unit (R:=E) u v = unit i j := by
  by_cases h : v = u
  · subst v
    have p := Fin.ext (f.trans e.symm)
    rw [p,unit_eq,unit_eq]
  have ne : j ≠ i := by
    intro eq
    subst j
    exact h (Fin.ext (Nat.add_left_cancel (f.symm.trans e)))
  rw [unit_ne h,unit_ne ne]

theorem Adapted.unitriangular (A : Adapted B Z) (x) (hx : linearKernel B x) : Depth Z 1 x := by
  intro k i j lt
  apply Rank.sub_zero.mpr
  rcases A.below k i j (Nat.le_of_lt_succ lt) with e|⟨l,_,u,v,h,f,e⟩
  · exact e x
  exact (e x).trans ((identity_iff.mp (hx l) u v).trans (unit_offset h f))

def projectiveCost (u v b q r s : Nat) :=
  combined v b (single u (bits q r s) q r) (bits q r s)

variable [Field R] [DecidableEq R] [DecidableEq E]

theorem projective_reps (width : ClassWidth u) (kernel : KernelDiameter v)
    (sch : Projective.Schreier) (gen : CosetWords.SignedGenerates G S) (f : Embedding ι)
    (U : Tables G Y) (alpha : Alphabet R q label) (hq : 0 < q) (B : Fin b → Factor G S Y ι) :
    Reps G (scalarKernel B) (Bounded G S) (projectiveCost u v b q r s) :=
  all_images kernel gen (fun i => (B i).epi gen) (fun i => (B i).simple sch)
    (log_order alpha U) (fun i => (B i).diameter width sch gen f U alpha hq)

theorem explicit_bound (width : ClassWidth u) (kernel : KernelDiameter v)
    (sch : Projective.Schreier) (gen : CosetWords.SignedGenerates G S) (f : Embedding ι)
    (U : Tables G Y) (alpha : Alphabet R q label) (hq : 0 < q) (A : Adapted B Z)
    (hc : Multiple r c) (hp : numeral E p = 0) (pos : 0 < p) :
    ∀ x, Bounded G S x (lift_cost (projectiveCost u v b q r s) (bits q r s) c (p^r) r) :=
  triangular_lift (budget G S) (test G S) (generated gen) (log_order alpha U)
    (projective_reps width kernel sch gen f U alpha hq B) (scalar_section B gen)
    hc.1 (scalar_exponent B gen hc A.dimension) A.tables hp pos A.unitriangular

end

section
variable {X : Nat}

/-! ## An absolute polynomial bound for every correction cost -/

theorem factor (a : i ≤ X^u) (b : j ≤ X^v) : i*j ≤ X^(u+v) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul a b

theorem factor_rev (a : i ≤ X^u) (b : j ≤ X^v) : i*j ≤ X^(v+u) := by
  rw [Nat.add_comm]
  exact factor a b

theorem extra (big : 2 ≤ X) (a : i ≤ X^u) (b : j ≤ X^u) : i+j ≤ X^(u+1) := by
  rw [Nat.pow_succ]
  have e := Nat.mul_le_mul_left (X^u) big
  rw [Nat.mul_two] at e
  exact Nat.le_trans (Nat.add_le_add a b) e

theorem pad (big : 2 ≤ X) (a : i ≤ X^u) : i+1 ≤ X^(u+1) :=
  extra big a (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big))

theorem repeat_cost (big : 2 ≤ X) (a : i ≤ X^u) : i+1+i ≤ X^(u+2) :=
  extra big (pad big a) (Nat.le_trans a (Nat.pow_le_pow_right
    (Nat.lt_of_lt_of_le (by decide) big) (Nat.le_succ _)))

theorem projective_polynomial (big : 2 ≤ X) (ground : q^r ≤ X) (low : bits q r s ≤ X^4)
    (num : b ≤ X^2) : projectiveCost u v b q r s ≤ X^(v+u+21) := by
  have constant (c : Nat) := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=c)))
    (Nat.pow_le_pow_left big _)
  have one := factor (factor (constant u) low) (repeat_cost big (Nat.pow_le_pow_left ground 4))
  have cube := Nat.pow_le_pow_left num 3
  rw [← Nat.pow_mul] at cube
  have two := factor (factor (factor (constant v) cube) (pad big one)) low
  rw [show (2:Nat)*3 = 6 from rfl,Nat.add_right_comm v 6 (u+4+6+1),Nat.add_assoc u,Nat.add_assoc u,
    ← Nat.add_assoc v u] at two
  exact two

theorem lift_polynomial (big : 2 ≤ X) (hd : d ≤ X^i) (hk : k ≤ X^4)
    (hc : c ≤ X^4) (he : e ≤ X^1) (hr : 5^r ≤ X^3) :
    lift_cost d k c e r ≤ X^(i+24) := by
  have pos := Nat.lt_of_lt_of_le (show 0 < 2 from by decide) big
  have a : price k c (d+1+d) ≤ X^(i+11) :=
    factor_rev (u:=5) (v:=i+6) (pad big hk) (factor_rev (u:=4) (v:=i+2) hc (repeat_cost big hd))
  have mid : middle d k c ≤ X^(i+12) := extra big a (Nat.le_trans hd
    (Nat.pow_le_pow_right pos (Nat.le_add_right _ _)))
  have high : 5^r * price k e (middle d k c+1+middle d k c) ≤ X^(i+23) :=
    factor_rev (u:=3) (v:=i+20) hr (factor_rev (u:=5) (v:=i+15) (pad big hk)
      (factor_rev (u:=1) (v:=i+14) he (repeat_cost big mid)))
  exact extra big high (Nat.le_trans mid (Nat.pow_le_pow_right pos
    (Nat.add_le_add_left (by decide : 12 ≤ 23) _)))

theorem scale (a : i ≤ q^u) (l : q^r ≤ X) : i^r ≤ X^u := by
  have e := Nat.pow_le_pow_left a r
  rw [← Nat.pow_mul,Nat.mul_comm u,Nat.pow_mul] at e
  exact Nat.le_trans e (Nat.pow_le_pow_left l _)

theorem polynomial (hq : 2 ≤ q) (hr : 0 < r) (hs : 0 < s) (hp : p ≤ q)
    (hc : c ≤ 2^(4*r)) (hb : b ≤ r*s) :
    lift_cost (projectiveCost u v b q r s) (bits q r s) c (p^r) r ≤
      (s*q^r)^(v+u+45) := by
  let X := s*q^r
  have pos := Nat.lt_of_lt_of_le (show 0 < 2 from by decide) hq
  have a : q^r ≤ X := Nat.le_mul_of_pos_left _ hs
  have small {i} (hi : i ≤ X) : i ≤ X^1 := by rwa [Nat.pow_one]
  have m := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=r)))
    (Nat.le_trans (Nat.pow_le_pow_left hq _) a)
  have t := Nat.le_trans (show q ≤ q^r from by
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
      (Nat.pow_le_pow_right pos hr)) a
  have z : s ≤ X := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
  have low : bits q r s ≤ X^4 := factor (factor (factor (small t) (small m))
    (small m)) (small z)
  have big := Nat.le_trans hq t
  have num := Nat.le_trans hb (factor (small m) (small z))
  have scalar : c ≤ X^4 := by
    rw [Nat.pow_mul] at hc
    exact Nat.le_trans hc (scale (Nat.pow_le_pow_left hq _) a)
  exact lift_polynomial big (projective_polynomial big a low num) low scalar
    (small (Nat.le_trans (Nat.pow_le_pow_left hp r) a))
    (scale (Nat.le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left hq _)) a)

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Reps)
open SWP.Affine (gp)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A H : Fin n → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (mv sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}
variable {B : Fin b → Factor G S Y ι} {Z : Fin s → Fin n → Mat E r}
variable [Field R]

/-! ## Lemma 3.25, signed diameter of simultaneous linear copies -/

theorem Alphabet.two (alpha : Alphabet R q label) : 2 ≤ q := by
  apply Nat.le_of_not_gt
  intro small
  have z (x : R) : (label x).val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (label x).isLt
      (Nat.le_of_lt_succ small)))
  exact zero_ne_one (alpha.inj 0 1 (Fin.ext ((z _).trans (z _).symm)))

theorem empty_tables (U : Tables G Y) (h : s = 0 ∨ r = 0) (x) :
    Bounded G S x d := by
  have e : x = G.one := by
    apply U.faithful
    intro k i j
    rcases h with rfl|rfl
    · exact Fin.elim0 k
    exact Fin.elim0 i
  rw [e]
  exact (budget G S).up (budget G S).one (Nat.zero_le _)

variable [DecidableEq R] [DecidableEq E]

/-- The exponent depends only on the constants in 3.4 and 3.6.
The data are the original coordinates, an embedding into a splitting
field of characteristic p, and the nontrivial irreducible constituents
in bases adapted to the composition series. A.4 enters through 3.24. -/
theorem diameter (width : ClassWidth u) (kernel : KernelDiameter v)
    (sch : Projective.Schreier) (gen : CosetWords.SignedGenerates G S) (f : Embedding ι)
    (U : Tables G Y) (alpha : Alphabet R q label) (A : Adapted B Z)
    (hp : numeral E p = 0) (pos : 0 < p) (le : p ≤ q) (x : Fin n) :
    ∃ w : SignedWord a, w.length ≤ (s*q^r)^(v+u+45) ∧ evalWord G S w = x := by
  rcases Nat.eq_zero_or_pos s with e|hs
  · exact empty_tables U (.inl e) x
  rcases Nat.eq_zero_or_pos r with e|hr
  · exact empty_tables U (.inr e) x
  obtain ⟨c,h,lim⟩ := common r
  have D := explicit_bound width kernel sch gen f U alpha
    (Nat.lt_of_lt_of_le (by decide) alpha.two) A h hp pos x
  exact (budget G S).up D (polynomial alpha.two hr hs le lim A.number)

end

end SWP.SimultaneousLinear
