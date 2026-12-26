import SWP.S06FactorActions.Models.AltSample
import SWP.S08OrbitComparisons.Classical.ClassicalReader

/-! # One sampling power fixes each probe and kills the complementary action -/

namespace SWP.ClassicalSampling
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp gp_add gp_one gp_mul gp_mem)
open SWP.AltSample (Hit)
open SWP.Outer (Auto)
open SWP.Section (Hom card_inj)
variable {a b c d e f h k l m n p q r t u v w : Nat} {G : FinGroup n} {T : FinGroup m}
  {H : FinGroup d} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {θ : Fin m → Fin m} {K B : Fin n → Prop}
  {x y s z : Fin n}

def exponent (p q h : Nat) := (q^h-1)*(p-1)

theorem kills (h : gp G s w = G.one) (j) : gp G s (w*j) = G.one := by
  rw [gp_mul,h,Mixed.gp_unit]

theorem divides (dv : p ∣ q) (pos : 0 < h) : p ∣ q^h := by
  cases h with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ h =>
    obtain ⟨a,e⟩ := dv
    exact ⟨a*q^h,by rw [Nat.pow_succ,Nat.mul_comm,← Nat.mul_assoc,← e]⟩

theorem preserves (pp : 2 ≤ p) (pq : p ∣ q) (hq : 2 ≤ q) (ph : 0 < h)
    (period : gp G z p = G.one) : gp G z (exponent p q h) = z := by
  obtain ⟨a,e⟩ := divides pq ph
  have e₀ : gp G z (q^h) = G.one := by rw [e]; exact kills period _
  have h₀ := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have k := kills e₀ (p-1)
  have hp : 1 ≤ p := Nat.le_trans (by decide) pp
  apply cancel_right G (x:=gp G z (p-1))
  have hz : G.mul z (gp G z (p-1)) = gp G z (1+(p-1)) := by rw [gp_add,gp_one]
  rw [← gp_add,hz]
  unfold exponent
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (show 1 ≤ q^h from Nat.pow_pos h₀),
    Nat.add_comm 1,Nat.sub_add_cancel hp,k,period]

theorem size (pp : 2 ≤ p) (pq : p ≤ q) (ph : 0 < h) (fit : h ≤ r) :
    0 < exponent p q h ∧ exponent p q h ≤ q^(2*r) := by
  have hq := Nat.le_trans pp pq
  have pos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  have tall := Nat.pow_le_pow_right pos (show 1 ≤ h from ph)
  rw [Nat.pow_one] at tall
  have a : 0 < p-1 := by cases p with
    | zero => exact (Nat.not_succ_le_zero _ pp).elim
    | succ p => exact Nat.le_of_succ_le_succ pp
  have b : 0 < q^h-1 := by
    have k : 2 ≤ q^h := Nat.le_trans hq tall
    exact Nat.sub_le_sub_right k 1
  refine ⟨Nat.mul_pos b a,?_⟩
  rw [Nat.two_mul,Nat.pow_add]
  have up := Nat.pow_le_pow_right pos fit
  exact Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) up)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans pq (Nat.le_trans tall up)))

section
variable [DecidablePred K]

/-! ## Counting successful elements before and after projective projection -/

theorem same_fibre (grp : FiniteSubgroup G K) (onto : Onto G K T ρ) (t) :
    coreCard (fiber K ρ t) = coreCard (fiber K ρ T.one) := by
  obtain ⟨a,ha,rfl⟩ := onto.surj t
  apply card_reindex (mulLeftBij G a)
  intro x
  change (K (G.mul a x) ∧ ρ (G.mul a x) = ρ a) ↔ _
  constructor
  · rintro ⟨mem,e⟩
    have hx := (mul_mem grp ha x).mp mem
    refine ⟨hx,cancel_left T (x:=ρ a) ?_⟩
    rw [← onto.mul a x ha hx,e,T.mul_one]
  rintro ⟨hx,e⟩
  exact ⟨(mul_mem grp ha x).mpr hx,by rw [onto.mul _ _ ha hx,e,T.mul_one]⟩

theorem preimage (grp : FiniteSubgroup G K) (onto : Onto G K T ρ)
    (P : Fin m → Prop) [DecidablePred P] :
    coreCard (fun x => K x ∧ P (ρ x)) = coreCard (fiber K ρ T.one) * coreCard P := by
  apply fiber_constant ρ (fun _ h => h.2)
  intro t ht
  apply Eq.trans _ (same_fibre grp onto t)
  apply card_congr
  intro x
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ht⟩,h.2⟩⟩

theorem project (grp : FiniteSubgroup G K) (onto : Onto G K T ρ)
    (P : Fin m → Prop) [DecidablePred P] {U : Fin n → Prop} [DecidablePred U]
    (bound : coreCard K ≤ w*coreCard U)
    (f : Fin n → Fin n) (maps : ∀ x, U x → K (f x) ∧ P (ρ (f x)))
    (inj : ∀ x y, U x → U y → f x = f y → x = y) : m ≤ w*coreCard P := by
  have a := card_inj (H:=U) (B:=fun x => K x ∧ P (ρ x)) f maps inj
  have h := Nat.le_trans bound (Nat.mul_le_mul_left w a)
  rw [kernel_order grp onto,preimage grp onto,Nat.mul_left_comm] at h
  obtain ⟨z,hz,ez⟩ := onto.surj T.one
  exact Nat.le_of_mul_le_mul_left h (card_pos (i:=z) ⟨hz,ez⟩)

end

/-! ## Power images in the projective quotient and under automorphisms -/

theorem power_map (grp : FiniteSubgroup G K) (hom : Hom G K T ρ) (hx : K x) (j) :
    ρ (gp G x j) = gp T (ρ x) j := by
  induction j with
  | zero => exact hom.one grp
  | succ j ih =>
    rw [gp,hom _ _ (gp_mem grp hx j) hx,ih,gp]

theorem in_kernel (ep : SimpleQuotients.Epi G H π) (s) : π (gp G s d) = H.one := by
  have f : Hom G CosetWords.Whole H π := fun x y _ _ => ep.map_mul x y
  exact (power_map (CosetWords.whole_subgroup G) f (x:=s) trivial _).trans (Mixed.period H _)

theorem auto_hit (f : Auto T θ) (y) (k) :
    coreCard (Hit T k y) ≤ coreCard (Hit T k (θ y)) := by
  apply card_inj θ _ (fun x z _ _ e => f.inj x z e)
  intro x h
  have p : Hom T CosetWords.Whole T θ := fun i j _ _ => f.mul i j
  exact (power_map (CosetWords.whole_subgroup T) p (x:=x) trivial k).symm.trans (congrArg θ h)

theorem commutes (e : G.mul z s = G.mul s z) (f : G.mul y z = G.mul z y) :
    G.mul z (conjugate G y s) = G.mul (conjugate G y s) z := by
  have a := congrArg (conjugate G y) e
  rw [conjugate_product,conjugate_product,(commuting G _ _).mpr f] at a
  exact a

theorem conjugate_killed (ord : gp G s w = G.one) (d j) (y) :
    gp G (conjugate G y (gp G s d)) (w*j) = G.one := by
  rw [Minimal.conjugate_gp,← gp_mul,← Nat.mul_assoc,Nat.mul_comm d w,
    Nat.mul_assoc,kills ord,conjugate_identity]

section
variable [DecidablePred K] [DecidablePred B]

/-! ## A conjugacy orbit gives a lower bound at every prescribed probe -/

theorem mass (grp : FiniteSubgroup G B)
    (idx : coreCard K ≤ u*coreCard B)
    (cent : coreCard (Stab (conjAction G) B s) ≤ v) :
    coreCard K ≤ (u*v)*coreCard (Orbit (conjAction G) B s) := by
  rw [orbit_stabilizer (conjAction G) grp s] at idx
  rw [Nat.mul_assoc]
  exact Nat.le_trans idx (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cent))

theorem sample (grp : FiniteSubgroup G K) (onto : Onto G K T ρ)
    (sub : ∀ g, B g → K g) (mem : K (gp G s d))
    (count : coreCard K ≤ w*coreCard (Orbit (conjAction G) B (gp G s d)))
    (ord : gp G s (q^h-1) = G.one) (hz : K z)
    (fixed : gp G z (exponent p q h) = z) (comm : G.mul z s = G.mul s z)
    (support : ∀ g, B g → G.mul g z = G.mul z g) :
    m ≤ w*coreCard (Hit T (exponent p q h) (ρ z)) := by
  apply project grp onto _ count (G.mul z) _ (fun _ _ _ _ e => cancel_left G e)
  rintro _ ⟨g,b,rfl⟩
  have a := sub _ b
  have l : K (G.mul z (conjugate G g (gp G s d))) :=
    grp.2.1 z _ hz (grp.2.1 _ _ (grp.2.1 _ _ a mem) (grp.2.2 _ a))
  refine ⟨l,?_⟩
  have c := commutes (AltSample.commute_power comm d).symm (support g b)
  change gp T (ρ (G.mul z (conjugate G g (gp G s d)))) _ = _
  rw [← power_map grp (show Hom G K T ρ from onto.mul) l,
    AltSample.multiply_power c,fixed,exponent,conjugate_killed ord,G.mul_one]

end

section
open SWP.Pairing (Vec Mat combine unit)
open SWP.Rank (mv tr Rows mv_congr mv_unit mv_zeros mv_linear zeros Independent)
open SWP.Coefficients (EqV)
open SWP.Restriction (Subspace)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {F : Rows R r l} {Z : Fin n → Prop} {V U : Vec R r}

/-! ## The subspace determined by images of a short list of vectors -/

def Agrees (X : Fin n → Mat R r) (A : Fin a → Vec R r) (x y : Fin n) :=
  ∀ i, EqV (mv (X x) (A i)) (mv (X y) (A i))

def Forced (X : Fin n → Mat R r) (Z : Fin n → Prop) (A : Fin a → Vec R r) (u : Vec R r) :=
  ∀ x y, Z x → Z y → Agrees X A x y → EqV (mv (X x) u) (mv (X y) u)

theorem space (X : Fin n → Mat R r) (Z : Fin n → Prop) (A : Fin a → Vec R r) :
    Subspace (Forced X Z A) := by
  constructor
  · exact fun x y _ _ _ i => (mv_zeros (X x) i).trans (mv_zeros (X y) i).symm
  · intro u v e h x y p q f i
    rw [← mv_congr _ e,h x y p q f i,mv_congr _ e]
  intro u v k h d x y p q f i
  rw [mv_linear,mv_linear,h x y p q f i,d x y p q f i]

theorem forced_col (X : Fin n → Mat R r) (Z : Fin n → Prop) (A : Fin a → Vec R r) (i) :
    Forced X Z A (A i) := fun _ _ _ _ h => h i

theorem Forced.more (h : Forced X Z A U) (V : Vec R r) : Forced X Z (Rank.cons V A) U := by
  intro x y p q e
  apply h x y p q
  intro i
  exact e i.succ

theorem determined (rep : Rep G X) (all : ∀ j, Forced X Z A (unit j))
    (hx : Z x) (hy : Z y) (h : Agrees X A x y) : x = y := by
  apply rep.faith
  intro i j
  exact (mv_unit (X x) j i).symm.trans ((all j x y hx hy h i).trans (mv_unit (X y) j i))

end

section
open SWP.Pairing (Vec Mat combine unit)
open SWP.Rank (mv tr Rows mv_congr mv_unit mv_zeros mv_linear zeros Independent)
open SWP.Coefficients (EqV)
open SWP.Restriction (Subspace)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {F : Rows R r l} {Z : Fin n → Prop} {V U : Vec R r}
variable [DecidablePred Z]

/-! ## Bounding the group by supplementing independent forced columns -/

theorem frame_count (rep : Rep G X) (alpha : Alphabet R q label)
    (all : ∀ j, Forced X Z A (unit j)) : coreCard Z ≤ q^(a*r) := by
  let f := fun x => record label (fun i => mv (X x) (A i))
  have inj (x y) (hx : Z x) (hy : Z y) (e : f x = f y) : x = y :=
    determined rep all hx hy (read_record alpha e)
  have p := card_inj (B:=CosetWords.Whole) f (fun _ _ => trivial) inj
  rw [card_full (P:=CosetWords.Whole) (fun _ => trivial),← Nat.pow_mul,Nat.mul_comm r a] at p
  exact p

omit [DecidablePred Z] in
theorem extend_forced (cols : ∀ i, Forced X Z A (tr F i)) (V : Vec R r) :
    ∀ i, Forced X Z (Rank.cons V A) (tr (Restriction.extend V F) i) := by
  apply Rank.allRows
  · exact forced_col X Z (Rank.cons V A) (Rank.first a)
  exact fun i => (cols i).more V

theorem supplement [DecidableEq R] (rep : Rep G X) (alpha : Alphabet R q label)
    (ind : Independent F) (cols : ∀ i, Forced X Z A (tr F i)) (slack : r ≤ l+t) :
    coreCard Z ≤ q^((a+t)*r) := by
  induction t generalizing l a with
  | zero =>
    apply frame_count rep alpha
    intro i
    apply (space X Z A).in_range cols
    apply Restriction.range_closed ind
    intro miss
    have z := (Restriction.extend_indep ind miss).bound
    exact Nat.not_succ_le_self l (Nat.le_trans z slack)
  | succ t ih =>
    apply Decidable.byContradiction
    intro no
    have all (i) : Forced X Z A (unit i) := by
      apply (space X Z A).in_range cols
      apply Restriction.range_closed ind
      intro miss
      apply no
      rw [show a+(t+1) = (a+1)+t from (Nat.succ_add a t).symm]
      apply ih (Restriction.extend_indep ind miss) (extend_forced cols (unit i))
      exact Nat.le_trans slack (Nat.le_of_eq (Nat.succ_add l t).symm)
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.two
    exact no (Nat.le_trans (frame_count rep alpha all) (Nat.pow_le_pow_right pos
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))

end

section
open SWP.Pairing (Vec Mat combine unit)
open SWP.Rank (mv tr Rows mv_congr mv_unit mv_zeros mv_linear zeros Independent)
open SWP.Coefficients (EqV)
open SWP.Restriction (Subspace)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {F : Rows R r l} {Z : Fin n → Prop} {V U : Vec R r}

/-! ## Restricting a cyclic action to a power costs only the residue -/

/-- A block coordinatization. The unpowered map acts transitively on
its nonzero vectors, as multiplication by a primitive element does. -/
structure Cycle (G : FinGroup n) (X : Fin n → Mat R r) (s : Fin n)
    (V : Vec R r) (L : Fin b → Vec R r) : Prop where
  cover : ∀ i, EqV (L i) (zeros R r) ∨ ∃ k, EqV (L i) (mv (X (gp G s k)) V)
  inside : ∀ k, ∃ i, EqV (L i) (mv (X (gp G s k)) V)

def Central (G : FinGroup n) (Z : Fin n → Prop) (s : Fin n) :=
  ∀ x, Z x → G.mul x s = G.mul s x

theorem Forced.act (p : Forced X Z A V) (rep : Rep G X) (e : Central G Z s) :
    Forced X Z A (mv (X s) V) := by
  intro x y hx hy a
  apply (rep.product x s V).symm.trans
  rw [e x hx]
  apply (rep.product s x V).trans
  apply EqV.trans (mv_congr _ (p x y hx hy a))
  apply (rep.product s y V).symm.trans
  rw [← e y hy]
  exact rep.product _ _ _

theorem split (rep : Rep G X) (s : Fin n) (V : Vec R r) (d j k) :
    EqV (mv (X (gp G s (d*k+j))) V)
      (mv (X (gp G s j)) (mv (X (gp G (gp G s d) k)) V)) := by
  rw [Nat.add_comm,gp_add,gp_mul]
  exact rep.product _ _ _

theorem Cycle.residue {L : Fin b → Vec R r} (c : Cycle G X s V L)
    (rep : Rep G X) (e : Central G Z (gp G s d)) (p : Forced X Z A V)
    (pos : 0 < d) (i : Fin b) :
    ∃ j : Fin d, ∃ u, Forced X Z A (L u) ∧ EqV (L i) (mv (X (gp G s j.val)) (L u)) := by
  rcases c.cover i with zero|⟨l,live⟩
  · exact ⟨⟨0,pos⟩,i,(space X Z A).same zero.symm (space X Z A).zero,(rep.act_one _).symm⟩
  obtain ⟨k,j,rfl,lt⟩ := Affine.remainder pos l
  obtain ⟨u,h⟩ := c.inside (d*k)
  rw [gp_mul] at h
  have comm : Central G Z (gp G (gp G s d) k) :=
    fun x hx => (AltSample.commute_power (e x hx) k).symm
  exact ⟨⟨j,lt⟩,u,(space X Z A).same h.symm (p.act rep comm),
    live.trans ((split rep _ _ _ _ _).trans (mv_congr _ h.symm))⟩

end

section
open SWP.Pairing (Vec Mat combine unit)
open SWP.Rank (mv tr Rows mv_congr mv_unit mv_zeros mv_linear zeros Independent)
open SWP.Coefficients (EqV)
open SWP.Restriction (Subspace)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {F : Rows R r l} {Z : Fin n → Prop} {V U : Vec R r}
variable {L M : Fin b → Vec R r}

/-! ## Encoding two complementary blocks by forced coordinates and two residues -/

def Direct (L M : Fin b → Vec R r) :=
  ∀ i j i' j', EqV (combine 1 (L i) (M j)) (combine 1 (L i') (M j')) → i = i' ∧ j = j'

def Address (G : FinGroup n) (X : Fin n → Mat R r) (s : Fin n) (label : R → Fin q)
    (F : Rows R r l) (L M : Fin b → Vec R r) (d : Nat)
    (u : Fin (b*b)) (v : Fin ((d*d)*q^l)) := ∃ i j i' j', ∃ t t' : Fin d, ∃ c : Vec R l,
  pack i j = u ∧ pack (SimultaneousLinear.code q l (fun a => label (c a))) (pack t t') = v ∧
  EqV (L i) (mv (X (gp G s t.val)) (L i')) ∧ EqV (M j) (mv (X (gp G s t'.val)) (M j')) ∧
  EqV (mv F c) (combine 1 (L i') (M j'))

theorem address (rep : Rep G X) (label : R → Fin q) (e : Central G Z (gp G s d))
    (pos : 0 < d) (left : Cycle G X s V L) (right : Cycle G X s U M)
    (p : Forced X Z A V) (q' : Forced X Z A U) (basis : Rank.Basis (Forced X Z A) F)
    (u : Fin (b*b)) : ∃ v, Address G X s label F L M d u v := by
  obtain ⟨i,j,rfl⟩ := MatrixReader.decode u
  obtain ⟨t,i',a,h⟩ := left.residue rep e p pos i
  obtain ⟨t',j',c,k⟩ := right.residue rep e q' pos j
  obtain ⟨v,y⟩ := (basis.span _).mp ((space X Z A).add 1 a c)
  exact ⟨_,i,j,i',j',t,t',v,rfl,rfl,h,k,y⟩

theorem unique (alpha : Alphabet R q label) (dir : Direct L M)
    {u v : Fin (b*b)} {z : Fin ((d*d)*q^l)}
    (p : Address G X s label F L M d u z) (h : Address G X s label F L M d v z) : u = v := by
  obtain ⟨i,j,k,l,t,t',c,rfl,rfl,f,g,cp⟩ := p
  obtain ⟨i',j',k',l',w,w',y,rfl,e,f',g',yp⟩ := h
  obtain ⟨ec,a⟩ := unpack e
  obtain ⟨rfl,rfl⟩ := unpack a
  have same := mv_congr F (x:=y) (y:=c) (fun j => alpha.inj _ _ (SimultaneousLinear.read ec j))
  obtain ⟨rfl,rfl⟩ := dir _ _ _ _ (yp.symm.trans (EqV.trans same cp))
  have a := f.trans f'.symm
  have b := g.trans g'.symm
  have eq : EqV (combine 1 (L i) (M j)) (combine 1 (L i') (M j')) := by
    intro x
    rw [combine,combine,a x,b x]
  obtain ⟨rfl,rfl⟩ := dir _ _ _ _ eq
  rfl

/-! ## The two cyclic orbits determine all but constantly many dimensions -/

theorem compare (hq : 2 ≤ q) (le : q^h ≤ q^l) : h ≤ l := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  apply Nat.le_of_not_gt
  intro lt
  have e := Nat.le_trans (Nat.pow_le_pow_right pos lt) le
  rw [Nat.pow_succ] at e
  have f := Nat.le_trans (Nat.mul_le_mul_left _ hq) e
  rw [Nat.mul_two] at f
  exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.pow_pos pos)) f

theorem index_four (hq : 2 ≤ q) (idx : d ≤ 4*(q+1)) : d ≤ q^4 := by
  have e := Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 2) hq) q
  rw [← Nat.two_mul] at e
  have f := Nat.le_trans idx (Nat.mul_le_mul_left 4 e)
  rw [← Nat.mul_assoc] at f
  rw [Nat.pow_succ q 3]
  exact Nat.le_trans f (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3))

theorem dimension (hq : 2 ≤ q) (idx : d ≤ 4*(q+1)) (dim : r ≤ h+h+130)
    (test : q^h*q^h ≤ d*d*q^l) : r ≤ l+138 := by
  have p := index_four hq idx
  have len := Nat.le_trans test (Nat.mul_le_mul_right _ (Nat.mul_le_mul p p))
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
    Nat.add_comm (4+4) l] at len
  have w := Nat.le_trans dim (Nat.add_le_add_right (compare hq len) 130)
  rw [Nat.add_assoc] at w
  exact w

theorem slack (rep : Rep G X) (alpha : Alphabet R q label) (e : Central G Z (gp G s d))
    (pos : 0 < d) (idx : d ≤ 4*(q+1)) (dim : r ≤ h+h+130)
    {L M : Fin (q^h) → Vec R r} (dir : Direct L M)
    (left : Cycle G X s V L) (right : Cycle G X s U M)
    (p : Forced X Z A V) (z : Forced X Z A U) (basis : Rank.Basis (Forced X Z A) F) :
    r ≤ l+138 := by
  obtain ⟨f,t⟩ := CosetWords.finite_selection _ (address rep label e pos left right p z basis)
  exact dimension alpha.two idx dim (SimultaneousLinear.count f (fun i j h => by
    have a := t i
    rw [h] at a
    exact unique alpha dir a (t j)))

end

section
open SWP.Pairing (Vec Mat combine unit)
open SWP.Rank (mv tr Rows mv_congr mv_unit mv_zeros mv_linear zeros Independent)
open SWP.Coefficients (EqV)
open SWP.Restriction (Subspace)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {F : Rows R r l} {Z : Fin n → Prop} {V U : Vec R r}

/-! ## A linear exponent for the centralizer without a proper-subfield argument -/

def seeds (V U : Vec R r) : Fin 2 → Vec R r :=
  Rank.cons V (Rank.cons U (fun i : Fin 0 => nomatch i))

/-- At most two seed images and 138 supplementary images are needed.
For the powered map, the two residues cost at most eight dimensions
over the coefficient field. The complement has dimension at most 130. -/
theorem centralizer [DecidableEq R] [DecidablePred Z] (rep : Rep G X)
    (alpha : Alphabet R q label) (e : Central G Z (gp G s d))
    (pos : 0 < d) (idx : d ≤ 4*(q+1)) (dim : r ≤ h+h+130)
    {L M : Fin (q^h) → Vec R r} (dir : Direct L M)
    (left : Cycle G X s V L) (right : Cycle G X s U M) : coreCard Z ≤ q^(140*r) := by
  have p : Forced X Z (seeds V U) V := forced_col X Z (seeds V U) (Rank.first 1)
  have z : Forced X Z (seeds V U) U := forced_col X Z (seeds V U) (Rank.first 0).succ
  apply Decidable.byContradiction
  intro no
  apply Restriction.basis (space X Z (seeds V U)) (Restriction.capacity _)
  intro b F _ basis
  have le := slack rep alpha e pos idx dim dir left right p z basis
  exact no (supplement rep alpha basis.indep (Restriction.cols basis) le)

end

end SWP.ClassicalSampling
