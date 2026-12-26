import SWP.S06FactorActions.Models.ClassicalDataPrime

/-! # A common interface for probe data and uniform cost bounds -/

namespace SWP.ClassicalData
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp gp_mem)
open SWP.ClassicalReader (Cap)
variable {a b c d e f h k l m n p q r t u v w : Nat} {G : FinGroup n} {T : FinGroup m}
  {H : FinGroup d} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {θ : Fin m → Fin m} {S : Fin a → Fin m}
  {x s z : Fin n} {D : Fin m → Prop}

section
open SWP.ClassicalSampling (Hits)
variable {Y : Fin a → Fin m → Prop} {interval larger : Nat → Nat}

structure ProbeData (T : FinGroup m) (S : Fin a → Fin m) (Y : Fin a → Fin m → Prop)
    [dec : ∀ i, DecidablePred (Y i)] (w : Nat) (interval : Nat → Nat) : Prop where
  invariant : Invariant T S
  reader : ∃ b, b ≤ w ∧ Mixed.Data T S b
  powers : ClassicalPowers.Uniform T w
  offers : Offers T S Y w interval
  sample : ∃ j, 0 < j ∧ j ≤ w ∧ Hits T S j w
  small : SmallInvolution T w

def Admits (T : FinGroup m) (w : Nat) (interval : Nat → Nat) :=
  ∃ a, ∃ S : Fin a → Fin m, ∃ Y : Fin a → Fin m → Prop,
    ∃ dec : ∀ i, DecidablePred (Y i), @ProbeData a m T S Y dec w interval

theorem hits_mono (p : Hits T S k w) (le : w ≤ t) : Hits T S k t :=
  ⟨Nat.le_trans p.1 (Nat.mul_le_mul_right _ le),
    fun i => Nat.le_trans (p.2 i) (Nat.mul_le_mul_right _ le)⟩

theorem Offers.mono [dec : ∀ i, DecidablePred (Y i)] (h : Offers T S Y w interval)
    (le : w ≤ t) (long : ∀ n, interval n ≤ larger n) : Offers T S Y t larger :=
  ⟨h.group,h.contains,Nat.le_trans h.total le,
    fun i n b p => h.moves i n b (Nat.le_trans (long n) p)⟩

theorem ProbeData.mono [dec : ∀ i, DecidablePred (Y i)] (h : ProbeData T S Y w interval)
    (le : w ≤ t) (long : ∀ n, interval n ≤ larger n) : ProbeData T S Y t larger := by
  obtain ⟨z,zh,d⟩ := h.reader
  obtain ⟨j,p,q,c⟩ := h.sample
  exact ⟨h.invariant,⟨z,Nat.le_trans zh le,d⟩,h.powers.mono le,h.offers.mono le long,
    ⟨j,p,Nat.le_trans q le,hits_mono c le⟩,h.small.mono le⟩

theorem Admits.mono (h : Admits T w interval) (le : w ≤ t)
    (long : ∀ n, interval n ≤ larger n) : Admits T t larger := by
  obtain ⟨a,S,Y,d,b⟩ := h
  exact ⟨a,S,Y,d,b.mono le long⟩

def cost (u v) := budget 384 u (ClassicalReader.exponent 384 u) (ReadingInterval.exponent u v)

def exponent (u v) := 768 + ClassicalPowers.exponent 384 u + cost u v

theorem exp_large (u v) : 768 ≤ exponent u v :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem allowance (hq : 2 ≤ q) (le : c ≤ exponent u v) : q^(c*r) ≤ q^(exponent u v*r) :=
  below hq le (Nat.le_refl _)

end

section
open SWP.ClassicalSampling (Hits)
open SWP.Pairing (Mat Same Vec)
open SWP.ClassicalReader (Model extend)
open SWP.Restriction (Irreducible HasEigen)
variable {Y : Fin a → Fin m → Prop} {R E : Type} [Field R] [Field E] {φ : R → E}
  {label : R → Fin q} {X : Fin n → Mat R r} {J : Candidates.Tests R r}
  {B : Fin b → BlockReader.Block R r} {order : List (Fin b)}

/-! ## One cost for the reader, mixed identities, powers, subgroups and sampling -/

theorem one_span (q r u v : Nat) : Cap q r (ReadingInterval.exponent u v) (span q r u v 1) := by
  unfold Cap span
  rw [Nat.one_mul,← Nat.pow_mul,Nat.mul_comm r]

theorem combine [DecidableEq R] [DecidableEq E] [dec : ∀ i, DecidablePred (Y i)]
    (M : Model G H π T ρ X J S q) (basis : BlockReader.Basis G X B order)
    (alpha : SimultaneousLinear.Alphabet R q label) (onto : ∀ i, ∃ z, label z = i)
    (ext : SimultaneousLinear.Embedding φ) (abs : Irreducible (extend φ X) (fun g => π g = H.one))
    (split : ∀ A : Mat E r, HasEigen A) (ore : Mixed.Ore T)
    (cls : SimultaneousLinear.ClassWidth u) (hr : 0 < r) (labels : Cap q r 384 a)
    (list : Alphabet T S p) (inv : Invariant T S) (pp : 2 ≤ p) (pq : p ≤ q)
    (offers : Offers T S Y (q^(768*r)) (span q r u v))
    (sample : 0 < k ∧ k ≤ q^(2*r) ∧ Hits T S k (q^(396*r)))
    (small : SmallInvolution T (q^(384*r))) :
    ProbeData T S Y (q^(exponent u v*r)) (span q r u v) := by
  have hq := alpha.two
  obtain ⟨z,len,read⟩ := ClassicalReader.classical_reader (c:=384)
    M basis alpha onto ext abs split ore cls hr labels
  have src : Integer.Source T S z :=
    ⟨M.simple,list.distinct,fun g i => M.stable i g,read⟩
  have pw := ClassicalPowers.spell (v:=u) hq hr src labels len
  have move := prescribe offers.contains (fun i => offers.moves i 1)
  have mixed := data list M.simple pp pq hr (M.order_bound alpha) cls labels read
    (w:=ClassicalReader.exponent 384 u) len move (one_span q r u v)
  have bounds (c) (le : c ≤ 768) : q^(c*r) ≤ q^(exponent u v*r) :=
    allowance hq (Nat.le_trans le (exp_large u v))
  have l : ClassicalPowers.exponent 384 u ≤ exponent u v :=
    Nat.le_trans (Nat.le_add_left _ 768) (Nat.le_add_right _ _)
  have f : cost u v ≤ exponent u v := Nat.le_add_left _ _
  exact ⟨inv,⟨_,allowance hq f,mixed⟩,pw.mono (allowance hq l),
    offers.mono (bounds 768 (by decide)) (fun _ => Nat.le_refl _),
    ⟨k,sample.1,Nat.le_trans sample.2.1 (bounds 2 (by decide)),
      hits_mono sample.2.2 (bounds 396 (by decide))⟩,small.mono (bounds 384 (by decide))⟩

end

section
open SWP.Pairing (Vec Mat)
open SWP.SimultaneousLinear (numeral)
open SWP.Rank (mv diff mv_diff mv_congr mv_sub)
variable {R : Type} [Field R] {X : Fin n → Mat R r}

/-! ## Vanishing of the intermediate binomial coefficients in the prime field -/

def Characteristic (R : Type) [Field R] (p : Nat) :=
  numeral R p = 0 ∧ ∀ i, 0 < i → i < p → numeral R i ≠ 0

def coeff (R : Type) [Field R] : Nat → Nat → R
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, i+1 => coeff R n i + coeff R n (i+1)

theorem pascal (R : Type) [Field R] (n i) :
    coeff R (n+1) (i+1) = coeff R n i + coeff R n (i+1) := by rw [coeff]

theorem constant (R : Type) [Field R] (n) : coeff R n 0 = 1 := by rw [coeff]

theorem numeral_succ (R : Type) [Field R] (n) : numeral R (n+1) = numeral R n + 1 := rfl

theorem past (R : Type) [Field R] (n) : coeff R n (n+1) = 0 := by
  suffices ∀ i, n < i → coeff R n i = 0 from this _ (Nat.lt_succ_self _)
  induction n with
  | zero =>
    intro i h
    cases i with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ i => rfl
  | succ n ih =>
    intro i h
    cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ i =>
      rw [coeff,ih i (Nat.lt_of_succ_lt_succ h),ih _ (Nat.lt_of_succ_lt h),add_zero]

theorem diagonal (R : Type) [Field R] (n) : coeff R n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coeff,ih,past,add_zero]

theorem times_index (R : Type) [Field R] (n i) :
    numeral R (i+1) * coeff R (n+1) (i+1) = numeral R (n+1) * coeff R n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [diagonal,diagonal]
    | succ i => rw [coeff,coeff,coeff,coeff,zero_add,mul_zero,mul_zero]
  | succ n ih =>
    cases i with
    | zero =>
      have u : numeral R 1 = 1 := zero_add _
      rw [u,one_mul,pascal,constant,← one_mul (coeff R (n+1) 1),← u,ih,constant,
        mul_one,numeral_succ R (n+1),u,mul_one,add_comm]
    | succ i =>
      rw [pascal R (n+1),mul_add,ih (i+1),numeral_succ R (i+1),add_mul,one_mul,ih i,
        numeral_succ R (n+1),add_mul,one_mul,add_comm _ (coeff R (n+1) (i+1)),
        add_assoc,← mul_add,← pascal,add_comm]

theorem middle (ch : Characteristic R p) (i) (lo : 0 < i) (hi : i < p) :
    coeff R p i = 0 := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ p =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ lo).elim
    | succ i =>
      apply mul_left_cancel₀ (ch.2 _ lo hi)
      rw [times_index,ch.1,zero_mul,mul_zero]

/-! ## Finite binomial sums evaluated on iterated matrix differences -/

def partialSum (f : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => partialSum f k + f k

theorem sum_last (f : Nat → R) (k) :
    partialSum f (k+1) = partialSum f k + f k := rfl

theorem sum_eq {f g : Nat → R} (eq : ∀ i, i < k → f i = g i) :
    partialSum f k = partialSum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_last,sum_last g,eq k (Nat.lt_succ_self _),ih (fun i h => eq i (Nat.lt_succ_of_lt h))]

theorem sum_front (f : Nat → R) (k) :
    partialSum f (k+1) = f 0 + partialSum (fun i => f (i+1)) k := by
  induction k with
  | zero => rw [partialSum,partialSum,partialSum,zero_add,add_zero]
  | succ k ih =>
    rw [partialSum,ih,sum_last (fun i => f (i+1)),add_assoc]

theorem sum_plus (f g : Nat → R) (k) :
    partialSum (fun i => f i + g i) k = partialSum f k + partialSum g k := by
  induction k with
  | zero => exact (add_zero _).symm
  | succ k ih =>
    rw [partialSum,ih,sum_last f,sum_last g,add_assoc,add_assoc,
      ← add_assoc (partialSum g k),add_comm (partialSum g k) (f k),add_assoc]

def differences (A : Mat R r) (v : Vec R r) : Nat → Vec R r
  | 0 => v
  | k+1 => differences A (mv (diff A) v) k

def term (A : Mat R r) (v : Vec R r) (j : Fin r) (n i : Nat) :=
  coeff R n i * differences A v i j

theorem leading (A : Mat R r) (v : Vec R r) (j : Fin r) (n) :
    term A v j n 0 = v j := by rw [term,constant,one_mul,differences]

theorem trailing (A : Mat R r) (v : Vec R r) (j : Fin r) (n) :
    term A v j n (n+1) = 0 := by rw [term,past,zero_mul]

theorem term_step (A : Mat R r) (v : Vec R r) (j : Fin r) (n i) :
    term A v j (n+1) (i+1) =
      term A v j n (i+1) + term A (mv (diff A) v) j n i := by
  unfold term
  rw [pascal,differences,add_mul,add_comm]

theorem expansion_step (A : Mat R r) (v : Vec R r) (j : Fin r) (n) :
    partialSum (term A v j (n+1)) (n+1+1) =
      partialSum (term A v j n) (n+1) +
      partialSum (term A (mv (diff A) v) j n) (n+1) := by
  rw [sum_front,leading,sum_eq (g:=fun i =>
      term A v j n (i+1) + term A (mv (diff A) v) j n i)
    (fun i _ => term_step A v j n i),sum_plus,← add_assoc,← leading A v j n,
    ← sum_front,partialSum,trailing,add_zero]

/-! ## Matrix elements killed by the characteristic are unipotent -/

theorem expansion (rep : BlockReader.Rep G X) (x) (v : Vec R r) (j : Fin r) (k) :
    mv (X (gp G x k)) v j = partialSum (term (X x) v j k) (k+1) := by
  induction k generalizing v with
  | zero =>
    rw [gp,rep.act_one v j,partialSum,partialSum,zero_add,leading]
  | succ k ih =>
    have e : ∀ i, mv (diff (X x)) v i = Rank.sub (mv (X x) v) v i := mv_diff _ _
    rw [gp,rep.product _ _ _ j,expansion_step,← ih,← ih,mv_congr _ e j,mv_sub,
      add_comm _ (-_),← add_assoc,add_neg_cancel,zero_add]

theorem interior_sum (A : Mat R r) (v : Vec R r) (j : Fin r) (ch : Characteristic R p)
    (pos : 0 < k) (le : k ≤ p) : partialSum (term A v j p) k = v j := by
  induction k with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ k ih =>
    cases k with
    | zero => rw [partialSum,partialSum,leading,zero_add]
    | succ k =>
      rw [sum_last,ih (Nat.succ_pos _) (Nat.le_of_succ_le le),term,
        middle ch _ (Nat.succ_pos _) le,zero_mul,add_zero]

theorem dies (A : Mat R r) (v : Vec R r) (d) (h : ∀ j, differences A v d j = 0) :
    Candidates.Dies A d v := by
  induction d generalizing v with
  | zero => exact h
  | succ d ih => exact ih _ h

theorem unipotent (rep : BlockReader.Rep G X) (ch : Characteristic R p)
    (pos : 0 < p) (period : gp G x p = G.one) : Candidates.Unipotent (X x) := by
  refine ⟨p,fun v => dies (X x) v p ?_⟩
  intro j
  have e := expansion rep x v j p
  rw [period,rep.act_one _ j,sum_last,interior_sum _ _ _ ch pos (Nat.le_refl _),
    term,diagonal,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

end

section
open SWP.Pairing (Vec Mat Same Ambient prime Kind Special move)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered)
variable {Y : Fin b → Fin m → Prop}
variable {E : Type} [Field E] {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}
open SWP.ClassicalSampling (Supported Probes Complement)
variable {ι : Fin l → Fin n} {X : Fin n → Mat R r} {A₀ D₀ : Fin 128 → Vec R r}
  {J : Candidates.Tests R r}

/-! ## Lifting every automorphic probe through its offered copy -/

/-- The same subgroup of matrices can be indexed in the ambient general
linear group F and the classical isometry group G. -/
structure Inclusion (F : FinGroup l) (L : Fin l → Prop) (τ : Fin l → Fin m)
    (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d) (ρ : Fin n → Fin m)
    (ι : Fin l → Fin n) : Prop where
  hom : Section.Hom F L G ι
  ker : ∀ x, L x → π (ι x) = H.one
  same : ∀ x, L x → ρ (ι x) = τ x

theorem Inclusion.period (I : Inclusion F L τ G H π ρ ι)
    (group : FiniteSubgroup F L) (hx : L g) (per : gp F g p = F.one) :
    gp G (ι g) p = G.one :=
  (ClassicalSampling.power_map group I.hom hx p).symm.trans
    ((congrArg ι per).trans (I.hom.one group))

theorem Supply.lift [DecidableEq R] (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (off : IsOffered A T τ Δ D) {z : Fin m} (hz : D z) (per : gp T z p = T.one) :
    ∃ x, L x ∧ τ x = z ∧ gp F x p = F.one := by
  obtain ⟨g,h⟩ := Offered.classical_lift P.proj P.rank P.full P.det P.rest P.law P.chain P.cmp off
  obtain ⟨x,b,e⟩ := (h.onto z).mpr hz
  have k := h.inside x b
  have hom : Section.Hom F L T τ := P.proj.ep.mul
  refine ⟨x,k,e,h.injective _ _ (gp_mem h.group b p) h.group.1 ?_⟩
  rw [ClassicalSampling.power_map P.proj.group hom k p,e,per,hom.one P.proj.group]

theorem Supply.unipotent_lifts [DecidableEq R]
    (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (I : Inclusion F L τ G H π ρ ι) (rep : BlockReader.Rep G X)
    (xs : Listing A T τ S) (list : Alphabet T S p)
    (ch : Characteristic R p) (pos : 0 < p) :
    ∀ i, ∃ g, π g = H.one ∧ ρ g = S i ∧ Candidates.Unipotent (X g) := by
  intro i
  obtain ⟨g,θ,a,b,e⟩ := xs.src i
  let D := Image θ (Image τ (Special A Pairing.Prime Δ))
  have off : IsOffered A T τ Δ D := ⟨θ,b,fun _ => Iff.rfl⟩
  have mem : D (S i) := ⟨_,⟨g,a.copy.special (prime R) P.det,rfl⟩,e⟩
  obtain ⟨x,h,k,per⟩ := P.lift off mem (list.period i)
  exact ⟨ι x,I.ker _ h,(I.same _ h).trans k,
    unipotent rep ch pos (I.period P.proj.group h per)⟩

theorem Supply.probes [DecidableEq R] (P : Supply A L T τ Δ σ kind form Z φ label u v)
    (I : Inclusion F L τ G H π ρ ι) (xs : Listing A T τ S)
    (support : ∀ g, Atom A g → Supported X A₀ D₀ (ι g)) (ch : Characteristic R p) :
    Probes G X (fun g => π g = H.one) T ρ S p A₀ D₀ := by
  intro i
  obtain ⟨g,θ,a,b,e⟩ := xs.src i
  have h := P.inside _ a.copy
  exact ⟨ι g,θ,I.ker _ h,I.period P.proj.group h (a.period ch.1),support g a,b,
    (congrArg θ (I.same g h)).trans e⟩

end

section
open SWP.Pairing (Vec Mat Same Ambient Prime prime Kind Special move)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered)
variable {Y : Fin b → Fin m → Prop}
variable {E : Type} [Field E] {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}
open SWP.ClassicalSampling (Supported Probes Complement)
variable {ι : Fin l → Fin n} {X : Fin n → Mat R r} {A₀ D₀ : Fin 128 → Vec R r}
  {J : Candidates.Tests R r}

/-! ## The projective matrix presentation, independently of the list -/

structure Presentation (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d)
    (T : FinGroup m) (ρ : Fin n → Fin m) (X : Fin n → Mat R r)
    (J : Candidates.Tests R r) (q : Nat) : Prop where
  group : ClassicalReader.Quotient G H π T ρ X q
  simple : SimpleQuotients.NonabelianSimple T
  surj : ∀ x, ∃ g, π g = H.one ∧ ρ g = x
  center : ∀ z, π z = H.one → ρ z = T.one → Restriction.IsScalar (X z)
  member : ∀ z, π z = H.one → Candidates.Member J (X z)
  full : ∀ A C, Candidates.Member J A → MatrixReader.Inverse A C →
    ∃ g, MatrixReader.Same (X g) A ∧ MatrixReader.Same (X (G.inv g)) C

theorem Presentation.model [DecidableEq R] (M : Presentation G H π T ρ X J q)
    (P : Supply A L T τ Δ σ kind form Z φ label u v) (I : Inclusion F L τ G H π ρ ι)
    (xs : Listing A T τ S) (list : Alphabet T S p) (ch : Characteristic R p) (pos : 0 < p) :
    ClassicalReader.Model G H π T ρ X J S q :=
  ⟨M.group,M.simple,M.surj,M.center,M.member,M.full,list.contains,list.normal,
    P.unipotent_lifts I M.group.rep xs list ch pos⟩

end

section
open SWP.Pairing (Vec Mat Same Ambient Prime prime Kind Special move)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.SimpleQuotients (Image)
open SWP.Offered (IsOffered)
variable {Y : Fin b → Fin m → Prop}
variable {E : Type} [Field E] {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}
open SWP.ClassicalSampling (Supported Complement)
open SWP.Restriction (Irreducible HasEigen)
variable {ι : Fin l → Fin n} {X : Fin n → Mat R (128+e)} {A₀ D₀ : Fin 128 → Vec R (128+e)}
  {J : Candidates.Tests R (128+e)} {B : Fin t → BlockReader.Block R (128+e)} {order : List (Fin t)}

/-! ## Classical probe bounds under the form and representation hypotheses -/

/-- Proposition 6.19 for the given classical presentations. The probe
list, offered subgroups, signed reader, uniform power words, sampling
power and small involution are conclusions. The two cyclic blocks
are specified before taking the index power. -/
theorem classical_bounds [DecidableEq R] [DecidableEq E]
    (P : Supply A L T τ Δ σ kind form Z φ label u v) (M : Presentation G H π T ρ X J q)
    (I : Inclusion F L τ G H π ρ ι) (basis : BlockReader.Basis G X B order)
    (onto : ∀ i, ∃ z, label z = i)
    (abs : Irreducible (ClassicalReader.extend φ X) (fun g => π g = H.one))
    (split : ∀ A : Mat E (128+e), HasEigen A) (ore : Mixed.Ore T)
    (C : Complement G X A₀ D₀ s q h)
    (support : ∀ g, Atom A g → Supported X A₀ D₀ (ι g))
    (ch : Characteristic R p) (pp : 2 ≤ p) (pq : p ∣ q) (le : p ≤ q) :
    Admits T (q^(exponent u v * (128+e))) (span q (128+e) u v) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) pp
  obtain ⟨inst⟩ := atom_dec P.input.alpha pos ch.1 P.full
  obtain ⟨a,S,xs⟩ := enumerate A T τ
  obtain ⟨sp⟩ := special_dec P.full P.det
  obtain ⟨b,Y,⟨dec⟩,c⟩ := copies A T τ Δ
  obtain ⟨labels,small,f,offers⟩ := P.select M.simple xs c
  have list := xs.alphabet P.full P.pos P.proj (fun _ g => P.inside _ g.copy) ch.1
  have model := M.model P I xs list ch pos
  have targets := P.probes I xs support ch
  have sample := ClassicalSampling.sampling C M.group P.input.alpha M.surj targets pp pq le
  have hr := Nat.lt_of_lt_of_le (by decide : 0 < 160) P.rank
  exact ⟨a,S,fun i => Y (f i),fun i => dec (f i),
    combine model basis P.input.alpha onto P.input.field abs split ore P.input.width hr labels
      list xs.invariant pp le offers sample small⟩

end

end SWP.ClassicalData
