import SWP.S06FactorActions.Models.ClassicalSamplingHit

/-! # The subgroup fixing the support columns and dual rows -/

namespace SWP.ClassicalSampling
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.AltSample (Hit)
open SWP.Outer (Auto)
open SWP.Section (card_inj)
variable {a b c d e f h m n p q r u v w : Nat} {G : FinGroup n} {T : FinGroup m} {H : FinGroup d}
  {π : Fin n → Fin d} {ρ : Fin n → Fin m} {θ : Fin m → Fin m} {S : Fin a → Fin m}
  {K B : Fin n → Prop} {x y s z : Fin n}
open SWP.Pairing (Vec Mat unit)
open SWP.Rank (mv tr mv_congr mv_unit mv_zeros)
open SWP.Coefficients (EqV)
open SWP.BlockReader (Rep)
open SWP.SimultaneousLinear (Alphabet record read_record pack unpack)
variable {R : Type} [Field R] {X : Fin n → Mat R r} {label : R → Fin q} {A : Fin a → Vec R r}
  {V U : Vec R r}

section
open SWP.BlockReader (row)
variable {D : Fin a → Vec R r}

def Fixes (G : FinGroup n) (X : Fin n → Mat R r) (A D : Fin a → Vec R r) (x : Fin n) :=
  (∀ i, EqV (mv (X x) (A i)) (A i)) ∧ (∀ i, EqV (row G X x (D i)) (D i))

def Frame (G : FinGroup n) (X : Fin n → Mat R r) (K : Fin n → Prop)
    (A D : Fin a → Vec R r) (x : Fin n) :=
  K x ∧ Fixes G X A D x

instance frameDec [DecidableEq R] [DecidablePred K] (G : FinGroup n) (X : Fin n → Mat R r)
    (A D : Fin a → Vec R r) : DecidablePred (Frame G X K A D) := by
  intro x
  unfold Frame Fixes EqV
  infer_instance

theorem back (rep : Rep G X) (x v) :
    EqV (row G X (G.inv x) (row G X x v)) v := by
  apply (rep.dual _ _ _).symm.trans
  rw [G.inv_mul]
  exact rep.row_one _

theorem frame_group (rep : Rep G X) (grp : FiniteSubgroup G K) (A D : Fin a → Vec R r) :
    FiniteSubgroup G (Frame G X K A D) := by
  refine ⟨⟨grp.1,fun _ => rep.act_one _,fun _ => rep.row_one _⟩,?_,?_⟩
  · rintro x y ⟨hx,a,b⟩ ⟨hy,c,d⟩
    refine ⟨grp.2.1 _ _ hx hy,?_,?_⟩
    · intro i
      exact (rep.product _ _ _).trans (EqV.trans (mv_congr _ (c i)) (a i))
    intro i
    exact (rep.dual _ _ _).trans (EqV.trans (mv_congr _ (d i)) (b i))
  rintro x ⟨hx,a,b⟩
  refine ⟨grp.2.2 _ hx,?_,?_⟩
  · intro i
    exact EqV.trans (mv_congr _ (a i).symm) (rep.inverse _ _)
  intro i
  exact EqV.trans (mv_congr _ (b i).symm) (back rep _ _)

end

section
open SWP.BlockReader (row)
variable {D : Fin a → Vec R r}
variable [DecidablePred K]

/-! ## Bounding the support index by the names of its two frames -/

theorem index [DecidablePred B] (G : FinGroup n) (code : Fin n → Fin d)
    (same : ∀ x y, K x → K y → code x = code y → B (G.mul (G.inv x) y)) :
    coreCard K ≤ d*coreCard B := by
  have small (i) : coreCard (fiber K code i) ≤ coreCard B := by
    rcases casesOf (fiber K code i) with ⟨x,hx,e⟩|none
    · apply card_inj (G.mul (G.inv x))
      · exact fun y h => same _ _ hx h.1 (e.trans h.2.symm)
      exact fun _ _ _ _ e => cancel_left G e
    rw [card_zero none]
    exact Nat.zero_le _
  have e := Probability.sumFin_mono small
  rw [fiber_count,Probability.sumFin_const] at e
  exact e

def code (G : FinGroup n) (X : Fin n → Mat R r) (A D : Fin a → Vec R r)
    (label : R → Fin q) (x : Fin n) :=
  pack (record label (fun i => mv (X x) (A i))) (record label (fun i => row G X x (D i)))

theorem frame_index [DecidableEq R] (rep : Rep G X) (alpha : Alphabet R q label)
    (grp : FiniteSubgroup G K) (A D : Fin a → Vec R r) :
    coreCard K ≤ q^((a+a)*r)*coreCard (Frame G X K A D) := by
  have e : (q^r)^a*(q^r)^a = q^((a+a)*r) := by
    rw [← Nat.pow_add,← Nat.pow_mul,Nat.mul_comm]
  rw [← e]
  apply index G (code G X A D label)
  intro x y hx hy h
  obtain ⟨c,d⟩ := unpack h
  refine ⟨grp.2.1 _ _ (grp.2.2 _ hx) hy,?_,?_⟩
  · intro i
    exact (rep.product _ _ _).trans (EqV.trans
      (mv_congr _ (read_record alpha c.symm i)) (rep.inverse _ _))
  intro i
  exact (rep.dual _ _ _).trans (EqV.trans
    (mv_congr _ (read_record alpha d.symm i)) (back rep _ _))

end

section
open SWP.BlockReader (row)
variable {D : Fin a → Vec R r}
open SWP.Coefficients (act sum mv_sum)

/-! ## Matrices supported on a frame commute with its pointwise stabilizer -/

/-- The element differs from the identity only through these support
columns and coordinate functionals. -/
def Supported (X : Fin n → Mat R r) (A D : Fin a → Vec R r) (z : Fin n) :=
  ∃ M : Mat R a, ∀ u, EqV (mv (X z) u) (act (tr A) D M u)

theorem columns (f : Fixes G X A D x) (v) :
    EqV (mv (X x) (mv (tr A) v)) (mv (tr A) v) := by
  intro i
  rw [← Rank.mv_mm]
  apply Pairing.dot_congr _ (EqV.refl _)
  intro j
  exact f.1 j i

theorem rows (rep : Rep G X) (f : Fixes G X A D x) (v) :
    EqV (mv D (mv (X x) v)) (mv D v) := by
  intro i
  exact (Pairing.dot_congr (f.2 i).symm (EqV.refl _)).trans (rep.invariant x _ _)

theorem support_commute (rep : Rep G X) (f : Fixes G X A D x)
    (u : Supported X A D z) : G.mul x z = G.mul z x := by
  obtain ⟨M,P⟩ := u
  have h (v) : EqV (mv (X (G.mul x z)) v) (mv (X (G.mul z x)) v) := by
    apply (rep.product _ _ _).trans
    apply EqV.trans (mv_congr _ (P v))
    apply EqV.trans _ (rep.product _ _ _).symm
    apply EqV.trans _ (P _).symm
    intro i
    rw [act,act,mv_sum _ _ _ i,sum,sum,columns f _ i,
      mv_congr _ (mv_congr M (rows rep f v))]
  apply rep.faith
  intro i j
  exact (mv_unit _ j i).symm.trans ((h (unit j) i).trans (mv_unit _ j i))

end

section
variable {A₀ D₀ : Fin 128 → Vec R r}

/-! ## Complementary cycles and the uniform lower bound for a supported probe -/

/-- The group element s is the unpowered complementary action. The
hypotheses here refer to the two original cycles, before passage to K. -/
structure Complement (G : FinGroup n) (X : Fin n → Mat R r) (A D : Fin 128 → Vec R r)
    (s : Fin n) (q h : Nat) : Prop where
  period : gp G s (q^h-1) = G.one
  fixes : Fixes G X A D s
  dim : r ≤ h+h+130
  fit : h ≤ r
  pos : 0 < h
  cycles : ∃ L M : Fin (q^h) → Vec R r, ∃ V U, Direct L M ∧
    Cycle G X s V L ∧ Cycle G X s U M

variable [DecidableEq R] [DecidablePred K]

theorem Complement.mass (C : Complement G X A₀ D₀ s q h) (rep : Rep G X)
    (alpha : Alphabet R q label) (grp : FiniteSubgroup G K) (pos : 0 < d)
    (idx : d ≤ 4*(q+1)) :
    coreCard K ≤ q^(396*r)*coreCard (Orbit (conjAction G) (Frame G X K A₀ D₀) (gp G s d)) := by
  obtain ⟨L,M,V,U,dir,p,q'⟩ := C.cycles
  have e : Central G (Stab (conjAction G) (Frame G X K A₀ D₀) (gp G s d)) (gp G s d) :=
    fun x hx => (commuting G _ _).mp hx.2
  have z := centralizer rep alpha e pos idx C.dim dir p q'
  have b := ClassicalSampling.mass (frame_group rep grp A₀ D₀) (frame_index rep alpha grp A₀ D₀) z
  rw [← Nat.pow_add,← Nat.add_mul] at b
  exact b

theorem Complement.hit (C : Complement G X A₀ D₀ s q h) (rep : Rep G X)
    (alpha : Alphabet R q label) (grp : FiniteSubgroup G K) (onto : Onto G K T ρ)
    (pos : 0 < d) (idx : d ≤ 4*(q+1)) (mem : K (gp G s d))
    (pp : 2 ≤ p) (pq : p ∣ q) (hz : K z) (ord : gp G z p = G.one)
    (sup : Supported X A₀ D₀ z) :
    m ≤ q^(396*r)*coreCard (Hit T (exponent p q h) (ρ z)) :=
  sample grp onto (fun _ hx => hx.1) mem (C.mass rep alpha grp pos idx)
    C.period hz (preserves pp pq alpha.two C.pos ord)
    (support_commute rep C.fixes sup).symm (fun _ hx => support_commute rep hx.2 sup)

end

section
variable {A₀ D₀ : Fin 128 → Vec R r}

/-! ## A common positive sampling power for all classical probes, including the identity -/

theorem supported_one (rep : Rep G X) (A D : Fin a → Vec R r) :
    Supported X A D G.one := by
  refine ⟨MatrixReader.zero R a,?_⟩
  intro v
  apply (rep.act_one v).trans
  intro i
  have e := mv_congr (tr A) (MatrixReader.mv_zero (mv D v)) i
  rw [Coefficients.act,Coefficients.sum,e,mv_zeros,add_zero]

def Probes (G : FinGroup n) (X : Fin n → Mat R r) (K : Fin n → Prop)
    (T : FinGroup m) (ρ : Fin n → Fin m) (S : Fin a → Fin m) (p : Nat)
    (A D : Fin 128 → Vec R r) :=
  ∀ i, ∃ z θ, K z ∧ gp G z p = G.one ∧ Supported X A D z ∧ Auto T θ ∧ θ (ρ z) = S i

def Hits (T : FinGroup m) (S : Fin a → Fin m) (j w : Nat) :=
  m ≤ w*coreCard (Hit T j T.one) ∧ ∀ i, m ≤ w*coreCard (Hit T j (S i))

variable [DecidableEq R]

/-- The finite sampling part of 6.19. An upper bound on the index and
a pair of original cyclic blocks suffice. Probability is expressed by
cross multiplication, with the same exponent for every target. -/
theorem sampling (C : Complement G X A₀ D₀ s q h)
    (D : ClassicalReader.Quotient G H π T ρ X q) (alpha : Alphabet R q label)
    (surj : ∀ y, ∃ g, π g = H.one ∧ ρ g = y)
    (targets : Probes G X (fun g => π g = H.one) T ρ S p A₀ D₀)
    (pp : 2 ≤ p) (pq : p ∣ q) (le : p ≤ q) :
    0 < exponent p q h ∧ exponent p q h ≤ q^(2*r) ∧
      Hits T S (exponent p q h) (q^(396*r)) := by
  have power := size pp le C.pos C.fit
  have K : FiniteSubgroup G (fun g => π g = H.one) := D.epi.ker.1
  have ep : Onto G (fun g => π g = H.one) T ρ := ⟨D.hom,surj⟩
  have pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) H.one.isLt
  have good (z) := C.hit (z:=z) D.rep alpha K ep pos D.index (in_kernel D.epi s) pp pq
  refine ⟨power.1,power.2,?_,?_⟩
  · have e := good _ K.1 (Mixed.gp_unit _ _) (supported_one D.rep _ _)
    rwa [D.hom.one K] at e
  intro i
  obtain ⟨z,θ,hz,ord,u,f,e⟩ := targets i
  rw [← e]
  exact Nat.le_trans (good _ hz ord u) (Nat.mul_le_mul_left _ (auto_hit f _ _))

end

end SWP.ClassicalSampling
