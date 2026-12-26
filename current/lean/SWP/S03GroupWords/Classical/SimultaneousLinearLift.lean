import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S03GroupWords.Classical.Projective
import SWP.S03GroupWords.Schreier.Stabilizers

/-! # An exponential common multiple of all constituent dimensions -/

namespace SWP.SimultaneousLinear

section
open Valuation
variable {a k p r c : Nat}

/-- The digit at k creates a carry in a+a, so Kummer's formula counts
a factor of p in the central binomial coefficient. -/
theorem central_prime (hp : Periods.Prime p) (lo : a < p^(k+1)) (hi : p^(k+1) ≤ a+a) :
    0 < vp p ((a+a).choose a) := by
  have pr := prime_iff.mp hp
  rw [vp,Nat.multiplicity_eq_factorization pr,
    Nat.factorization_choose pr (Nat.le_add_right _ _)
      (show Nat.log p (a+a) < Nat.log p (a+a)+k+2 by omega)]
  apply Finset.card_pos.mpr
  refine ⟨k+1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  rwa [Nat.add_sub_cancel,Nat.mod_eq_of_lt lo]

def Multiple (r c : Nat) := 0 < c ∧ ∀ i, 0 < i → i ≤ r → i ∣ c

theorem twice (h : Multiple r c) : Multiple (r+r) (c * (r+r).choose r) := by
  have pc := Nat.mul_pos h.1 (Nat.choose_pos (Nat.le_add_right r r))
  refine ⟨pc,?_⟩
  intro i pi le
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p m pr hd
  have hp := prime_iff.mpr pr
  apply Nat.dvd_trans (Nat.pow_dvd_pow p (le_vp hp.1 pi hd))
  apply (Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one,pc⟩).pow_dvd_iff_le_multiplicity.mpr
  change vp p i ≤ vp p _
  have z := (vp_exact hp.1 pi).dvd
  have hi := Nat.le_trans (Nat.le_of_dvd pi z) le
  rw [vp_mul hp h.1 (Nat.choose_pos (Nat.le_add_right _ _))]
  by_cases fit : p^(vp p i) ≤ r
  · exact Nat.le_trans (le_vp hp.1 h.1 (h.2 _ (Nat.pow_pos hp.pos) fit)) (Nat.le_add_right _ _)
  have gt := Nat.lt_of_not_ge fit
  generalize eq : vp p i = k at gt hi ⊢
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have e := central_prime hp gt hi
    have fit : p^k ≤ r := by
      apply Nat.le_of_not_gt
      intro big
      rw [Nat.pow_succ] at hi
      have le := Nat.le_trans (Nat.mul_le_mul_left (p^k) hp.1) hi
      rw [Nat.mul_two] at le
      exact Nat.not_le_of_lt (Nat.add_lt_add big big) le
    exact Nat.add_le_add (le_vp hp.1 h.1 (h.2 _ (Nat.pow_pos hp.pos) fit)) e

theorem dyadic (k : Nat) : ∃ c, Multiple (2^k) c ∧ c ≤ 2^(2^k+2^k) := by
  induction k with
  | zero =>
    refine ⟨1,⟨by decide,?_⟩,by decide⟩
    intro i pi le
    rw [Nat.le_antisymm le pi]
    exact ⟨1,(Nat.mul_one _).symm⟩
  | succ k ih =>
    obtain ⟨c,h,le⟩ := ih
    rw [Nat.pow_succ 2 k,Nat.mul_two]
    refine ⟨_,twice h,?_⟩
    rw [Nat.pow_add]
    exact Nat.mul_le_mul le (Nat.choose_le_two_pow _ _)

/-- It suffices to take the product of central binomial coefficients
at dyadic scales. This proves the required common-multiple bound
without using an external prime-counting estimate. -/
theorem common (r : Nat) : ∃ c, Multiple r c ∧ c ≤ 2^(4*r) := by
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · exact ⟨1,⟨by decide,fun _ p h => (Nat.not_le_of_lt p h).elim⟩,by decide⟩
  let k := DyadicCalendar.ceilLog r
  have le := (DyadicCalendar.ceilLog_spec r).1
  have hi : 2^k ≤ r+r := by rw [← Nat.two_mul]; exact DyadicCalendar.ceilLog_upper pos
  obtain ⟨c,h,cap⟩ := dyadic k
  refine ⟨c,⟨h.1,fun i pi fit => h.2 i pi (Nat.le_trans fit le)⟩,Nat.le_trans cap ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  rw [show 4 = 2+2 from rfl,Nat.add_mul,Nat.two_mul]
  exact Nat.add_le_add hi hi

end

section
variable {a b c d e h i j k m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.Affine (gp gp_add gp_mul gp_mem)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A N K H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}

/-! ## Adjoining a generator to an abelian section -/

/-- All intermediate subgroups are normal when A/K is abelian. -/
structure AbelianOver (G : FinGroup n) (A K : Fin n → Prop) : Prop where
  top : FiniteSubgroup G A
  bot : FiniteSubgroup G K
  sub : ∀ x, K x → A x
  ab : ∀ x y, A x → A y → K (comm G x y)

theorem AbelianOver.normal (s : AbelianOver G A K) (grp : FiniteSubgroup G H)
    (lo : ∀ x, K x → H x) (hi : ∀ x, H x → A x) : NormalIn G A H := by
  refine ⟨grp,hi,?_⟩
  intro g hg x hx
  have p := grp.2.1 _ _ (lo _ (s.ab _ _ hg (hi _ hx))) hx
  rwa [SimpleQuotients.comm,G.mul_assoc,G.inv_mul,G.mul_one] at p

def Adjoin (G : FinGroup n) (H : Fin n → Prop) (x : Fin n) (e : Nat) (y) :=
  ∃ j : Fin e, ∃ u, H u ∧ G.mul u (gp G x j.val) = y

instance adjoinDec (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (x) (e) :
    DecidablePred (Adjoin G H x e) := by
  intro y
  let _ : DecidablePred (fun j : Fin e => ∃ u, H u ∧ G.mul u (gp G x j.val) = y) :=
    fun _ => existsDec _
  exact existsDec _

theorem Adjoin.any (grp : FiniteSubgroup G H) (he : 0 < e) (hp : H (gp G x e))
    (hy : H y) (k) : Adjoin G H x e (G.mul y (gp G x k)) := by
  obtain ⟨i,j,eq,lt⟩ := Affine.remainder he k
  rw [eq,gp_add,gp_mul,← G.mul_assoc]
  exact ⟨⟨j,lt⟩,_,grp.2.1 _ _ hy (gp_mem grp hp i),rfl⟩

theorem Adjoin.old (grp : FiniteSubgroup G H) (he : 0 < e) (hp : H (gp G x e))
    (hy : H y) : Adjoin G H x e y := by
  have a := Adjoin.any grp he hp hy 0
  rwa [gp,G.mul_one] at a

theorem Adjoin.fresh (grp : FiniteSubgroup G H) (he : 0 < e) (hp : H (gp G x e)) :
    Adjoin G H x e x := by
  have a := Adjoin.any grp he hp grp.1 1
  rwa [Affine.gp_one,G.one_mul] at a

theorem Adjoin.le (top : FiniteSubgroup G A) (hi : ∀ x, H x → A x) (hx : A x)
    (p : Adjoin G H x e y) : A y := by
  obtain ⟨j,z,hz,rfl⟩ := p
  exact top.2.1 _ _ (hi _ hz) (gp_mem top hx _)

theorem Adjoin.group (top : FiniteSubgroup G A) (norm : NormalIn G A H)
    (hx : A x) (he : 0 < e) (hp : H (gp G x e)) : FiniteSubgroup G (Adjoin G H x e) := by
  apply monoid (Adjoin.old norm.group he hp norm.group.1)
  rintro _ _ ⟨i,u,hu,rfl⟩ ⟨j,v,hv,rfl⟩
  have w := norm.group.2.1 _ _ hu (norm.stable _ (gp_mem top hx i.val) _ hv)
  have a := Adjoin.any norm.group he hp w (i.val+j.val)
  rwa [conjugate,gp_add,G.mul_assoc u,G.mul_assoc _ (G.inv _),← G.mul_assoc (G.inv _),
    G.inv_mul,G.one_mul,G.mul_assoc,← G.mul_assoc u] at a

/-! ## Short representatives in sections of bounded exponent -/

def Short (G : FinGroup n) (A K : Fin n → Prop) (P : Fin n → Nat → Prop) (u : Nat) :=
  ∀ H, FiniteSubgroup G H → (∀ x, K x → H x) → (∀ x, A x → P x u → H x) →
    ∀ x, A x → H x

def Test (P : Fin n → Nat → Prop) := ∀ u, DecidablePred (fun x => P x u)

def Cover (G : FinGroup n) (A H : Fin n → Prop) (P : Fin n → Nat → Prop) (u : Nat) :=
  ∀ x, A x → ∃ y, P y u ∧ H (G.mul x (G.inv y))

theorem power_cost (B : Budget G P) (hx : P x u) (j) : P (gp G x j) (j*u) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact B.one
  | succ j ih => rw [Nat.succ_mul]; exact B.mul ih hx

theorem enough [DecidablePred H] (grp : FiniteSubgroup G H) (low : n ≤ 2^k) :
    n < 2^(k+1)*coreCard H := by
  have pos := card_pos (P:=H) grp.1
  have lt : 2^k < 2^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt low lt)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ pos))

theorem grow [DecidablePred A] [DecidablePred H] (B : Budget G P) (test : Test P)
    (s : AbelianOver G A K) (short : Short G A K P u)
    (he : 0 < e) (power : ∀ x, A x → K (gp G x e))
    (grp : FiniteSubgroup G H) (lo : ∀ x, K x → H x) (hi : ∀ x, H x → A x)
    (room : n < 2^k*coreCard H) : Cover G A H P (k*(e*u)) := by
  induction k generalizing H with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at room
    have h := card_mono (P:=H) (Q:=Whole) (fun _ _ => trivial)
    rw [card_full (P:=Whole) (fun _ => trivial)] at h
    exact (Nat.not_le_of_lt room h).elim
  | succ k ih =>
    let _ : DecidablePred (fun x => P x u) := test u
    rcases casesOf (fun x => A x ∧ P x u ∧ ¬H x) with ⟨x,hx,px,no⟩|all
    · have pow := lo _ (power x hx)
      have old : ∀ y, H y → Adjoin G H x e y := fun _ h => Adjoin.old grp he pow h
      have add := Adjoin.group s.top (s.normal grp lo hi) hx he pow
      have twice := strictSubgroup_half_card _ _ _ add grp old _ (Adjoin.fresh grp he pow) no
      rw [Nat.pow_succ,Nat.mul_assoc] at room
      have rep := ih add (fun _ a => old _ (lo _ a)) (fun _ a => Adjoin.le s.top hi hx a)
        (Nat.lt_of_lt_of_le room (Nat.mul_le_mul_left _ twice))
      intro y hy
      obtain ⟨z,pz,i,h,ph,eq⟩ := rep y hy
      refine ⟨G.mul (gp G x i.val) z,?_,?_⟩
      · rw [Nat.succ_mul,Nat.add_comm]
        exact B.mul (B.up (power_cost B px _) (Nat.mul_le_mul_right u (Nat.le_of_lt i.isLt))) pz
      rw [inv_mul_rev,← G.mul_assoc,← eq,G.mul_assoc,G.mul_inv,G.mul_one]
      exact ph
    have h := short H grp lo (fun x hx p => Decidable.byContradiction
      (fun q => all x ⟨hx,p,q⟩))
    intro x hx
    exact ⟨_,B.up B.one (Nat.zero_le _),by rw [inv_one,G.mul_one]; exact h x hx⟩

theorem abelian [DecidablePred A] [DecidablePred K] (B : Budget G P) (test : Test P)
    (s : AbelianOver G A K) (short : Short G A K P u) (low : n ≤ 2^k)
    (he : 0 < e) (power : ∀ x, A x → K (gp G x e)) : Cover G A K P ((k+1)*(e*u)) :=
  grow B test s short he power s.bot (fun _ h => h) s.sub (enough s.bot low)

end

section
variable {a b c d e h i j k m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.Affine (gp gp_add gp_mul gp_mem)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A N K H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}

/-! ## One step of the lower central series -/

def Letter (G : FinGroup n) (A N : Fin n → Prop) (z) :=
  ∃ x, A x ∧ ∃ y, N y ∧ comm G x y = z

variable [DecidablePred A] [DecidablePred N]

instance letterDec (G : FinGroup n) (A N : Fin n → Prop) [DecidablePred A] [DecidablePred N] :
    DecidablePred (Letter G A N) := by
  intro z
  let _ : DecidablePred (fun x => ∃ y, N y ∧ comm G x y = z) := fun _ => existsDec _
  exact existsDec _

def step (G : FinGroup n) (A N : Fin n → Prop) [DecidablePred A] [DecidablePred N] (z) :=
  if Letter G A N z then z else G.one

abbrev Lower (G : FinGroup n) (A N : Fin n → Prop) [DecidablePred A] [DecidablePred N] :=
  Powers.Span G (step G A N)

theorem lower_subgroup (G : FinGroup n) (A N : Fin n → Prop) [DecidablePred A] [DecidablePred N] :
    FiniteSubgroup G (Lower G A N) := Powers.span_subgroup _ _

theorem bracket (hx : A x) (hy : N y) : Lower G A N (comm G x y) := by
  have p := Powers.in_span G (step G A N) (comm G x y)
  have h : Letter G A N (comm G x y) := ⟨x,hx,y,hy,rfl⟩
  have e : step G A N (comm G x y) = comm G x y := ite_eq_left h
  rwa [e] at p

theorem lower_le (h : FiniteSubgroup G H) (inc : ∀ x y, A x → N y → H (comm G x y)) :
    ∀ z, Lower G A N z → H z := by
  have letters (z) : H (step G A N z) := by
    unfold step
    by_cases p : Letter G A N z
    · rw [ite_eq_left p]
      obtain ⟨x,hx,y,hy,rfl⟩ := p
      exact inc x y hx hy
    rw [ite_eq_right p]
    exact h.1
  rintro _ ⟨w,rfl⟩
  exact Powers.word_in h letters w

theorem lower_inside (h : NormalIn G N A) : ∀ z, Lower G A N z → A z := by
  apply lower_le h.group
  intro x y hx hy
  rw [SimpleQuotients.comm_alt]
  exact h.group.2.1 _ _ hx (h.stable _ hy _ (h.group.2.2 _ hx))

omit [DecidablePred A] [DecidablePred N] in
theorem conj_comm (G : FinGroup n) (g x y) :
    conjugate G g (comm G x y) = comm G (conjugate G g x) (conjugate G g y) := by
  have eq (a b) : conjugate G a b = G.mul (G.mul a b) (G.inv a) := rfl
  rw [SimpleQuotients.comm,SimpleQuotients.comm,eq x y,eq (conjugate G g x) (conjugate G g y),conjugate_product,
    conjugate_product,conjugate_product,conjugate_inverse,conjugate_inverse]

theorem lower_normal (nrm : FiniteSubgroup G N) (h : NormalIn G N A) :
    NormalIn G N (Lower G A N) := by
  have top := lower_subgroup G A N
  refine ⟨top,fun _ p => h.sub _ (lower_inside h _ p),?_⟩
  intro g hg
  apply lower_le (Restriction.before top g)
  intro x y hx hy
  rw [conj_comm]
  exact bracket (h.stable _ hg _ hx) ((normal_self nrm).stable _ hg _ hy)

theorem lower_section (h : NormalIn G N A) : AbelianOver G A (Lower G A N) :=
  ⟨h.group,lower_subgroup _ _ _,lower_inside h,fun _ _ hx hy => bracket hx (h.sub _ hy)⟩

end

section
variable {a b c d e h i j k m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.Affine (gp gp_add gp_mul gp_mem)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A N K H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}

/-! ## Keeping generators short along the lower central series -/

theorem comm_right (G : FinGroup n) (x y z) :
    comm G x (G.mul y z) = G.mul (comm G x y) (conjugate G y (comm G x z)) := by
  rw [SimpleQuotients.comm_alt,SimpleQuotients.comm_alt,SimpleQuotients.comm_alt,conjugate_mul,conjugate_product,
    conjugate_inverse G y x,G.mul_assoc x (G.inv _),← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]

theorem comm_left (G : FinGroup n) (x y z) :
    comm G (G.mul x y) z = G.mul (conjugate G x (comm G y z)) (comm G x z) := by
  rw [SimpleQuotients.comm,SimpleQuotients.comm,SimpleQuotients.comm,conjugate_mul,conjugate_product,conjugate_inverse,
    G.mul_assoc,← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]

theorem conj_via (G : FinGroup n) (g y) :
    conjugate G g y = G.mul (G.inv (comm G y g)) y := by
  rw [SimpleQuotients.comm_alt,conjugate_inverse,inv_mul_rev,inv_inv,G.mul_assoc,G.inv_mul,G.mul_one]

theorem short_of_gen (h : Generates G N P u)
    (grp : FiniteSubgroup G H) (inc : ∀ x, N x → P x u → H x) : ∀ x, N x → H x := by
  obtain ⟨_,S,g⟩ := h
  intro x hx
  obtain ⟨w,rfl⟩ := g.gen x hx
  exact Powers.word_in grp (fun i => inc _ (g.mem i) (g.short i)) w

variable [DecidablePred A] [DecidablePred N]

theorem short_step (B : Budget G P) (gen : Generates G N P w)
    (top : FiniteSubgroup G N) (norm : NormalIn G N A)
    (h : Short G A (Lower G A N) P u) :
    Short G (Lower G A N) (Lower G (Lower G A N) N) P (u+w+u+w) := by
  intro H grp incl cheap
  have stable {x y} (hx : N x) (hy : Lower G A N y) (p : H y) : H (conjugate G x y) := by
    rw [conj_via]
    exact grp.2.1 _ _ (grp.2.2 _ (incl _ (bracket hy hx))) p
  have first (y) (hy : N y) (py : P y w) : ∀ x, A x → H (comm G x y) := by
    have m : FiniteSubgroup G (fun x => A x ∧ H (comm G x y)) := by
      apply monoid
      · exact ⟨norm.group.1,by rw [SimpleQuotients.comm,conjugate_one,G.mul_inv]; exact grp.1⟩
      rintro x z ⟨hx,p⟩ ⟨hz,q⟩
      rw [comm_left]
      exact ⟨norm.group.2.1 _ _ hx hz,grp.2.1 _ _ (stable (norm.sub _ hx) (bracket hz hy) q) p⟩
    have step := h _ m (fun _ hz => ⟨lower_inside norm _ hz,incl _ (bracket hz hy)⟩)
      (fun _ hx px => ⟨hx,cheap _ (bracket hx hy)
        (B.mul (B.mul (B.mul px py) (B.inv px)) (B.inv py))⟩)
    exact fun x hx => (step x hx).2
  apply lower_le grp
  intro x y hx hy
  have m : FiniteSubgroup G (fun z => N z ∧ H (comm G x z)) := by
    apply monoid
    · exact ⟨top.1,by rw [SimpleQuotients.comm,conjugate_identity,inv_one,G.mul_one]; exact grp.1⟩
    rintro z g ⟨hz,p⟩ ⟨hg,q⟩
    rw [comm_right]
    exact ⟨top.2.1 _ _ hz hg,grp.2.1 _ _ p (stable hz (bracket hx hg) q)⟩
  exact (short_of_gen gen m (fun _ hz p => ⟨hz,first _ hz p _ hx⟩) _ hy).2

end

section
variable {a b c d e h i j k m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.Affine (gp gp_add gp_mul gp_mem)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A N K H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}

/-! ## Correcting nilpotent kernels along a filtration -/

/-- Each bracket against N goes one level deeper. The last
predicate consists of identity elements only. -/
inductive Filtration (G : FinGroup n) (N : Fin n → Prop) : (Fin n → Prop) → Nat → Prop where
  | endAt {F : Fin n → Prop} (endAt : ∀ x, F x → x = G.one) : Filtration G N F 0
  | next {F F' : Fin n → Prop} {i : Nat} (group : FiniteSubgroup G F')
      (lower : ∀ x y, F x → N y → F' (comm G x y)) (rest : Filtration G N F' i) :
      Filtration G N F (i+1)

def price (k e u : Nat) := (k+1)*(e*u)

theorem charge (wle : w ≤ u) :
    5^s * price k e (u+w+u+w) + price k e u ≤ 5^(s+1) * price k e u := by
  have le := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl u) wle) (Nat.le_refl u)) wle
  have room : u+w+u+w ≤ u*4 := by
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_two]
    exact le
  have a : price k e (u+w+u+w) ≤ price k e u * 4 := by
    rw [price,price,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ room)
  have y := Nat.mul_le_mul_right (price k e u) (show 1 ≤ 5^s from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at y
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (5^s) a) y)
  rw [Nat.pow_succ,Nat.mul_succ (5^s) 4,Nat.add_mul,Nat.mul_assoc (5^s) 4,Nat.mul_comm 4]

theorem correct (B : Budget G P) (h : P (G.mul x (G.inv y)) k) (p : P y u) :
    P x (k+u) := by
  have a := B.mul h p
  rwa [G.mul_assoc,G.inv_mul,G.mul_one] at a

theorem descent [DecidablePred N] [DecidablePred A] (B : Budget G P) (test : Test P)
    (top : FiniteSubgroup G N) (gen : Generates G N P w) (low : n ≤ 2^k)
    (he : 0 < e) (power : ∀ x, N x → gp G x e = G.one)
    (layers : Filtration G N F s) (norm : NormalIn G N A)
    (short : Short G A (Lower G A N) P u) (inc : ∀ x, A x → F x)
    (wle : w ≤ u) : ∀ x, A x → P x (5^s*price k e u) := by
  induction layers generalizing A u with
  | endAt eq =>
    intro x hx
    rw [eq _ (inc _ hx)]
    exact B.up B.one (Nat.zero_le _)
  | next grp step _ ih =>
    have a := abelian B test (lower_section norm) short low he (fun x hx => by
      rw [power x (norm.sub _ hx)]
      exact (lower_subgroup _ _ _).1)
    have b := ih (lower_normal top norm) (short_step B gen top norm short)
      (lower_le grp (fun x y hx hy => step _ _ (inc x hx) hy)) (Nat.le_add_left _ _)
    intro x hx
    obtain ⟨y,py,h⟩ := a x hx
    exact B.up (correct B (b _ h) py) (charge wle)

theorem nilpotent [DecidablePred N] (B : Budget G P) (test : Test P)
    (top : FiniteSubgroup G N) (gen : Generates G N P w) (low : n ≤ 2^k)
    (he : 0 < e) (power : ∀ x, N x → gp G x e = G.one)
    (layers : Filtration G N F s) (inc : ∀ x, N x → F x) :
    ∀ x, N x → P x (5^s*price k e w) :=
  descent B test top gen low he power layers (normal_self top)
    (fun _ grp _ q => short_of_gen gen grp q) inc (Nat.le_refl _)

/-! ## Two Schreier lifts and a central series -/

theorem schreier [DecidablePred K] (B : Budget G P) (top : FiniteSubgroup G K)
    (gen : Generates G Whole P 1) (rep : Reps G K P u) :
    Generates G K P (u+1+u) := by
  obtain ⟨c,cos,onto⟩ := numbered_cosets top
  apply Stabilize.schreier B gen cos
  intro j
  obtain ⟨x,rfl⟩ := onto j
  obtain ⟨y,hy,e⟩ := rep x
  exact ⟨y,((cos x y).mpr e).symm,hy⟩

theorem lift_reps (B : Budget G P) (rep : Reps G A P d) (cover : Cover G A K P u) :
    Reps G K P (u+d) := by
  intro x
  obtain ⟨y,hy,p⟩ := rep x
  obtain ⟨z,hz,q⟩ := cover _ p
  exact ⟨_,B.mul hz hy,by rwa [inv_mul_rev,← G.mul_assoc]⟩

def middle (d k c : Nat) := price k c (d+1+d) + d

def lift_cost (d k c e s : Nat) :=
  5^s * price k e (middle d k c+1+middle d k c) + middle d k c

/-- Correct the scalar and unipotent kernels in turn. Here d
bounds representatives modulo A, c kills A/N, e kills N, s bounds
the length of the filtration and the entire group has order ≤ 2^k. -/
theorem lift [DecidablePred A] [DecidablePred N] (B : Budget G P) (test : Test P)
    (gen : Generates G Whole P 1) (low : n ≤ 2^k) (rep : Reps G A P d)
    (ab : AbelianOver G A N) (hc : 0 < c) (scalar : ∀ x, A x → N (gp G x c))
    (he : 0 < e) (power : ∀ x, N x → gp G x e = G.one)
    (layers : Filtration G N F s) (inc : ∀ x, N x → F x) :
    ∀ x, P x (lift_cost d k c e s) := by
  have genA := schreier B ab.top gen rep
  have a := abelian B test ab (fun _ h _ q => short_of_gen genA h q) low hc scalar
  have u : Reps G N P (middle d k c) := lift_reps B rep a
  have g := schreier B ab.bot gen u
  have fix := nilpotent B test ab.bot g low he power layers inc
  intro x
  obtain ⟨y,p,h⟩ := u x
  exact correct B (fix _ h) p

end

end SWP.SimultaneousLinear
