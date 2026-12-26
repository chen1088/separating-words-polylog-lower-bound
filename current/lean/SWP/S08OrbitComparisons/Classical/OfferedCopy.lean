import SWP.S06FactorActions.Models.ModelBounds

/-! # Field and inverse-transpose actions on the paired prime-field copy -/

namespace SWP.Offered
open SWP.PositiveWalk SWP.Pairing SWP.Counting
open SWP.Section (Hom)
variable {n m d e s a b k r l h : Nat} {G : FinGroup n} {T : FinGroup m} {x y g f : Fin n}
  {K C : Fin n → Prop} {π : Fin n → Fin m} {θ : Fin m → Fin m} {R : Type} [Field R]
  {H : Ambient G R d e} {z : R} {i j : Fin d}
set_option exponentiation.threshold 1000

section
variable {δ : Fin n → Fin n} {φ : R → R}

def SameOnBlocks (H : Ambient G R d e) (φ : R → R) (δ : Fin n → Fin n) :=
  (∀ i j s x, i ≠ j → Elementary H i j s x → Elementary H i j (φ s) (δ x)) ∨
  (∀ i j s x, i ≠ j → Elementary H i j s x → Elementary H j i (-(φ s)) (δ x))

theorem preimage {S : FinGroup m} (hom : KernelTests.Hom G S π)
    {D : Fin m → Prop} (sub : FiniteSubgroup S D) :
    FiniteSubgroup G (fun x => D (π x)) := by
  refine ⟨?_,?_,?_⟩
  · dsimp only
    rw [hom.one]
    exact sub.1
  · intro x y hx hy
    rw [hom]
    exact sub.2.1 _ _ hx hy
  intro x hx
  rw [hom.inv]
  exact sub.2.2 _ hx

theorem keep (law : Fixed φ 1) (hom : KernelTests.Hom G G δ) (action : SameOnBlocks H φ δ)
    (hx : Copy H Pairing.Prime x) : Copy H Pairing.Prime (δ x) := by
  apply hx _ (preimage hom (subgroup H Pairing.Prime))
  intro i j s f ne b hf
  have eq := (fixed_prime law s b).fix
  rcases action with same|dual
  · have h := same i j s f ne hf
    rw [eq] at h
    exact generated H Pairing.Prime i j s _ ne b h
  have h := dual i j s f ne hf
  rw [eq] at h
  exact generated H Pairing.Prime j i _ _ (Ne.symm ne) ((prime R).neg b) h

theorem same_element {x y : Fin n} (a : Elementary H i j z x)
    (b : Elementary H i j z y) : x = y :=
  H.faithful _ _ (fun v => (a v).trans (b v).symm)

theorem onto_copy (law : Fixed φ 1) (hom : KernelTests.Hom G G δ)
    (action : SameOnBlocks H φ δ) (all : Available H Pairing.Prime) (hx : Copy H Pairing.Prime x) :
    ∃ y, Copy H Pairing.Prime y ∧ δ y = x := by
  have h : Hom G (Copy H Pairing.Prime) G δ := fun x y _ _ => hom x y
  apply hx _ (h.group (subgroup H Pairing.Prime))
  intro i j s f ne b a
  rcases action with same|dual
  · have e := same i j s f ne a
    rw [(fixed_prime law s b).fix] at e
    exact ⟨f,generated H Pairing.Prime _ _ _ _ ne b a,same_element e a⟩
  have nb := (prime R).neg b
  obtain ⟨y,g⟩ := all j i (Ne.symm ne) _ nb
  have e := dual j i _ y (Ne.symm ne) g
  rw [(fixed_prime law _ nb).fix,neg_neg] at e
  exact ⟨y,generated H Pairing.Prime _ _ _ _ (Ne.symm ne) nb g,same_element e a⟩

end

section
open SWP.SimpleQuotients (comm)

/-! ## Perfect subgroups of a central extension lie in the base group -/

def Central (G : FinGroup n) (x : Fin n) := ∀ y, G.mul x y = G.mul y x

theorem Central.trivial (h : Central G x) (y) : conjugate G x y = y := by
  rw [conjugate,h,G.mul_assoc,G.mul_inv,G.mul_one]

theorem Central.shift (h : Central G x) (y z) :
    conjugate G (G.mul x y) z = conjugate G y z := by rw [conjugate_mul,h.trivial]

theorem Central.drop (h : Central G x) (y z) : comm G y (G.mul x z) = comm G y z := by
  rw [SimpleQuotients.comm,SimpleQuotients.comm,conjugate_product,inv_mul_rev]
  have fixed : conjugate G y x = x := by
    rw [conjugate,← h y,G.mul_assoc,G.mul_inv,G.mul_one]
  rw [fixed,← G.mul_assoc,G.mul_assoc x,← conjugate]
  exact h.trivial _

theorem drop (u v x y : Fin n) (hu : Central G u) (hv : Central G v) :
    comm G (G.mul u x) (G.mul v y) = comm G x y := by
  rw [hv.drop,SimpleQuotients.comm,hu.shift]
  rfl

theorem closed (group : FiniteSubgroup G K) (hx : K x) (hy : K y) : K (comm G x y) :=
  group.2.1 _ _ (group.2.1 _ _ (group.2.1 _ _ hx hy) (group.2.2 _ hx)) (group.2.2 _ hy)

theorem perfect_into (group : FiniteSubgroup G K) (p : Perfect G C)
    (inside : ∀ x, C x → ∃ u y, Central G u ∧ K y ∧ conjugate G g x = G.mul u y)
    (x) (hx : C x) : K (conjugate G g x) := by
  have hom : KernelTests.Hom G G (fun x => conjugate G g x) := conjugate_product G g
  apply p.generated _ (preimage hom group) _ x hx
  intro a b ha hb
  obtain ⟨u,v,hu,hv,e⟩ := inside a ha
  obtain ⟨w,z,hw,hz,f⟩ := inside b hb
  have eq : conjugate G g (comm G a b) = comm G (conjugate G g a) (conjugate G g b) := by
    rw [SimpleQuotients.comm,SimpleQuotients.comm,conjugate_product,conjugate_inverse]
    exact congrArg (fun t => G.mul t _) (hom.conj a b)
  rw [eq,e,f,drop u w v z hu hw]
  exact closed group hv hz

end

/-! ## The fixed complement removes the scalar ambiguity -/

def ScalarAction (H : Ambient G R d e) (x : Fin n) (a : R) :=
  ∀ v, (∀ i, (H.act x v).x i = a*v.x i) ∧ (∀ i, (H.act x v).y i = a*v.y i) ∧
       (∀ i, (H.act x v).rest i = a*v.rest i)

structure Projection (H : Ambient G R d e) (K : Fin n → Prop) (T : FinGroup m)
    (π : Fin n → Fin m) : Prop where
  group : FiniteSubgroup G K
  ep : Onto G K T π
  kernel : ∀ x, K x → (π x = T.one ↔ Central G x)
  scalars : ∀ x, K x → π x = T.one → ∃ a, ScalarAction H x a

theorem fixed_rest (hx : Copy H Pairing.Prime x) (v : Space R d e) (i) :
    (H.act x v).rest i = v.rest i := by
  apply hx.apply (prime R) (P:=fun g => (H.act g v).rest i = v.rest i) ((H.one _).rest i)
  intro a b t y _ _ h z hz
  exact ((H.mul _ _ _).rest _).trans (((h _).rest _).trans hz)

theorem scalar_trivial (pos : 0 < e) (hx : Copy H Pairing.Prime x) (a : R)
    (act : ScalarAction H x a) : x = G.one := by
  let v : Space R d e := ⟨fun _ => 0,fun _ => 0,fun _ => 1⟩
  let i : Fin e := ⟨0,pos⟩
  have eq : a = 1 := (mul_one a).symm.trans (((act v).2.2 i).symm.trans (fixed_rest hx v i))
  rw [eq] at act
  apply H.faithful
  intro u
  exact Same.trans ⟨fun i => ((act u).1 i).trans (one_mul _),
    fun i => ((act u).2.1 i).trans (one_mul _),fun i => ((act u).2.2 i).trans (one_mul _)⟩
    (H.one u).symm

def Moved (G : FinGroup n) (C : Fin n → Prop) (g x : Fin n) :=
  ∃ t, C t ∧ conjugate G g t = x

theorem moved_group (h : FiniteSubgroup G C) (g) : FiniteSubgroup G (Moved G C g) :=
  (show Hom G C G (conjugate G g) from fun x y _ _ => conjugate_product G g x y).group h

theorem Projection.trivial (p : Projection H K T π) (pos : 0 < e)
    (hx : Moved G (Copy H Pairing.Prime) g x) (mem : K x) (h : π x = T.one) : x = G.one := by
  obtain ⟨t,ht,rfl⟩ := hx
  have cen := (p.kernel _ mem).mp h
  have eq : conjugate G g t = t := by
    have comm := cen (G.inv g)
    have l : conjugate G (G.inv g) (conjugate G g t) = conjugate G g t := by
      rw [conjugate,← comm,G.mul_assoc,G.mul_inv,G.mul_one]
    rw [← conjugate_mul,G.inv_mul,conjugate_one] at l
    exact l.symm
  obtain ⟨a,act⟩ := p.scalars _ mem h
  rw [eq] at act
  exact eq.trans (scalar_trivial pos ht a act)

section
open SWP.SimpleQuotients (Image)
variable {δ : Fin n → Fin n} {φ : R → R}

/-! ## Produce a lift from natural semilinear representatives modulo scalars -/

/-- On elementary matrices the natural action has a field part and,
optionally, a graph part. The final linear conjugator is g. The displayed
projective agreement is only modulo a central matrix in the ambient group. -/
def Natural (H : Ambient G R d e) (K : Fin n → Prop) (π : Fin n → Fin m)
    (θ : Fin m → Fin m) :=
  ∃ (φ : R → R) (δ : Fin n → Fin n) (g : Fin n), Fixed φ 1 ∧
    KernelTests.Hom G G δ ∧ SameOnBlocks H φ δ ∧
    ∀ x, K x → ∃ u y, Central G u ∧ K y ∧
      conjugate G g (δ x) = G.mul u y ∧ π y = θ (π x)

structure Lift (G : FinGroup n) (C K : Fin n → Prop) (π : Fin n → Fin m)
    (D : Fin m → Prop) (g : Fin n) : Prop where
  group : FiniteSubgroup G (Moved G C g)
  inside : ∀ x, Moved G C g x → K x
  injective : ∀ x y, Moved G C g x → Moved G C g y → π x = π y → x = y
  onto : ∀ t, Image π (Moved G C g) t ↔ D t

theorem Projection.agree (p : Projection H K T π) {u} (hx : K x) (hy : K y)
    (eq : x = G.mul u y) (cen : Central G u) : π x = π y := by
  have hu := p.group.2.1 _ _ hx (p.group.2.2 _ hy)
  rw [eq,G.mul_assoc,G.mul_inv,G.mul_one] at hu
  rw [eq,p.ep.mul _ _ hu hy,(p.kernel _ hu).mpr cen,T.one_mul]

theorem Projection.inj (p : Projection H K T π) (pos : 0 < e)
    (sub : ∀ x, Moved G (Copy H Pairing.Prime) g x → K x)
    (hx : Moved G (Copy H Pairing.Prime) g x) (hy : Moved G (Copy H Pairing.Prime) g y)
    (eq : π x = π y) : x = y := by
  have group := moved_group (subgroup H Pairing.Prime) g
  have mem := group.2.1 _ _ hx (group.2.2 _ hy)
  have hom : Hom G K T π := p.ep.mul
  apply (SimpleQuotients.ratio_one G x y).mp
  apply p.trivial pos mem (sub _ mem)
  rw [p.ep.mul _ _ (sub x hx) (p.group.2.2 _ (sub y hy)),hom.inv p.group (sub y hy),
    eq,T.mul_inv]

theorem lift (p : Projection H K T π) (pos : 0 < e) (all : Available H Pairing.Prime)
    (perf : Perfect G (Copy H Pairing.Prime)) (sub : ∀ x, Copy H Pairing.Prime x → K x)
    (nat : Natural H K π θ) : ∃ g,
      Lift G (Copy H Pairing.Prime) K π (Image θ (Image π (Copy H Pairing.Prime))) g := by
  obtain ⟨φ,δ,g,law,hom,act,rep⟩ := nat
  have into (x) (hx : Copy H Pairing.Prime x) :
      ∃ u y, Central G u ∧ K y ∧ conjugate G g x = G.mul u y := by
    obtain ⟨z,hz,rfl⟩ := onto_copy law hom act all hx
    obtain ⟨u,y,cen,k,eq,_⟩ := rep z (sub z hz)
    exact ⟨u,y,cen,k,eq⟩
  have inside (x) (hx : Moved G (Copy H Pairing.Prime) g x) : K x := by
    obtain ⟨a,ha,rfl⟩ := hx
    exact perfect_into p.group perf into _ ha
  have equal (x) (hx : Copy H Pairing.Prime x) : π (conjugate G g (δ x)) = θ (π x) := by
    obtain ⟨u,y,cen,k,eq,pr⟩ := rep x (sub x hx)
    exact (p.agree (inside _ ⟨_,keep law hom act hx,rfl⟩) k eq cen).trans pr
  refine ⟨g,moved_group perf.subgroup g,inside,fun _ _ => p.inj pos inside,?_⟩
  intro t
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨z,hz,rfl⟩ := onto_copy law hom act all ha
    exact ⟨_,⟨z,hz,rfl⟩,(equal z hz).symm⟩
  rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨_,keep law hom act hz,rfl⟩,equal z hz⟩

end

section
open SWP.ModelBounds (DistinctOuter)
variable {ν : Fin h → Fin m → Fin m}

/-! ## Filling all outer classes by the numerical bound and distinct natural actions -/

/-- Upper bound on the number of outer classes. No choice of a transversal is needed. -/
def Upper (T : FinGroup m) (h : Nat) :=
  ∀ (k : Nat) (f : Fin k → Fin m → Fin m),
    (∀ i, Outer.Auto T (f i)) → DistinctOuter T f → k ≤ h

theorem covers_of_order (order : Upper T h) (auto : ∀ i, Outer.Auto T (ν i))
    (distinct : DistinctOuter T ν) : Outer.Covers T ν := by
  intro θ ht
  let P := fun i t => ∀ x, θ x = conjugate T t (ν i x)
  let _ : DecidablePred (fun i => ∃ t, P i t) := fun i => existsDec (P i)
  rcases casesOf (fun i => ∃ t, P i t) with a|none
  · exact a
  let f := fun i : Fin (h+1) => if l : i.val < h then ν ⟨i.val,l⟩ else θ
  have hp (i) : Outer.Auto T (f i) := by
    dsimp only [f]
    split
    · apply auto
    exact ht
  have dist : DistinctOuter T f := by
    intro i j t eq
    by_cases a : i.val < h
    · by_cases b : j.val < h
      · apply Fin.ext
        have e := distinct ⟨i.val,a⟩ ⟨j.val,b⟩ t (fun z => by
          have y := eq z
          unfold f at y
          rwa [dite_eq_left a,dite_eq_left b] at y)
        exact congrArg (@Fin.val h) e
      apply False.elim (none ⟨i.val,a⟩ ⟨T.inv t,?_⟩)
      intro z
      have y := eq z
      unfold f at y
      rw [dite_eq_left a,dite_eq_right b] at y
      rw [y,← conjugate_mul,T.inv_mul,conjugate_one]
    by_cases b : j.val < h
    · apply False.elim (none ⟨j.val,b⟩ ⟨t,?_⟩)
      intro z
      have y := eq z
      unfold f at y
      rwa [dite_eq_right a,dite_eq_left b] at y
    exact Fin.ext ((Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt a)).trans
      (Nat.le_antisymm (Nat.le_of_not_gt b) (Nat.le_of_lt_succ j.isLt)))
  exact False.elim (Nat.not_succ_le_self h (order _ f hp dist))

end

section
variable {ν : Fin h → Fin m → Fin m}

/-! ## Conjugators in the quotient lift to the base group -/

theorem Natural.inner (p : Projection H K T π) {ξ : Fin m → Fin m}
    (rep : Natural H K π ξ) (t : Fin m) (eq : ∀ z, θ z = conjugate T t (ξ z)) :
    Natural H K π θ := by
  obtain ⟨φ,δ,g,field,hom,block,act⟩ := rep
  obtain ⟨a,ka,rfl⟩ := p.ep.surj t
  have ep : Hom G K T π := p.ep.mul
  refine ⟨φ,δ,G.mul a g,field,hom,block,?_⟩
  intro x hx
  obtain ⟨u,y,cen,ky,ad,e⟩ := act x hx
  refine ⟨u,conjugate G a y,cen,
    p.group.2.1 _ _ (p.group.2.1 _ _ ka ky) (p.group.2.2 _ ka),?_,?_⟩
  · rw [conjugate_mul,ad,conjugate_product]
    have l : conjugate G a u = u := by
      rw [conjugate,← cen a,G.mul_assoc,G.mul_inv,G.mul_one]
    rw [l]
  rw [ep.conj p.group ka ky,eq,e]

/-- Numerical A.15 input and the distinct geometric actions realizing
the matching lower bound. No assertion about all automorphisms is
required from the geometric construction. -/
structure Comparison (H : Ambient G R d e) (K : Fin n → Prop)
    (T : FinGroup m) (π : Fin n → Fin m) : Prop where
  data : ∃ (h : Nat) (ν : Fin h → Fin m → Fin m), Upper T h ∧
    (∀ i, Outer.Auto T (ν i)) ∧ ModelBounds.DistinctOuter T ν ∧
    ∀ i, Natural H K π (ν i)

theorem Comparison.natural (a : Comparison H K T π) (p : Projection H K T π)
    (aut : Outer.Auto T θ) : Natural H K π θ := by
  obtain ⟨h,ν,order,auto,dist,nat⟩ := a.data
  obtain ⟨i,t,eq⟩ := covers_of_order order auto dist θ aut
  exact (nat i).inner p t eq

end

section
open SWP.SimpleQuotients (Image)
variable {D : Fin m → Prop} {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind}
  {form : Vec R e → Vec R e → R}

/-! ## The linear lift of every offered projective copy -/

/-- The offered copy is specified pointwise in the projective quotient. -/
def IsOffered (H : Ambient G R 64 e) (T : FinGroup m) (π : Fin n → Fin m)
    (Δ : Mat R 64 → R) (D : Fin m → Prop) :=
  ∃ θ, Outer.Auto T θ ∧ ∀ t, Image θ (Image π (Special H Pairing.Prime Δ)) t ↔ D t

/-- 8.25, with A.13 and A.15 supplied as structural and comparison data.
The lifted subgroup is generated by the paired prime-field transvections. -/
theorem classical_lift {H : Ambient G R 64 e} [DecidableEq R]
    (p : Projection H K T π) (rank : 160 ≤ 128 + e)
    (full : Full H) (det : Volume Δ) (rest : Compatible form)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver G K (Isometry H kind σ form))
    (cmp : Comparison H K T π) (offered : IsOffered H T π Δ D) :
    ∃ g, Lift G (Copy H Pairing.Prime) K π D g := by
  obtain ⟨θ,aut,eq⟩ := offered
  have all := full.available Pairing.Prime
  have iff := characterization (prime R) det all
  obtain ⟨perf,sub⟩ := classical_embedding full det rest law chain
  have pos : 0 < e := by
    cases e
    · exact False.elim ((by decide : ¬ 160 ≤ 128 + 0) rank)
    exact Nat.succ_pos _
  obtain ⟨g,l⟩ := lift p pos all (perf.change (fun _ => (iff _).symm))
    (fun _ h => sub _ ((iff _).mpr h)) (cmp.natural p aut)
  refine ⟨g,l.group,l.inside,l.injective,?_⟩
  intro t
  apply Iff.trans (l.onto t)
  apply Iff.trans _ (eq t)
  constructor
  · rintro ⟨s,⟨x,h,e⟩,l⟩
    exact ⟨s,⟨x,(iff _).mpr h,e⟩,l⟩
  rintro ⟨s,⟨x,h,e⟩,l⟩
  exact ⟨s,⟨x,(iff _).mp h,e⟩,l⟩

end

section
open SWP.Rank (origin zeros mix_congr zero_linear allSpace weighted first tail)
variable {u v w : Space R d e}

/-! ## Coordinates on a paired block and its complement -/

def left (i : Fin d) : Space R d e := ⟨unit i,zeros R d,zeros R e⟩
def right (i : Fin d) : Space R d e := ⟨zeros R d,unit i,zeros R e⟩
def outside (i : Fin e) : Space R d e := ⟨zeros R d,zeros R d,unit i⟩
def part (u : Space R d e) : Space R d e := ⟨u.x,u.y,zeros R e⟩
def awayPart (u : Space R d e) : Space R d e := ⟨zeros R d,zeros R d,u.rest⟩

structure Closed (P : Space R d e → Prop) : Prop where
  zero : P (origin R d e)
  cong : ∀ {u v}, Same u v → P u → P v
  add : ∀ {u v} s, P u → P v → P (mix s u v)

variable {P : Space R d e → Prop}

theorem Closed.sum (c : Closed P) {a : Nat} {X : Fin a → Space R d e}
    (h : ∀ i, P (X i)) (w : Vec R a) : P (allSpace X w) := by
  induction a with
  | zero => exact c.zero
  | succ k ih =>
    exact c.add (w (first k)) (h (first k)) (ih (X:=fun i => X i.succ)
      (fun i => h i.succ) (tail w))

theorem wt_unit (x : Vec R d) (i) : weighted unit x i = x i := by
  apply Eq.trans _ (dot_unit x i)
  apply dot_congr (fun _ => rfl)
  intro j
  change unit j i = unit i j
  by_cases h : i = j
  · rw [h]
  rw [unit_ne h,unit_ne (Ne.symm h)]

theorem wt_zero (x : Vec R d) (i : Fin a) : weighted (fun _ => zeros R a) x i = 0 :=
  (dot_comm x (zeros R d)).trans (Rank.dot_zero x)

theorem basis_part (u : Space R d e) :
    Same (mix 1 (allSpace left u.x) (allSpace right u.y)) (part u) := by
  constructor
  · intro i
    change 1*weighted unit u.x i + weighted (fun _ => zeros R d) u.y i = u.x i
    rw [one_mul,wt_unit,wt_zero,add_zero]
  · intro i
    change 1*weighted (fun _ => zeros R d) u.x i + weighted unit u.y i = u.y i
    rw [one_mul,wt_unit,wt_zero,zero_add]
  intro i
  change 1*weighted (fun _ => zeros R e) u.x i + weighted (fun _ => zeros R e) u.y i = 0
  rw [one_mul,wt_zero,wt_zero,add_zero]

theorem basis_rest (u : Space R d e) : Same (allSpace outside u.rest) (awayPart u) :=
  ⟨wt_zero _,wt_zero _,wt_unit _⟩

theorem decompose (u : Space R d e) : Same (mix 1 (part u) (awayPart u)) u :=
  ⟨fun _ => by dsimp only [mix,combine,part,awayPart,zeros]; rw [one_mul,add_zero],fun _ => by dsimp only [mix,combine,part,awayPart,zeros]; rw [one_mul,add_zero],
   fun _ => by dsimp only [mix,combine,part,awayPart,zeros]; rw [one_mul,zero_add]⟩

theorem Closed.part (c : Closed P) (l : ∀ i, P (left i)) (r : ∀ i, P (right i))
    (u : Space R d e) : P (Offered.part u) :=
  c.cong (basis_part u) (c.add 1 (c.sum l u.x) (c.sum r u.y))

theorem Closed.span (c : Closed P) (l : ∀ i, P (left i)) (r : ∀ i, P (right i))
    (o : ∀ i, P (outside i)) (u : Space R d e) : P u :=
  c.cong (decompose u) (c.add 1 (c.part l r u) (c.cong (basis_rest u) (c.sum o u.rest)))

end

section
open SWP.Rank (origin zeros mix_congr zero_linear allSpace weighted first tail)
variable {u v w : Space R d e}
variable {A B : Space R d e → Space R d e}

/-! ## Comparing linear maps on just the affected rows and columns -/

/-- Equality on the paired coordinates alone. -/
def Match (u v : Space R d e) := (∀ i, u.x i = v.x i) ∧ (∀ i, u.y i = v.y i)

theorem Match.part (h : Match u v) : Same (Offered.part u) (Offered.part v) :=
  ⟨h.1,h.2,fun _ => rfl⟩

theorem part_linear (a : Linear A) : Linear (fun u => part (A u)) := by
  constructor
  · intro u v h
    have e := a.1 _ _ h
    exact ⟨e.x,e.y,fun _ => rfl⟩
  intro s u v
  have e := a.2 s u v
  exact ⟨e.x,e.y,fun i => by
    change 0 = s*0+0
    rw [mul_zero,zero_add]⟩

theorem agreement (a : Linear A) (b : Linear B) : Closed (fun v => Same (A v) (B v)) :=
  ⟨(zero_linear a).symm.trans (zero_linear b),
    fun e h => (a.1 _ _ e).symm.trans (h.trans (b.1 _ _ e)),
    fun s x y => (a.2 _ _ _).trans ((mix_congr s x y).trans (b.2 _ _ _).symm)⟩

def Columns (A B : Space R d e → Space R d e) :=
  (∀ i, Same (A (left i)) (B (left i))) ∧ ∀ i, Same (A (right i)) (B (right i))

def Rows (A B : Space R d e → Space R d e) :=
  (∀ i, Match (A (left i)) (B (left i))) ∧ (∀ i, Match (A (right i)) (B (right i))) ∧
    ∀ i, Match (A (outside i)) (B (outside i))

theorem Rows.matching (r : Rows A B) (a : Linear A) (b : Linear B) (v : Space R d e) :
    Match (A v) (B v) := by
  have h := (agreement (part_linear a) (part_linear b)).span
    (fun i => (r.1 i).part) (fun i => (r.2.1 i).part) (fun i => (r.2.2 i).part) v
  exact ⟨h.x,h.y⟩

theorem Columns.same (c : Columns A B) (a : Linear A) (b : Linear B)
    (e : ∀ i, v.rest i = 0) : Same (A v) (B v) :=
  (agreement a b).cong (u:=part v) ⟨fun _ => rfl,fun _ => rfl,fun i => (e i).symm⟩
    ((agreement a b).part c.1 c.2 v)

end

end SWP.Offered
