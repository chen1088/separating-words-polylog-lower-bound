import SWP.S03GroupWords.Walk.NormalCore

/-! # Normality, commutators and assembly of finite coordinate families

All factor groups are the project's multiplication tables. Coordinates are
indexed by Fin r, with a separate size at each index and no lower bound on r.
-/

namespace SWP.SimpleQuotients
open SWP.PositiveWalk SWP

section
variable {n r : Nat}

def Normal (G : FinGroup n) (N : Fin n → Prop) : Prop :=
  FiniteSubgroup G N ∧ CoreNormal G N

def NonabelianSimple (G : FinGroup n) : Prop :=
  (∃ x y, G.mul x y ≠ G.mul y x) ∧
  ∀ N : Fin n → Prop, Normal G N → (∃ x, N x ∧ x ≠ G.one) → ∀ x, N x

theorem normal_of_closed (G : FinGroup n) (N : Fin n → Prop)
    (hg : FiniteSubgroup G N) (hc : ∀ g x, N x → N (conjugate G g x)) : Normal G N := by
  refine ⟨hg,fun g x => ⟨?_,hc g x⟩⟩
  intro h
  have e := hc (G.inv g) _ h
  rwa [← conjugate_mul,G.inv_mul,conjugate_one] at e

theorem normal_meet {G : FinGroup n} {L M : Fin n → Prop}
    (hL : Normal G L) (hM : Normal G M) : Normal G (fun x => L x ∧ M x) :=
  normal_of_closed G _
    ⟨⟨hL.1.1,hM.1.1⟩,
     fun x y hx hy => ⟨hL.1.2.1 x y hx.1 hy.1,hM.1.2.1 x y hx.2 hy.2⟩,
     fun x hx => ⟨hL.1.2.2 x hx.1,hM.1.2.2 x hx.2⟩⟩
    (fun g x h => ⟨(hL.2 g x).mpr h.1,(hM.2 g x).mpr h.2⟩)

def comm (G : FinGroup n) (x y : Fin n) := G.mul (conjugate G x y) (G.inv y)

theorem comm_alt (G : FinGroup n) (x y : Fin n) :
    comm G x y = G.mul x (conjugate G y (G.inv x)) := by
  unfold comm conjugate
  rw [G.mul_assoc x y, G.mul_assoc x]

theorem ratio_one (G : FinGroup n) (x y : Fin n) :
    G.mul x (G.inv y) = G.one ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun w => G.mul w y) h
    change G.mul (G.mul x (G.inv y)) y = G.mul G.one y at e
    rwa [G.mul_assoc,G.inv_mul,G.mul_one,G.one_mul] at e
  · intro h; subst x; exact G.mul_inv y

theorem comm_one (G : FinGroup n) (x y : Fin n) : comm G x y = G.one ↔
    G.mul x y = G.mul y x := by
  have eq : comm G x y = G.mul (G.mul x y) (G.inv (G.mul y x)) := by
    rw [comm,conjugate,inv_mul_rev,G.mul_assoc (G.mul x y)]
  rw [eq]
  exact ratio_one _ _ _

theorem comm_meet {G : FinGroup n} {x y : Fin n} {L M : Fin n → Prop}
    (hL : Normal G L) (hM : Normal G M) (hx : L x) (hy : M y) :
    L (comm G x y) ∧ M (comm G x y) := by
  constructor
  · rw [comm_alt]
    exact hL.1.2.1 _ _ hx ((hL.2 _ _).mpr (hL.1.2.2 _ hx))
  · exact hM.1.2.1 _ _ ((hM.2 _ _).mpr hy) (hM.1.2.2 _ hy)

abbrev Tuple {r : Nat} (d : Fin r → Nat) := ∀ i, Fin (d i)
abbrev Family {r : Nat} (d : Fin r → Nat) := ∀ i, FinGroup (d i)

variable {d : Fin r → Nat} (T : Family d)

def Isolated (i : Fin r) (x : Tuple d) := ∀ j, j ≠ i → x j = (T j).one

theorem single (i : Fin r) (a : Fin (d i)) : ∃ x : Tuple d, x i = a ∧ Isolated T i x := by
  let x : Tuple d := fun j => if e : i = j then e ▸ a else (T j).one
  refine ⟨x,?_,?_⟩
  · unfold x; rw [dite_eq_left rfl]
  · intro j h
    unfold x
    rw [dite_eq_right (Ne.symm h)]

/-- Multiply isolated lifts in order. The witness after k steps is the
target on the first k coordinates and the identity everywhere else.
This requires only closure and the stated coordinate laws. -/
theorem assemble {X : Type} (D : X → Prop) (one : X) (mul : X → X → X)
    (π : X → Tuple d) (h1 : D one) (hM : ∀ x y, D x → D y → D (mul x y))
    (p1 : ∀ i, π one i = (T i).one)
    (pM : ∀ x y i, π (mul x y) i = (T i).mul (π x i) (π y i))
    (z : Tuple d) (pieces : ∀ i, ∃ x, D x ∧ π x i = z i ∧ Isolated T i (π x)) :
    ∃ x, D x ∧ ∀ i, π x i = z i := by
  suffices result : ∀ k, k ≤ r → ∃ x, D x ∧ ∀ i : Fin r,
      (i.val < k → π x i = z i) ∧ (k ≤ i.val → π x i = (T i).one) from by
    obtain ⟨x,hx,e⟩ := result r (Nat.le_refl _)
    exact ⟨x,hx,fun i => (e i).1 i.isLt⟩
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨one,h1,fun i => ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ => p1 i⟩⟩
  | succ k ih =>
    intro hk
    let i : Fin r := ⟨k,hk⟩
    obtain ⟨x,hx,ex⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨y,hy,ey,iso⟩ := pieces i
    refine ⟨mul x y,hM x y hx hy,?_⟩
    intro j
    rw [pM]
    constructor
    · intro lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | old
      · have je : j = i := Fin.ext eq
        subst j
        rw [(ex i).2 (Nat.le_refl _),ey,(T i).one_mul]
      · have ne : j ≠ i := fun e => Nat.ne_of_lt old (congrArg Fin.val e)
        rw [(ex j).1 old,iso j ne,(T j).mul_one]
    · intro ge
      have ne : j ≠ i := fun e => Nat.ne_of_gt ge (congrArg Fin.val e)
      rw [(ex j).2 (Nat.le_of_succ_le ge),iso j ne,(T j).one_mul]

end

section
variable {n m k : Nat} {G : FinGroup n} {T : FinGroup m} {U : FinGroup k} {π : Fin n → Fin m}
  {σ : Fin n → Fin k} {L M : Fin n → Prop}

/-! ## Simple projections and their kernels (Lemma 5.14)

Surjectivity is required separately for each homomorphism. No assumption
on the joint image is made.
-/

structure Epi (G : FinGroup n) (T : FinGroup m) (π : Fin n → Fin m) : Prop where
  map_mul : ∀ x y, π (G.mul x y) = T.mul (π x) (π y)
  onto : ∀ z, ∃ x, π x = z

def Kernel (T : FinGroup m) (π : Fin n → Fin m) (x : Fin n) := π x = T.one
def Image (π : Fin n → Fin m) (L : Fin n → Prop) (y : Fin m) := ∃ x, L x ∧ π x = y
def OntoOn (π : Fin n → Fin m) (L : Fin n → Prop) := ∀ y, Image π L y

theorem Epi.one (ep : Epi G T π) : π G.one = T.one := by
  have e := ep.map_mul G.one G.one
  rw [G.one_mul] at e
  have h := congrArg (T.mul (T.inv (π G.one))) e
  rw [← T.mul_assoc,T.inv_mul,T.one_mul] at h
  exact h.symm

theorem Epi.inv (ep : Epi G T π) (x : Fin n) : π (G.inv x) = T.inv (π x) := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [← ep.map_mul,G.mul_inv,ep.one]

theorem Epi.conj (ep : Epi G T π) (g x : Fin n) :
    π (conjugate G g x) = conjugate T (π g) (π x) := by
  rw [conjugate,ep.map_mul,ep.map_mul,ep.inv]; rfl

theorem Epi.comm (ep : Epi G T π) (x y : Fin n) :
    π (SimpleQuotients.comm G x y) = SimpleQuotients.comm T (π x) (π y) := by
  rw [SimpleQuotients.comm,ep.map_mul,ep.conj,ep.inv]; rfl

theorem Epi.ker (ep : Epi G T π) : Normal G (Kernel T π) := by
  apply normal_of_closed
  · refine ⟨ep.one,?_,?_⟩
    · intro x y hx hy
      unfold Kernel at *
      rw [ep.map_mul,hx,hy,T.one_mul]
    · intro x hx
      unfold Kernel at *
      rw [ep.inv,hx,inv_one]
  · intro g x hx
    unfold Kernel at *
    rw [ep.conj,hx,conjugate_identity]

theorem Epi.image (ep : Epi G T π) (hL : Normal G L) : Normal T (Image π L) := by
  apply normal_of_closed
  · refine ⟨⟨G.one,hL.1.1,ep.one⟩,?_,?_⟩
    · rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨_,hL.1.2.1 _ _ hx hy,ep.map_mul x y⟩
    · rintro a ⟨x,hx,rfl⟩
      exact ⟨_,hL.1.2.2 _ hx,ep.inv x⟩
  · rintro g a ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := ep.onto g
    exact ⟨_,(hL.2 y x).mpr hx,ep.conj y x⟩

theorem Epi.onto_of_nontrivial (ep : Epi G T π) (hs : NonabelianSimple T)
    (hL : Normal G L) (hne : ∃ x, L x ∧ π x ≠ T.one) : OntoOn π L := by
  obtain ⟨x,hx,h⟩ := hne
  exact hs.2 _ (ep.image hL) ⟨π x,⟨x,hx,rfl⟩,h⟩

/-- One nontrivial commutator already suffices. Its image lies in the
image of the intersection, which is normal in the simple target. -/
theorem Epi.meet_onto (ep : Epi G T π) (hs : NonabelianSimple T)
    (hL : Normal G L) (hM : Normal G M) (left : OntoOn π L) (right : OntoOn π M) :
    OntoOn π (fun x => L x ∧ M x) := by
  obtain ⟨a,b,ne⟩ := hs.1
  obtain ⟨x,hx,ex⟩ := left a
  obtain ⟨y,hy,ey⟩ := right b
  apply ep.onto_of_nontrivial hs (normal_meet hL hM)
  refine ⟨_,comm_meet hL hM hx hy,?_⟩
  rw [ep.comm,ex,ey]
  exact fun e => ne ((comm_one T _ _).mp e)

theorem Epi.kernel_proper (ep : Epi G T π) (hs : NonabelianSimple T) :
    ∃ x, ¬Kernel T π x := by
  obtain ⟨a,b,ne⟩ := hs.1
  obtain ⟨x,e⟩ := ep.onto a
  refine ⟨x,?_⟩
  intro h
  have eq : a = T.one := e.symm.trans h
  exact ne (by rw [eq,T.one_mul,T.mul_one])

/-- A normal subgroup strictly containing a simple kernel is the whole
source. The proof is constructive given a witness outside the kernel. -/
theorem Epi.kernel_maximal (ep : Epi G T π) (hs : NonabelianSimple T)
    (hL : Normal G L) (sub : ∀ x, Kernel T π x → L x)
    (strict : ∃ x, L x ∧ ¬Kernel T π x) : ∀ x, L x := by
  intro x
  obtain ⟨y,hy,e⟩ := ep.onto_of_nontrivial hs hL strict (π x)
  have k : Kernel T π (G.mul x (G.inv y)) := by
    unfold Kernel
    rw [ep.map_mul,ep.inv,e,T.mul_inv]
  have h := hL.1.2.1 _ _ (sub _ k) hy
  rwa [G.mul_assoc,G.inv_mul,G.mul_one] at h

private theorem kernel_compare (T : FinGroup m) (U : FinGroup k)
    (π : Fin n → Fin m) (σ : Fin n → Fin k) :
    (∀ x, Kernel T π x → Kernel U σ x) ∨ ∃ x, Kernel T π x ∧ ¬Kernel U σ x := by
  suffices result : ∀ xs : List (Fin n),
      (∀ x ∈ xs, Kernel T π x → Kernel U σ x) ∨ ∃ x, Kernel T π x ∧ ¬Kernel U σ x from by
    rcases result (Catalog.points n) with h | h
    · exact Or.inl (fun x => h x (Catalog.point x))
    · exact Or.inr h
  intro xs
  induction xs with
  | nil => exact Or.inl fun _ h => nomatch h
  | cons y ys ih =>
    rcases ih with h | e
    · by_cases t : π y = T.one ∧ σ y ≠ U.one
      · exact Or.inr ⟨y,t⟩
      · left
        intro x hx he
        cases hx with
        | head =>
          by_cases k : σ y = U.one
          · exact k
          · exact (t ⟨he,k⟩).elim
        | tail _ m => exact h _ m he
    · exact Or.inr e

/-- Distinctness is pointwise inequivalence of the kernels. Different
maps with identical kernels cannot satisfy this premise. -/
theorem other_kernel_onto (ep : Epi G T π) (es : Epi G U σ)
    (ht : NonabelianSimple T) (hu : NonabelianSimple U)
    (distinct : ¬∀ x, Kernel T π x ↔ Kernel U σ x) :
    OntoOn π (Kernel U σ) := by
  apply ep.onto_of_nontrivial ht es.ker
  rcases kernel_compare U T σ π with sub | e
  · rcases kernel_compare T U π σ with rev | strict
    · exact (distinct (fun x => ⟨rev x,sub x⟩)).elim
    · obtain ⟨x,hx⟩ := ep.kernel_proper ht
      exact (hx (es.kernel_maximal hu ep.ker sub strict x)).elim
  · exact e

end

section
variable {r : Nat} {d : Fin r → Nat} (T : Family d)

/-! ## Normal subgroups of a finite product (Lemma 5.15)

Products are dependent tuples of elements. Equality of product elements
is tested pointwise, so no function extensionality is needed.
-/

def ones : Tuple d := fun i => (T i).one
def mul (x y : Tuple d) : Tuple d := fun i => (T i).mul (x i) (y i)
def inv (x : Tuple d) : Tuple d := fun i => (T i).inv (x i)
def conj (g x : Tuple d) : Tuple d := fun i => conjugate (T i) (g i) (x i)
def bracket (x y : Tuple d) : Tuple d := fun i => comm (T i) (x i) (y i)

/-- Closure conditions for a set of tuples representing a normal subgroup.
The membership predicate need not choose a canonical tuple for each element. -/
structure ProductNormal (D : Tuple d → Prop) : Prop where
  identity : D (ones T)
  multiply : ∀ x y, D x → D y → D (mul T x y)
  inverse : ∀ x, D x → D (inv T x)
  conjugate : ∀ g x, D x → D (conj T g x)

def Projection (D : Tuple d → Prop) (i : Fin r) (a : Fin (d i)) :=
  ∃ x, D x ∧ x i = a

def Active (D : Tuple d → Prop) (i : Fin r) : Prop :=
  ∃ x, D x ∧ x i ≠ (T i).one

def Supported (D : Tuple d → Prop) (z : Tuple d) : Prop :=
  ∀ i, z i ≠ (T i).one → Active T D i

variable {T} {D : Tuple d → Prop}

theorem ProductNormal.project (hD : ProductNormal T D) (i : Fin r) :
    Normal (T i) (Projection D i) := by
  apply normal_of_closed
  · refine ⟨⟨_,hD.identity,rfl⟩,?_,?_⟩
    · rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨_,hD.multiply x y hx hy,rfl⟩
    · rintro a ⟨x,hx,rfl⟩
      exact ⟨_,hD.inverse x hx,rfl⟩
  · rintro g a ⟨x,hx,rfl⟩
    obtain ⟨y,e,_⟩ := single T i g
    exact ⟨_,hD.conjugate y x hx,by rw [← e]; rfl⟩

theorem ProductNormal.onto (hD : ProductNormal T D) {i : Fin r}
    (hs : NonabelianSimple (T i)) (active : Active T D i) :
    ∀ a, Projection D i a := by
  obtain ⟨x,hx,hne⟩ := active
  exact hs.2 _ (hD.project i) ⟨x i,⟨x,hx,rfl⟩,hne⟩

theorem ProductNormal.isolated (hD : ProductNormal T D) (i : Fin r) :
    ProductNormal T (fun x => D x ∧ Isolated T i x) := by
  refine ⟨⟨hD.identity,fun _ _ => rfl⟩,?_,?_,?_⟩
  · rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨hD.multiply x y hx hy,?_⟩
    intro j ne
    unfold mul
    rw [h j ne,k j ne,(T j).one_mul]
  · rintro x ⟨hx,h⟩
    refine ⟨hD.inverse x hx,?_⟩
    intro j ne
    unfold inv
    rw [h j ne,inv_one]
  · rintro g x ⟨hx,h⟩
    refine ⟨hD.conjugate g x hx,?_⟩
    intro j ne
    unfold conj
    rw [h j ne,conjugate_identity]

/-- Choose noncommuting values in the active projection. Conjugating a
member of D by the single-coordinate tuple gives the needed commutator.
The order [y,x] makes its membership a literal product in D. -/
theorem single_commutator (hD : ProductNormal T D) {i : Fin r}
    (hs : NonabelianSimple (T i)) (active : Active T D i) :
    ∃ x y, D x ∧ Isolated T i y ∧ D (bracket T y x) ∧
      Isolated T i (bracket T y x) ∧ bracket T y x i ≠ (T i).one := by
  obtain ⟨a,b,hne⟩ := hs.1
  obtain ⟨x,hx,ex⟩ := hD.onto hs active b
  obtain ⟨y,ey,iso⟩ := single T i a
  have mem : D (bracket T y x) := hD.multiply _ _ (hD.conjugate y x hx) (hD.inverse x hx)
  refine ⟨x,y,hx,iso,mem,?_,?_⟩
  · intro j ne
    unfold bracket
    rw [iso j ne]
    apply (comm_one _ _ _).mpr
    rw [(T j).one_mul,(T j).mul_one]
  · unfold bracket
    rw [ey,ex]
    exact fun e => hne ((comm_one _ _ _).mp e)

/-- Simplicity now applies to the isolated part of D. -/
theorem isolated_lift (hD : ProductNormal T D) {i : Fin r}
    (hs : NonabelianSimple (T i)) (active : Active T D i) (a : Fin (d i)) :
    ∃ x, D x ∧ x i = a ∧ Isolated T i x := by
  obtain ⟨x,y,_,_,mem,iso,ne⟩ := single_commutator hD hs active
  obtain ⟨z,⟨hz,hiso⟩,e⟩ := (hD.isolated i).onto hs ⟨_,⟨mem,iso⟩,ne⟩ a
  exact ⟨z,hz,e,hiso⟩

/-- All and only the tuples supported on active indices occur in D,
up to pointwise equality. There is no distinctness assumption on T. -/
theorem residualrounds (hs : ∀ i, NonabelianSimple (T i)) (hD : ProductNormal T D)
    (z : Tuple d) : (∃ x, D x ∧ ∀ i, x i = z i) ↔ Supported T D z := by
  constructor
  · rintro ⟨x,hx,e⟩ i ne
    exact ⟨x,hx,by rw [e]; exact ne⟩
  · intro h
    apply assemble T D (ones T) (mul T) (fun x => x) hD.identity hD.multiply
      (fun _ => rfl) (fun _ _ _ => rfl) z
    intro i
    by_cases e : z i = (T i).one
    · exact ⟨_,hD.identity,e.symm,fun _ _ => rfl⟩
    · exact isolated_lift hD (hs i) (h i e) (z i)

end

section
variable {n m r : Nat} {G : FinGroup n} {Q : FinGroup m}

/-! ## Finite intersections and the joint map on independent simple quotients -/

def Meet (A : Fin r → Fin n → Prop) (x : Fin n) := ∀ i, A i x

theorem normal_all {A : Fin r → Fin n → Prop} (h : ∀ i, Normal G (A i)) :
    Normal G (Meet A) :=
  normal_of_closed G _
    ⟨fun i => (h i).1.1,
     fun x y hx hy i => (h i).1.2.1 x y (hx i) (hy i),
     fun x hx i => (h i).1.2.2 x (hx i)⟩
    (fun g x hx i => ((h i).2 g x).mpr (hx i))

theorem Epi.intersection_onto {φ : Fin n → Fin m} (ep : Epi G Q φ)
    (hs : NonabelianSimple Q) {A : Fin r → Fin n → Prop}
    (hn : ∀ i, Normal G (A i)) (ho : ∀ i, OntoOn φ (A i)) :
    OntoOn φ (Meet A) := by
  let B := fun (is : List (Fin r)) (x : Fin n) => ∀ i ∈ is, A i x
  have norm : ∀ is, Normal G (B is) := by
    intro is
    exact normal_of_closed G _
      ⟨fun i _ => (hn i).1.1,
       fun x y hx hy i hi => (hn i).1.2.1 _ _ (hx i hi) (hy i hi),
       fun x hx i hi => (hn i).1.2.2 _ (hx i hi)⟩
      (fun g x hx i hi => ((hn i).2 g x).mpr (hx i hi))
  have all : ∀ is, OntoOn φ (B is) := by
    intro is
    induction is with
    | nil =>
      intro q
      obtain ⟨x,e⟩ := ep.onto q
      exact ⟨x,(fun _ h => nomatch h),e⟩
    | cons i is ih =>
      intro q
      obtain ⟨x,⟨hx,h⟩,e⟩ := ep.meet_onto hs (hn i) (norm is) (ho i) ih q
      refine ⟨x,?_,e⟩
      intro j hj
      cases hj with
      | head => exact hx
      | tail _ m => exact h _ m
  intro q
  obtain ⟨x,hx,e⟩ := all (Catalog.points r) q
  exact ⟨x,fun i => hx i (Catalog.point i),e⟩

abbrev Maps (n : Nat) {r : Nat} (d : Fin r → Nat) := ∀ i, Fin n → Fin (d i)

variable {d : Fin r → Nat} {T : Family d} {π : Maps n d}

def joint (π : Maps n d) (x : Fin n) : Tuple d := fun i => π i x

def jointKernel (T : Family d) (π : Maps n d) : Fin n → Prop :=
  Meet (fun i => Kernel (T i) (π i))

def DistinctKernels (T : Family d) (π : Maps n d) : Prop :=
  ∀ i j, i ≠ j → ¬∀ x, Kernel (T i) (π i) x ↔ Kernel (T j) (π j) x

theorem jointKernel_normal (ep : ∀ i, Epi G (T i) (π i)) :
    Normal G (jointKernel T π) := normal_all (fun i => (ep i).ker)

theorem joint_kernel (T : Family d) (π : Maps n d) (x : Fin n) :
    (∀ i, joint π x i = (T i).one) ↔ jointKernel T π x := Iff.rfl

theorem joint_fibers (ep : ∀ i, Epi G (T i) (π i)) (x y : Fin n) :
    (∀ i, joint π x i = joint π y i) ↔ jointKernel T π (G.mul x (G.inv y)) := by
  have h : ∀ i, π i (G.mul x (G.inv y)) = (T i).one ↔ π i x = π i y := by
    intro i
    rw [(ep i).map_mul,(ep i).inv]
    exact ratio_one _ _ _
  exact ⟨fun e i => (h i).mpr (e i),fun k i => (h i).mp (k i)⟩

/-- For j=i the constraint is vacuous, so that the theorem applies
unchanged to a single factor. -/
theorem isolated_preimage (hs : ∀ i, NonabelianSimple (T i))
    (ep : ∀ i, Epi G (T i) (π i)) (dist : DistinctKernels T π)
    (i : Fin r) (a : Fin (d i)) :
    ∃ x, π i x = a ∧ Isolated T i (joint π x) := by
  let A := fun j (x : Fin n) => j ≠ i → Kernel (T j) (π j) x
  have hn : ∀ j, Normal G (A j) := by
    intro j
    have h := (ep j).ker
    exact normal_of_closed G _
      ⟨fun _ => h.1.1,
       fun x y hx hy ne => h.1.2.1 _ _ (hx ne) (hy ne),
       fun x hx ne => h.1.2.2 _ (hx ne)⟩
      (fun g x hx ne => (h.2 g x).mpr (hx ne))
  have ho : ∀ j, OntoOn (π i) (A j) := by
    intro j y
    by_cases e : j = i
    · obtain ⟨x,ex⟩ := (ep i).onto y
      exact ⟨x,fun ne => (ne e).elim,ex⟩
    · obtain ⟨x,hx,ex⟩ := other_kernel_onto (ep i) (ep j) (hs i) (hs j)
        (dist i j (Ne.symm e)) y
      exact ⟨x,fun _ => hx,ex⟩
  obtain ⟨x,hx,e⟩ := (ep i).intersection_onto (hs i) hn ho a
  exact ⟨x,e,hx⟩

theorem joint_onto (hs : ∀ i, NonabelianSimple (T i))
    (ep : ∀ i, Epi G (T i) (π i)) (dist : DistinctKernels T π) (z : Tuple d) :
    ∃ x, ∀ i, joint π x i = z i := by
  have pieces : ∀ i, ∃ x, True ∧ joint π x i = z i ∧ Isolated T i (joint π x) := by
    intro i
    obtain ⟨x,hx,e⟩ := isolated_preimage hs ep dist i (z i)
    exact ⟨x,trivial,hx,e⟩
  obtain ⟨x,_,e⟩ := assemble T (fun _ => True) G.one G.mul (joint π) trivial
    (fun _ _ _ _ => trivial) (fun i => (ep i).one) (fun x y i => (ep i).map_mul x y) z pieces
  exact ⟨x,e⟩

/-- Lemma 5.14 in the representative model of a quotient. The joint map
is multiplicative, onto every tuple, has the stated kernel, and identifies
two elements exactly when they represent the same coset. -/
theorem residualproduct (hs : ∀ i, NonabelianSimple (T i))
    (ep : ∀ i, Epi G (T i) (π i)) (dist : DistinctKernels T π) :
    Normal G (jointKernel T π) ∧
    (∀ x y i, joint π (G.mul x y) i = (T i).mul (joint π x i) (joint π y i)) ∧
    (∀ z : Tuple d, ∃ x, ∀ i, joint π x i = z i) ∧
    (∀ x, (∀ i, joint π x i = (T i).one) ↔ jointKernel T π x) ∧
    (∀ x y, (∀ i, joint π x i = joint π y i) ↔ jointKernel T π (G.mul x (G.inv y))) :=
  ⟨jointKernel_normal ep, fun x y i => (ep i).map_mul x y,
    joint_onto hs ep dist, joint_kernel T π, joint_fibers ep⟩

end

end SWP.SimpleQuotients
