import SWP.S06FactorActions.Schedules.Schedule

/-! # Coordinate kernels in one orbit -/

namespace SWP.OrbitAction
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi NonabelianSimple)
variable {n m b k d s r : Nat} {G : FinGroup n} {T : FinGroup m} {Q : FinGroup r}
  {H L : Fin n → Prop} {π : Fin b → Fin n → Fin m} {x g h : Fin n} {i j u : Fin b}
  {f : Fin n → Fin r}

/-- Conjugation by g carries the kernel at i onto that at j. -/
def Sends (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin b → Fin n → Fin m) (g : Fin n) (i j : Fin b) :=
  ∀ x, H x → (π j (conjugate G g x) = T.one ↔ π i x = T.one)

structure Coordinates (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin b → Fin n → Fin m) : Prop where
  normal : NormalIn G Whole H
  simple : NonabelianSimple T
  onto : ∀ i, Onto G H T (π i)
  distinct : ∀ i j, (∀ x, H x → (π i x = T.one ↔ π j x = T.one)) → i = j
  closed : ∀ g i, ∃ j, Sends G H T π g i j
  orbit : ∀ i j, ∃ g, Sends G H T π g i j

theorem Coordinates.joint [DecidablePred H] (p : Coordinates G H T π)
    (z : Fin b → Fin m) : ∃ x, H x ∧ ∀ i, π i x = z i := by
  obtain ⟨B,a,c,w,hom⟩ := subgroup p.normal.group
  let ρ := fun i y => π i (a y)
  have epi (i) : Epi B T (ρ i) := by
    constructor
    · intro x y
      unfold ρ
      rw [hom,(p.onto i).mul _ _ (w.valid x) (w.valid y)]
    intro t
    obtain ⟨x,hx,rfl⟩ := (p.onto i).surj t
    exact ⟨c x,congrArg (π i) (w.decode x hx)⟩
  have dist : SimpleQuotients.DistinctKernels (d:=fun _ : Fin b => m) (fun _ => T) ρ := by
    intro i j ne eq
    apply ne
    apply p.distinct
    intro x hx
    rw [← w.decode x hx]
    exact eq _
  obtain ⟨y,e⟩ := SimpleQuotients.joint_onto (fun _ => p.simple) epi dist z
  exact ⟨_,w.valid y,e⟩

theorem Coordinates.conj (p : Coordinates G H T π) (g) :
    Schedule.Maps G H G H (conjugate G g) :=
  Schedule.conjugation (whole_subgroup G) p.normal trivial

theorem Sends.unique (p : Coordinates G H T π) (a : Sends G H T π g i j)
    (c : Sends G H T π g i u) : j = u := by
  apply p.distinct
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (p.conj g).onto _ hy
  exact (a x hx).trans (c x hx).symm

theorem Sends.comp (p : Coordinates G H T π) (a : Sends G H T π h i j)
    (c : Sends G H T π g j u) : Sends G H T π (G.mul g h) i u := by
  intro x hx
  rw [conjugate_mul]
  exact (c _ ((p.conj _).into _ hx)).trans (a x hx)

theorem points (p : Coordinates G H T π) :
    ∃ F : Action G b, (∀ g i, Sends G H T π g i (F.act g i)) ∧ Blocks.Transitive F := by
  obtain ⟨act,q⟩ := CosetWords.finite_selection (fun g (a : Fin b → Fin b) => ∀ i, Sends G H T π g i (a i))
    (fun g => CosetWords.finite_selection _ (p.closed g))
  have one (i) : act G.one i = i :=
    Sends.unique p (q _ _) (fun x _ => by rw [conjugate_one])
  have mul (g h i) : act (G.mul g h) i = act g (act h i) :=
    Sends.unique p (q _ _) (Sends.comp p (q _ _) (q _ _))
  refine ⟨⟨act,one,mul⟩,q,?_⟩
  intro i j
  obtain ⟨g,hg⟩ := p.orbit i j
  exact ⟨g,Sends.unique p (q _ _) hg⟩

/-! ## Transport between coordinate groups -/

def Carries (G : FinGroup n) (H : Fin n → Prop) (_T : FinGroup m)
    (π : Fin b → Fin n → Fin m) (g : Fin n) (i j : Fin b) (a : Fin m → Fin m) :=
  ∀ x, H x → a (π i x) = π j (conjugate G g x)

theorem label (p : Coordinates G H T π) (sends : Sends G H T π g i j) :
    ∃ a, Outer.Auto T a ∧ Carries G H T π g i j a := by
  have a : Schedule.Maps G H T Whole (π i) :=
    ⟨p.normal.group,whole_subgroup _,(p.onto i).mul,fun _ _ => trivial,
      fun z _ => (p.onto i).surj z⟩
  have q := (p.conj g).pull (p.onto j)
  obtain ⟨u,onto,eq⟩ := a.descend q (fun x hx => (sends x hx).mpr)
  have hom : Hom T Whole T u := onto.mul
  have ker (z) (h : u z = T.one) : z = T.one := by
    obtain ⟨x,hx,rfl⟩ := (p.onto i).surj z
    exact (sends x hx).mp ((eq x hx).symm.trans h)
  refine ⟨u,⟨fun x y => hom x y trivial trivial,?_,?_⟩,eq⟩
  · intro y z e
    apply (SimpleQuotients.ratio_one _ _ _).mp
    apply ker
    rw [hom _ _ trivial trivial,hom.inv (whole_subgroup T) trivial,e,T.mul_inv]
  intro y
  obtain ⟨x,_,e⟩ := onto.surj y
  exact ⟨x,e⟩

/-- σ g i acts from the source coordinate i to the destination F(g)i.
The last law is the multiplication law in the wreath product. -/
structure Wreath (G : FinGroup n) (T : FinGroup m) (F : Action G b)
    (σ : Fin n → Fin b → Fin m → Fin m) : Prop where
  auto : ∀ g i, Outer.Auto T (σ g i)
  one : ∀ i z, σ G.one i z = z
  mul : ∀ g h i z, σ (G.mul g h) i z = σ g (F.act h i) (σ h i z)

def Realizes (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m)
    (π : Fin b → Fin n → Fin m) (F : Action G b) (σ : Fin n → Fin b → Fin m → Fin m) :=
  ∀ g i, Carries G H T π g i (F.act g i) (σ g i)

theorem action (p : Coordinates G H T π) : ∃ F : Action G b, ∃ σ,
    Wreath G T F σ ∧ Realizes G H T π F σ ∧ Blocks.Transitive F := by
  obtain ⟨F,sends,tr⟩ := points p
  obtain ⟨σ,e⟩ := CosetWords.finite_selection (fun g (c : Fin b → Fin m → Fin m) =>
      ∀ i, Outer.Auto T (c i) ∧ Carries G H T π g i (F.act g i) (c i))
    (fun g => CosetWords.finite_selection _ (fun i => label p (sends g i)))
  have law : Realizes G H T π F σ := fun g i => (e g i).2
  refine ⟨F,σ,⟨fun g i => (e g i).1,?_,?_⟩,law,tr⟩
  · intro i z
    obtain ⟨x,hx,rfl⟩ := (p.onto i).surj z
    rw [law _ _ _ hx,conjugate_one,F.one]
  intro g h i z
  obtain ⟨x,hx,rfl⟩ := (p.onto i).surj z
  rw [law _ _ _ hx,law _ _ _ hx,law _ _ _ ((p.conj h).into _ hx),conjugate_mul,F.mul]

section

/-! ## One assignment detects the entire coordinate orbit -/

/-- Vanishing of the assignment kernel on the indicated coordinate. -/
def Kills (H : Fin n → Prop) (Q : FinGroup r) (f : Fin n → Fin r)
    (T : FinGroup m) (p : Fin n → Fin m) :=
  ∀ x, H x → f x = Q.one → p x = T.one

variable {size : Fin s → Nat} {D : ∀ a, FinGroup (size a)} {q : ∀ a, Fin n → Fin (size a)}

structure Family (G : FinGroup n) (D : ∀ a : Fin s, FinGroup (size a))
    (q : ∀ a, Fin n → Fin (size a)) : Prop where
  ep : ∀ a, Epi G (D a) (q a)
  sep : ∀ x, (∀ a, q a x = (D a).one) → x = G.one

theorem detect [DecidablePred H] (fam : Family G D q) (h : FiniteSubgroup G H)
    (hs : NonabelianSimple T) {p : Fin n → Fin m} (ep : Onto G H T p) :
    ∃ a, Kills H (D a) (q a) T p := by
  let L := fun a => fiber H (q a) (D a).one
  have norm (a) : NormalIn G H (L a) :=
    (show Hom G H (D a) (q a) from fun x y _ _ => (fam.ep a).map_mul x y).normal h
  let P := fun a => ∃ x, L a x ∧ p x ≠ T.one
  let _ : DecidablePred P := fun a => existsDec (fun x => L a x ∧ p x ≠ T.one)
  rcases casesOf (fun a => ¬ P a) with ⟨a,no⟩ | none
  · exact ⟨a,fun x hx e => Decidable.byContradiction
      (fun ne => no ⟨x,⟨hx,e⟩,ne⟩)⟩
  have full (a) : Onto G (L a) T p :=
    (norm a).full h ep hs (Decidable.byContradiction (none a))
  obtain ⟨t,ne⟩ := Coord.nonidentity hs
  obtain ⟨x,_,hx,hp⟩ := intersection_onto h hs ep norm full t
  have u : Hom G H T p := ep.mul
  exact (ne (hp.symm.trans ((congrArg p (fam.sep x (fun a => (hx a).2))).trans (u.one h)))).elim

theorem transport (p : Coordinates G H T π) (ep : Epi G Q f)
    (kill : Kills H Q f T (π i)) (j) : Kills H Q f T (π j) := by
  obtain ⟨g,hg⟩ := p.orbit j i
  intro x hx ex
  apply (hg _ hx).mp
  exact kill _ ((p.conj g).into _ hx) (by rw [ep.conj,ex,conjugate_identity])

theorem choose [DecidablePred H] (p : Coordinates G H T π) (fam : Family G D q)
    (pos : 0 < b) : ∃ a, ∀ i, Kills H (D a) (q a) T (π i) := by
  obtain ⟨a,e⟩ := detect fam p.normal.group p.simple (p.onto ⟨0,pos⟩)
  exact ⟨a,transport p (fam.ep a) e⟩

end

section
open SWP.SimpleQuotients (Image)
variable {ρ : Fin b → Fin r → Fin m}

/-! ## The same coordinate action in the assignment quotient -/

theorem on_image (ep : Epi G Q f) (h : FiniteSubgroup G H) :
    Schedule.Maps G H Q (Image f H) f := by
  have hom : Hom G H Q f := fun x y _ _ => ep.map_mul x y
  exact ⟨h,hom.group h,hom,fun x hx => ⟨x,hx,rfl⟩,fun _ e => e⟩

theorem transfer (p : Coordinates G H T π) (ep : Epi G Q f)
    (law : ∀ i x, H x → ρ i (f x) = π i x) :
    Sends Q (Image f H) T ρ (f g) i j ↔ Sends G H T π g i j := by
  constructor
  · intro a x hx
    rw [← law j _ ((p.conj _).into _ hx),← law i _ hx,ep.conj]
    exact a _ ⟨x,hx,rfl⟩
  rintro a _ ⟨x,hx,rfl⟩
  rw [← ep.conj,law j _ ((p.conj _).into _ hx),law i _ hx]
  exact a _ hx

theorem quotient [DecidablePred H] (p : Coordinates G H T π) (ep : Epi G Q f)
    (kill : ∀ i, Kills H Q f T (π i)) :
    ∃ ρ, Coordinates Q (Image f H) T ρ ∧ ∀ i x, H x → ρ i (f x) = π i x := by
  have mp := on_image ep p.normal.group
  obtain ⟨ρ,h⟩ := CosetWords.finite_selection _ (fun i => mp.descend (p.onto i) (kill i))
  have law (i x) (hx : H x) : ρ i (f x) = π i x := (h i).2 x hx
  have q : Onto G Whole Q f :=
    ⟨fun x y _ _ => ep.map_mul x y,fun y => (Schedule.whole ep).onto _ trivial⟩
  have nrm := p.normal.image (whole_subgroup G) q
  refine ⟨ρ,⟨⟨nrm.1,fun _ _ => trivial,fun y _ z => (nrm.2 y z).mpr⟩,
    p.simple,fun i => (h i).1,?_,?_,?_⟩,law⟩
  · intro i j same
    apply p.distinct
    intro x hx
    rw [← law i x hx,← law j x hx]
    exact same _ ⟨x,hx,rfl⟩
  · intro y i
    obtain ⟨g,rfl⟩ := ep.onto y
    obtain ⟨j,m⟩ := p.closed g i
    exact ⟨j,(transfer p ep law).mpr m⟩
  intro i j
  obtain ⟨g,m⟩ := p.orbit i j
  exact ⟨f g,(transfer p ep law).mpr m⟩

def Through (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (π : Fin b → Fin n → Fin m)
    (Q : FinGroup r) (f : Fin n → Fin r) :=
  ∃ F : Action Q b, ∃ σ, Wreath Q T F σ ∧ Blocks.Transitive F ∧
    ∀ g i, Carries G H T π g i (F.act (f g) i) (σ (f g) i)

theorem through (p : Coordinates G H T π) (ep : Epi G Q f)
    (c : Coordinates Q (Image f H) T ρ) (law : ∀ i x, H x → ρ i (f x) = π i x) :
    Through G H T π Q f := by
  obtain ⟨F,σ,w,a,tr⟩ := action c
  refine ⟨F,σ,w,tr,?_⟩
  intro g i x hx
  rw [← law _ _ hx,a _ _ _ ⟨x,hx,rfl⟩,← ep.conj,law _ _ ((p.conj _).into _ hx)]

end

/-! ## Counting the coordinate tuples inside one transition group -/

theorem count [DecidablePred H] (h : FiniteSubgroup G H)
    (maps : ∀ i, Hom G H T (π i)) (onto : ∀ z : Fin b → Fin m, ∃ x, H x ∧ ∀ i, π i x = z i) :
    m^b ≤ coreCard H := by
  induction b generalizing H with
  | zero => exact card_pos h.1
  | succ b ih =>
    let i := Fin.last b
    have ep : Onto G H T (π i) := by
      refine ⟨maps i,?_⟩
      intro t
      obtain ⟨x,hx,e⟩ := onto (fun _ => t)
      exact ⟨x,hx,e i⟩
    rw [Nat.pow_succ,kernel_order h ep]
    apply Nat.mul_le_mul_right
    apply ih ((maps i).kernel h) (π:=fun j => π j.castSucc)
      (fun j => (maps _).restrict (fun _ a => a.1))
    intro z
    obtain ⟨x,hx,e⟩ := onto (Coord.extend z T.one)
    exact ⟨x,⟨hx,(e i).trans (Coord.extend_last _ _)⟩,
      fun j => (e j.castSucc).trans (Coord.extend_old _ _ _)⟩

theorem Coordinates.size [DecidablePred H] (p : Coordinates G H T π) : m^b ≤ n := by
  have le := card_mono (P:=H) (Q:=Whole) (fun _ _ => trivial)
  rw [card_full (P:=Whole) (fun _ => trivial)] at le
  exact Nat.le_trans (count p.normal.group (fun i => (p.onto i).mul) p.joint) le

theorem at_least_two (hs : NonabelianSimple T) : 2 ≤ m := by
  obtain ⟨z,ne⟩ := Coord.nonidentity hs
  apply Nat.le_of_not_gt
  intro lt
  have e (x : Fin m) : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Nat.lt_of_lt_of_le x.isLt (Nat.le_of_lt_succ lt)))
  exact ne (Fin.ext ((e _).trans (e _).symm))

theorem factorial (k) : period k ≤ 2^(k^2) := by
  have le := Nat.le_trans (Label.factorial_bound (Nat.le_refl k))
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))) k)
  rw [← Nat.pow_mul,← Nat.pow_two] at le
  exact le

theorem Coordinates.bounds [DecidablePred H] (p : Coordinates G H T π)
    {U : Action G k} (faith : Faithful U Whole) :
    2^b ≤ m^b ∧ m^b ≤ period k ∧ period k ≤ 2^(k^2) ∧ b ≤ k^2 := by
  have a := Nat.pow_le_pow_left (at_least_two p.simple) b
  have c := Nat.le_trans p.size (Primitive.faith_order faith)
  exact ⟨a,c,factorial _,Outer.exp_cancel (Nat.le_trans a (Nat.le_trans c (factorial k)))⟩

section
variable {size : Fin s → Nat} {D : ∀ a, FinGroup (size a)} {q : ∀ a, Fin n → Fin (size a)}

/-! ## Lemmas 6.7–6.9, the orbit action and its size -/

/-- All coordinate labels together with the point permutation, on
the full direct product, with the wreath multiplication law. -/
theorem factors [DecidablePred H] (p : Coordinates G H T π) :
    (∀ z : Fin b → Fin m, ∃ x, H x ∧ ∀ i, π i x = z i) ∧
    ∃ F : Action G b, ∃ σ, Wreath G T F σ ∧ Realizes G H T π F σ ∧ Blocks.Transitive F :=
  ⟨p.joint,action p⟩

/-- Both the action and the individual coordinates factor through
the same assignment. -/
theorem assignment [DecidablePred H] (p : Coordinates G H T π) (fam : Family G D q)
    (pos : 0 < b) : ∃ a, Through G H T π (D a) (q a) ∧
    ∃ ρ, Coordinates (D a) (SimpleQuotients.Image (q a) H) T ρ ∧ ∀ i x, H x → ρ i (q a x) = π i x := by
  obtain ⟨a,kill⟩ := choose p fam pos
  obtain ⟨ρ,c,e⟩ := quotient p (fam.ep a) kill
  exact ⟨a,through p (fam.ep a) c e,ρ,c,e⟩

theorem orbit_size [DecidablePred H] (p : Coordinates G H T π) (fam : Family G D q)
    (pos : 0 < b) (U : ∀ a, Action (D a) k) (faith : ∀ a, Faithful (U a) Whole) :
    2^b ≤ m^b ∧ m^b ≤ period k ∧ period k ≤ 2^(k^2) ∧ b ≤ k^2 := by
  obtain ⟨a,_,ρ,c,_⟩ := assignment p fam pos
  exact c.bounds (faith a)

end

end SWP.OrbitAction
