import SWP.S03GroupWords.Classical.Minimal
import SWP.S03GroupWords.Permutations.QuotientActions

/-! # Subnormal chains, intersection with subgroups and projection -/

namespace SWP.Subnormal
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Image Normal Epi)
variable {n m l b k : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l}
  {H K L : Fin n → Prop} {f : Fin n → Fin m} {π : Fin b → Fin l → Fin n}

inductive Chain (G : FinGroup n) (H : Fin n → Prop) : (Fin n → Prop) → Prop
  | top : Chain G H H
  | step {K L : Fin n → Prop} : Chain G H K → NormalIn G K L → Chain G H L

theorem Chain.sub (h : Chain G H L) : ∀ x, L x → H x := by
  induction h with
  | top => exact fun _ hx => hx
  | step _ norm ih => exact fun x hx => ih x (norm.sub x hx)

theorem Chain.group (h : Chain G H L) (hh : FiniteSubgroup G H) : FiniteSubgroup G L := by
  cases h with
  | top => exact hh
  | step _ norm => exact norm.group

theorem Chain.trans (h : Chain G H K) (t : Chain G K L) : Chain G H L := by
  induction t with
  | top => exact h
  | step _ norm ih => exact ih.step norm

theorem same (hh : FiniteSubgroup G H) (eq : ∀ x, L x ↔ H x) : NormalIn G H L := by
  refine ⟨⟨(eq _).mpr hh.1,?_,?_⟩,fun x => (eq x).mp,?_⟩
  · exact fun x y hx hy => (eq _).mpr (hh.2.1 x y ((eq _).mp hx) ((eq _).mp hy))
  · exact fun x hx => (eq _).mpr (hh.2.2 x ((eq _).mp hx))
  · exact fun g hg x hx => (eq _).mpr ((normal_self hh).stable g hg x ((eq _).mp hx))

theorem Chain.change (h : Chain G H L) (hh : FiniteSubgroup G H)
    (eq : ∀ x, K x ↔ L x) : Chain G H K :=
  h.step (same (h.group hh) eq)

theorem intersection (hh : FiniteSubgroup G H) (hk : FiniteSubgroup G K) :
    FiniteSubgroup G (fun x => H x ∧ K x) :=
  ⟨⟨hh.1,hk.1⟩,fun x y hx hy => ⟨hh.2.1 x y hx.1 hy.1,hk.2.1 x y hx.2 hy.2⟩,
    fun _ hx => ⟨hh.2.2 _ hx.1,hk.2.2 _ hx.2⟩⟩

theorem Chain.meet (h : Chain G H L) (hk : FiniteSubgroup G K) (sub : ∀ x, K x → H x) :
    Chain G K (fun x => L x ∧ K x) := by
  induction h with
  | top => exact .step .top (same hk (fun x => ⟨And.right,fun hx => ⟨sub _ hx,hx⟩⟩))
  | step _ norm ih =>
    exact ih.step ⟨intersection norm.group hk,fun x hx => ⟨norm.sub x hx.1,hx.2⟩,
      fun g hg x hx => ⟨norm.stable _ hg.1 _ hx.1,(normal_self hk).stable g hg.2 x hx.2⟩⟩

theorem Chain.inside (h : Chain G Whole L) (hk : FiniteSubgroup G K) (sub : ∀ x, L x → K x) :
    Chain G K L :=
  (h.meet hk (fun _ _ => trivial)).change hk (fun _ => ⟨fun hx => ⟨hx,sub _ hx⟩,And.left⟩)

theorem map_normal (hh : FiniteSubgroup G H) (norm : NormalIn G H L) (hom : Hom G H T f) :
    NormalIn T (Image f H) (Image f L) := by
  refine ⟨(hom.restrict norm.sub).group norm.group,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,norm.sub x hx,rfl⟩
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,norm.stable g hg x hx,hom.conj hh hg (norm.sub x hx)⟩

theorem Chain.map (h : Chain G H L) (hh : FiniteSubgroup G H) (hom : Hom G H T f) :
    Chain T (Image f H) (Image f L) := by
  induction h with
  | top => exact .top
  | step h norm ih => exact ih.step (map_normal (h.group hh) norm (hom.restrict h.sub))

theorem Chain.onto (h : Chain G H L) (hh : FiniteSubgroup G H) (ep : Onto G H T f) :
    Chain T Whole (Image f L) := by
  have base : Chain T Whole (Image f H) := .step .top
    (same (whole_subgroup T) (fun y => ⟨fun _ => trivial,fun _ => ep.surj y⟩))
  exact base.trans (h.map hh ep.mul)

theorem Chain.full (h : Chain G Whole L) (simple : Powers.Simple G) (live : Minimal.Live G L) :
    ∀ x, L x := by
  induction h with
  | top => exact fun _ => trivial
  | step _ norm ih =>
    obtain ⟨y,hy,ne⟩ := live
    have all := ih ⟨y,norm.sub y hy,ne⟩
    exact simple _ (SimpleQuotients.normal_of_closed _ _ norm.group
      (fun g => norm.stable g (all g))) ⟨y,hy,ne⟩

section
variable {p : Fin l → Fin n} {a : Fin k → Fin l} {D : FinGroup k} {X : Fin l → Prop}

/-! ## Subnormal projections under a change of table -/

structure Projection (V : FinGroup l) (G : FinGroup n) (p : Fin l → Fin n) : Prop where
  hom : KernelTests.Hom V G p
  chain : Chain G Whole (Image p Whole)

structure Power (V : FinGroup l) (G : FinGroup n) (π : Fin b → Fin l → Fin n) : Prop where
  proj : ∀ i, Projection V G (π i)
  sep : Coord.Separates V G π

theorem Projection.reindex {q : Fin k → Fin n} (h : Projection V G p)
    (hom : KernelTests.Hom D G q) (eq : ∀ y, Image q Whole y ↔ Image p Whole y) :
    Projection D G q := ⟨hom,h.chain.change (whole_subgroup _) eq⟩

theorem Projection.restrict (h : Projection V G p) (norm : Normal V X)
    (inc : KernelTests.Hom D V a) (image : ∀ x, X x ↔ ∃ i, a i = x) :
    Projection D G (fun i => p (a i)) := by
  have normal : NormalIn V Whole X :=
    ⟨norm.1,fun _ _ => trivial,fun g _ x => (norm.2 g x).mpr⟩
  have mp : Hom V Whole G p := fun x y _ _ => h.hom x y
  have inside := h.chain.step (map_normal (whole_subgroup V) normal mp)
  refine ⟨fun x y => (congrArg p (inc x y)).trans (h.hom _ _),inside.change (whole_subgroup G) ?_⟩
  intro y
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨a i,(image _).mpr ⟨i,rfl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,rfl⟩ := (image _).mp hx
    exact ⟨i,trivial,rfl⟩

theorem Projection.post (h : Projection V G p) (hh : FiniteSubgroup G H)
    (inside : ∀ x, H (p x)) (ep : Onto G H T f) :
    Projection V T (fun x => f (p x)) := by
  have e := (h.chain.inside hh (by rintro _ ⟨x,_,rfl⟩; exact inside x)).onto hh ep
  refine ⟨fun x y => (congrArg f (h.hom x y)).trans (ep.mul _ _ (inside x) (inside y)),
    e.change (whole_subgroup T) ?_⟩
  intro y
  exact ⟨fun ⟨x,_,eq⟩ => ⟨p x,⟨x,trivial,rfl⟩,eq⟩,fun ⟨_,⟨x,_,rfl⟩,eq⟩ => ⟨x,trivial,eq⟩⟩

theorem Projection.quotient (h : Projection V G p) (ep : Epi G T f) :
    Projection V T (fun x => f (p x)) := by
  apply h.post (whole_subgroup G) (fun _ => trivial)
  refine ⟨fun x y _ _ => ep.map_mul x y,?_⟩
  intro t
  obtain ⟨x,e⟩ := ep.onto t
  exact ⟨x,trivial,e⟩

theorem Projection.conj (h : Projection V G p) (g : Fin n) :
    Projection V G (fun x => conjugate G g (p x)) :=
  h.quotient ⟨conjugate_product G g,fun t => ⟨conjugate G (G.inv g) t,by
    rw [← conjugate_mul,G.mul_inv,conjugate_one]⟩⟩

theorem Projection.full (h : Projection V G p) (simple : Powers.Simple G)
    (active : ∃ x, p x ≠ G.one) : Epi V G p := by
  obtain ⟨x,hx⟩ := active
  have all := h.chain.full simple ⟨_,⟨x,trivial,rfl⟩,hx⟩
  refine ⟨h.hom,?_⟩
  intro y
  obtain ⟨z,_,e⟩ := all y
  exact ⟨z,e⟩

theorem Power.restrict (h : Power V G π) (norm : Normal V X)
    (inc : KernelTests.Hom D V a) (inj : ∀ x y, a x = a y → x = y)
    (image : ∀ x, X x ↔ ∃ i, a i = x) :
    Power D G (fun i x => π i (a x)) :=
  ⟨fun i => (h.proj i).restrict norm inc image,
    fun _ hx => inj _ _ ((h.sep _ hx).trans inc.one.symm)⟩

end

section
variable {a : Fin l → Fin n} {d : Fin n → Fin l}

/-! ## A numbered exact sequence for every decidable normal subgroup -/

structure Exact (G : FinGroup n) (T : FinGroup m) (V : FinGroup l)
    (f : Fin n → Fin m) (a : Fin l → Fin n) (d : Fin n → Fin l) : Prop where
  epi : Epi G T f
  num : Numbering (fun x => f x = T.one) a d
  inc : KernelTests.Hom V G a

namespace Exact
variable (h : Exact G T V f a d)
include h

theorem range (x : Fin n) : f x = T.one ↔ ∃ i, a i = x :=
  ⟨fun e => ⟨_,h.num.decode x e⟩,fun ⟨i,eq⟩ => eq ▸ h.num.valid i⟩

theorem count : n = l*m := by
  have ep : Onto G Whole T f :=
    ⟨fun x y _ _ => h.epi.map_mul x y,fun t => by
      obtain ⟨x,hx⟩ := h.epi.onto t
      exact ⟨x,trivial,hx⟩⟩
  have eq := kernel_order (whole_subgroup G) ep
  rw [card_full (P:=Whole) (fun _ => trivial)] at eq
  have e : coreCard (fiber Whole f T.one) = l := by
    have le := card_inj (H:=fiber Whole f T.one) (B:=Whole) d (fun _ _ => trivial)
      (fun x y hx hy he => (h.num.decode x hx.2).symm.trans
        ((congrArg a he).trans (h.num.decode y hy.2)))
    have ge := card_inj (H:=Whole) (B:=fiber Whole f T.one) a
      (fun i _ => ⟨trivial,h.num.valid i⟩) (fun i j _ _ => h.num.inj i j)
    rw [card_full (P:=Whole) (fun _ => trivial)] at le ge
    exact Nat.le_antisymm le ge
  exact eq.trans (congrArg (fun k => k*m) e)

theorem inverse : Onto G (fun x => f x = T.one) V d := by
  refine ⟨?_,fun t => ⟨a t,h.num.valid t,h.num.encode t⟩⟩
  intro x y hx hy
  apply h.num.inj
  have mem : f (G.mul x y) = T.one := by rw [h.epi.map_mul,hx,hy,T.one_mul]
  rw [h.num.decode _ mem,h.inc,h.num.decode _ hx,h.num.decode _ hy]

end Exact

theorem quotient [DecidablePred H] (h : Normal G H) :
    ∃ m, ∃ T : FinGroup m, ∃ f, Epi G T f ∧ ∀ x, f x = T.one ↔ H x := by
  obtain ⟨c,cos,onto⟩ := numbered_cosets h.1
  obtain ⟨A,law⟩ := coset_action cos onto
  obtain ⟨m,p,s,e⟩ := Split.classes (Split.agreement A)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt)
  refine ⟨m,Split.table e,p,Split.induced_onto e,?_⟩
  intro g
  have key (x) : A.act g (c x) = c x ↔ H g := by
    rw [law]
    refine Iff.trans (show _ ↔ c x = c (G.mul x (G.inv g)) from ⟨Eq.symm,Eq.symm⟩) ?_
    refine Iff.trans (cos x _) ?_
    rw [inv_mul_rev,inv_inv,← G.mul_assoc]
    exact h.2 x g
  change p g = p G.one ↔ _
  refine Iff.trans (e.same _ _) ?_
  constructor
  · intro agree
    exact (key G.one).mp ((agree _).trans (A.one _))
  · intro hg i
    obtain ⟨x,rfl⟩ := onto i
    exact ((key x).mpr hg).trans (A.one _).symm

theorem make_exact [DecidablePred H] (h : Normal G H) :
    ∃ m, ∃ T : FinGroup m, ∃ V : FinGroup (coreCard H), ∃ f a d,
      Exact G T V f a d ∧ ∀ x, f x = T.one ↔ H x := by
  obtain ⟨m,T,f,ep,e⟩ := quotient h
  obtain ⟨V,a,d,u,inc⟩ := subgroup h.1
  exact ⟨m,T,V,f,a,d,⟨ep,⟨fun i => (e _).mpr (u.valid i),
    fun x hx => u.decode x ((e x).mp hx),u.encode⟩,inc⟩,e⟩

end

/-! ## Splitting off the joint image of a family of projections -/

def Kernel (G : FinGroup n) (π : Fin b → Fin l → Fin n) (x : Fin l) :=
  ∀ i, π i x = G.one

instance decKernel (G : FinGroup n) (π : Fin b → Fin l → Fin n) : DecidablePred (Kernel G π) :=
  fun x => inferInstanceAs (Decidable (∀ i, π i x = G.one))

theorem joint_normal (h : ∀ i, Projection V G (π i)) : Normal V (Kernel G π) := by
  apply SimpleQuotients.normal_of_closed
  · refine ⟨fun i => (h i).hom.one,?_,?_⟩
    · intro x y hx hy i
      rw [(h i).hom,hx i,hy i,G.one_mul]
    · intro x hx i
      rw [(h i).hom.inv,hx i,inv_one]
  · intro g x hx i
    rw [(h i).hom.conj,hx i,conjugate_identity]

theorem factor_image (h : ∀ i, Projection V G (π i)) {p : Fin l → Fin m}
    (ep : Epi V T p) (ker : ∀ x, p x = T.one ↔ Kernel G π x) :
    ∃ ρ : Fin b → Fin m → Fin n, Power T G ρ ∧ ∀ i x, ρ i (p x) = π i x := by
  obtain ⟨s,u⟩ := CosetWords.finite_selection _ ep.onto
  have same (x y) (e : p x = p y) (i) : π i x = π i y := by
    have mem : p (V.mul x (V.inv y)) = T.one := by
      rw [ep.map_mul,ep.inv,e,T.mul_inv]
    have eq := (ker _).mp mem i
    rw [(h i).hom,(h i).hom.inv] at eq
    exact (SimpleQuotients.ratio_one _ _ _).mp eq
  let ρ := fun i t => π i (s t)
  have law (i x) : ρ i (p x) = π i x := same _ _ (u _) _
  refine ⟨ρ,⟨?_,?_⟩,law⟩
  · intro i
    apply (h i).reindex
    · intro x y
      obtain ⟨x,rfl⟩ := ep.onto x
      obtain ⟨y,rfl⟩ := ep.onto y
      rw [← ep.map_mul,law,law,law,(h i).hom]
    · intro y
      exact ⟨fun ⟨t,_,e⟩ => ⟨s t,trivial,e⟩,fun ⟨x,_,e⟩ => ⟨p x,trivial,(law i x).trans e⟩⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := ep.onto y
    exact (ker x).mpr (fun i => (law i x).symm.trans (hy i))

theorem joint_image (h : ∀ i, Projection V G (π i)) :
    ∃ m k, ∃ T : FinGroup m, ∃ D : FinGroup k, ∃ p a d,
      Exact V T D p a d ∧ (∀ x, p x = T.one ↔ Kernel G π x) ∧
      ∃ ρ : Fin b → Fin m → Fin n, Power T G ρ := by
  obtain ⟨m,T,D,p,a,d,ex,ker⟩ := make_exact (joint_normal h)
  obtain ⟨ρ,pow,_⟩ := factor_image h ex.epi ker
  exact ⟨m,_,T,D,p,a,d,ex,ker,ρ,pow⟩

section

/-! ## Indexing the disjoint union and product of two finite sets -/

variable {t : Nat}

theorem join {X : Type} (p : Fin b → X) (q : Fin t → X) :
    ∃ f : Fin (b+t) → X, (∀ i, ∃ j, f j = p i) ∧ (∀ i, ∃ j, f j = q i) := by
  induction t with
  | zero => exact ⟨p,fun i => ⟨i,rfl⟩,fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨f,left,right⟩ := ih (fun j => q j.castSucc)
    refine ⟨Coord.extend f (q (Fin.last t)),?_,?_⟩
    · intro i
      obtain ⟨j,e⟩ := left i
      exact ⟨j.castSucc,(Coord.extend_old _ _ _).trans e⟩
    · intro i
      rcases Coord.split i with rfl | ⟨a,rfl⟩
      · exact ⟨_,Coord.extend_last _ _⟩
      · obtain ⟨j,e⟩ := right a
        exact ⟨j.castSucc,(Coord.extend_old _ _ _).trans e⟩

theorem grid (b t : Nat) :
    ∃ z : Fin (b*t) → Fin b × Fin t, ∀ i j, ∃ a, z a = (i,j) := by
  induction b with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ b ih =>
    rw [Nat.succ_mul]
    obtain ⟨z,onto⟩ := ih
    obtain ⟨f,p,q⟩ := join (fun a => ((z a).1.castSucc,(z a).2)) (fun j : Fin t => (Fin.last b,j))
    refine ⟨f,?_⟩
    intro i j
    rcases Coord.split i with rfl | ⟨k,rfl⟩
    · exact q j
    · obtain ⟨a,e⟩ := onto k j
      obtain ⟨u,d⟩ := p a
      exact ⟨u,by rw [d,e]⟩

end

end SWP.Subnormal
