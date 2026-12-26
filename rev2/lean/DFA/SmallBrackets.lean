import DFA.SimpleAxes
import DFA.ClassDiameter

/-!
# Finding a short element with a small conjugacy class

A simple quotient of a normal subgroup need not be a quotient
of the whole group. Commuting a Schreier generator with an original
generator produces a short nontrivial letter in each such quotient.
The conjugacy class is controlled in one ambient coordinate.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Sampling DiameterProof

variable {G H T I : Type} [Group G] [Group H] [Group T]
  {S : Set H} {M : Subgroup H} [M.Normal] {Y : Set M} {m n r D c : ℕ}

def delta (s : H) (x : M) : M := (MulAut.conjNormal s) x * x⁻¹

lemma delta_coe (s : H) (x : M) : (delta s x).val=⁅s,x.val⁆ := rfl

def changes (S : Set H) (Y : Set M) := {z : M | ∃ s∈S, ∃ x∈Y, delta s x=z}

lemma fixed_all (gen : Subgroup.closure S=⊤) (sub : Subgroup.closure Y=⊤)
    (p : M →* T) (zero : ∀ z ∈ changes S Y, p z=1) (g : H) :
    ∀ x : M, p (MulAut.conjNormal g x) = p x := by
  have mem : g∈Subgroup.closure S := gen.ge (Subgroup.mem_top _)
  induction mem using Subgroup.closure_induction with
  | mem s hs =>
    have same : Set.EqOn (p.comp (MulAut.conjNormal (H:=M) s).toMonoidHom) p Y := by
      intro x hx
      have e := zero _ ⟨s,hs,x,hx,rfl⟩
      rw [delta,map_mul,map_inv,mul_inv_eq_one] at e
      exact e
    exact fun x => MonoidHom.eqOn_closure same (sub.ge (Subgroup.mem_top x))
  | one => intro x; rw [map_one,MulAut.one_apply]
  | mul u v _ _ a b => intro x; rw [map_mul,MulAut.mul_apply,a,b]
  | inv u _ h =>
    intro x
    have eq := h (MulAut.conjNormal u⁻¹ x)
    rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply,eq_comm] at eq

lemma change_letter (gen : Subgroup.closure S=⊤) (sub : Subgroup.closure Y=⊤)
    (p : M →* T) (onto : Surjective p) (na : Nonabelian T) :
    ∃ z∈changes S Y, p z≠1 := by
  by_contra! all
  obtain ⟨u,v,ne⟩ := na
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  have e := fixed_all gen sub p all x.val y
  change p (x*y*x⁻¹)=p y at e
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at e
  exact ne e

lemma change_cost {z : M} (h : z∈changes S (schreier S M m)) :
    Sampling.Cost S (4*(2*m+1)) z.val := by
  obtain ⟨s,hs,x,hx,rfl⟩ := h
  change Sampling.Cost S (2*m+1) x.val at hx
  exact (((Sampling.Cost.letter hs).conjugate hx).mul hx.inv).weaken (by omega)

lemma class_le [Fintype G] [Fintype T] {H : Type} [Group H] (p : H →* G) (q : H →* T)
    (onto : Surjective q) (ker : p.ker≤q.ker) (x : H) :
    Fintype.card (conjugates (q x)) ≤ Fintype.card (conjugates (p x)) := by
  have pre (y : conjugates (q x)) : ∃ u, q (u*x*u⁻¹)=y.val := by
    obtain ⟨a,h⟩ := y.property
    obtain ⟨u,rfl⟩ := onto a
    exact ⟨u,by rw [map_mul,map_mul,map_inv,h]⟩
  choose u hu using pre
  let lift (y : conjugates (q x)) : conjugates (p x) :=
    ⟨p (u y*x*(u y)⁻¹),p (u y),by rw [map_mul,map_mul,map_inv]⟩
  apply Fintype.card_le_of_injective lift
  intro a b eq
  have e : p (u a*x*(u a)⁻¹)=p (u b*x*(u b)⁻¹) := congrArg Subtype.val eq
  have h := MonoidHom.mem_ker.mp (ker (MonoidHom.mem_ker.mpr
    (show p ((u a*x*(u a)⁻¹)*(u b*x*(u b)⁻¹)⁻¹)=1 by rw [map_mul,map_inv,e,mul_inv_cancel])))
  rw [map_mul,map_inv,hu,hu,mul_inv_eq_one] at h
  exact Subtype.ext h

variable [Fintype H] [Fintype G] [Fintype I]

structure Small (S : Set H) (p : I → H →* G) (D : ℕ) : Prop where
  joint : ∀ x, (∀ i, p i x=1) → x=1
  gen : Subgroup.closure S=⊤
  cls : ∀ i, ∀ s∈S, ∀ x, Fintype.card (conjugates (p i ⁅s,x⁆)) ≤ D

def alphabet (S : Set H) (M : Subgroup H) [M.Normal] (m : ℕ) :=
  schreier S M m ∪ changes S (schreier S M m)

def simplePrice (r D : ℕ) := ClassWalk.bound D r*(2*D+1)

variable {p : I → H →* G}

theorem cheap_quotient [Fintype T] [IsSimpleGroup T]
    (cap : Fintype.card H≤2^r) (small : Small S p D)
    (gen : Subgroup.closure (schreier S M m)=⊤) (q : M →* T)
    (onto : Surjective q) (na : Nonabelian T) :
    Diameter (q '' alphabet S M m) (simplePrice r D) ∧
      ClassDiameter T (simplePrice r D) := by
  obtain ⟨i,k⟩ := coordinate (fun i => (p i).comp M.subtype)
    (fun x h => Subtype.ext (small.joint x.val h)) q onto na
  obtain ⟨z,hz,ne⟩ := change_letter small.gen gen q onto na
  have short : Fintype.card (conjugates (q z)) ≤ D := by
    apply (class_le _ q onto k z).trans
    obtain ⟨s,hs,x,_,rfl⟩ := hz
    exact small.cls i s hs _
  have l : Fintype.card T≤2^r :=
    (Fintype.card_le_of_surjective _ onto).trans
      ((Fintype.card_le_of_injective _ M.subtype_injective).trans cap)
  have full : Subgroup.closure (q '' alphabet S M m)=⊤ :=
    Subdirect.image_full (top_unique (gen.ge.trans (Subgroup.closure_mono Set.subset_union_left)))
      q onto
  have all := ClassWalk.all_classes na ne l short
  refine ⟨?_,fun y hy => (all y hy).weaken (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
  intro x
  apply Sampling.Cost.bind (d:=2*D+1) (all (q z) ne x)
  rintro _ ⟨g,rfl⟩
  obtain ⟨v,cv,e⟩ := orbit_length full (Set.Subset.refl (conjugates (q z))) g
  rw [← e]
  exact (cv.weaken short).conjugate (.letter ⟨z,Or.inr hz,rfl⟩)

def halfPrice (r D : ℕ) := 1+8*productCost r (simplePrice r D)

theorem simple_step (cap : Fintype.card H≤2^r)
    (small : Small S p D) (h : Covers S M n) :
    Covers S (rest M) (n*halfPrice r D) := by
  obtain ⟨m,l,short⟩ := h
  have gen := schreier_generates small.gen short
  let d := simplePrice r D
  let U := alphabet S M m
  have marked : Marking U (fun i : Keys M => proj i) d := by
    apply marking (top_unique (gen.ge.trans (Subgroup.closure_mono Set.subset_union_left)))
    · exact fun i => (cheap_quotient cap small gen _ (rep i).onto (rep i).na).1
    exact fun i => (cheap_quotient cap small gen _ (rep i).onto (rep i).na).2
  have e : ∀ z∈U, Sampling.Cost S (4*(2*m+1)) z.val := by
    rintro z (hz|hz)
    · exact Sampling.Cost.weaken hz (Nat.le_mul_of_pos_left _ (by decide : 0<4))
    exact change_cost hz
  have size := (Fintype.card_le_of_injective _ M.subtype_injective).trans cap
  refine ⟨m+productCost r d*(4*(2*m+1)),?_,fun x => ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ l)
    unfold halfPrice d
    exact le_of_eq (by ring)
  obtain ⟨v,cv,hv⟩ := short x
  let w : M := ⟨_,hv⟩
  obtain ⟨y,cy,hy⟩ := match_all size marked w
  have u : Sampling.Cost S (productCost r d*(4*(2*m+1))) y.val :=
    (cy.project M.subtype).bind (by rintro _ ⟨z,hz,rfl⟩; exact e z hz)
  refine ⟨v*y.val,cv.mul u,?_⟩
  rw [mul_inv_rev,mul_assoc]
  exact ⟨_,hy,rfl⟩

end
end DFA.Revision.Series
