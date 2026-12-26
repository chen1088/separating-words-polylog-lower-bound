import SWP.S06FactorActions.Models.RootCentralUnit

/-! # Group operations in arbitrary finite numberings -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}

section
variable {U V : Type} [Group U] [Group V] {T : FinGroup m} {J K : Subgroup U}
open scoped commutatorElement

namespace index

variable (u : U ≃ Fin n) (v : V ≃ Fin d)

@[simp] theorem one : u.symm (transportGroup u).one = 1 := u.symm_apply_apply _

@[simp] theorem mul (i j) :
    u.symm ((transportGroup u).mul i j) = u.symm i * u.symm j := u.symm_apply_apply _

@[simp] theorem inv (i) :
    u.symm ((transportGroup u).inv i) = (u.symm i)⁻¹ := u.symm_apply_apply _

@[simp] theorem conj (i j) :
    u.symm (conjugate (transportGroup u) i j) = u.symm i * u.symm j * (u.symm i)⁻¹ := by
  rw [conjugate,mul,mul,inv]

@[simp] theorem comm (i j) :
    u.symm (SimpleQuotients.comm (transportGroup u) i j) = ⁅u.symm i,u.symm j⁆ := by
  rw [SimpleQuotients.comm,mul,conj,inv,commutatorElement_def]

theorem epi (f : U →* V) (surj : Function.Surjective f) :
    SimpleQuotients.Epi (transportGroup u) (transportGroup v) (fun i => v (f (u.symm i))) := by
  constructor
  · intro x y
    apply v.symm.injective
    simp
  intro i
  obtain ⟨x,h⟩ := surj (v.symm i)
  exact ⟨u x,by simp only [u.symm_apply_apply,h,v.apply_symm_apply]⟩

theorem subgroup (K : Subgroup U) :
    FiniteSubgroup (transportGroup u) (fun i => u.symm i ∈ K) := by
  refine ⟨?_,fun x y a b => ?_,fun x a => ?_⟩
  · dsimp only; rw [one]; exact K.one_mem
  · dsimp only; rw [mul]; exact K.mul_mem a b
  dsimp only; rw [inv]; exact K.inv_mem a

theorem soluble (le : K ≤ J) (ab : ⁅J,J⁆ ≤ K) :
    Pairing.SolubleOver (transportGroup u) (fun i => u.symm i ∈ K) (fun i => u.symm i ∈ J) := by
  refine .next (subgroup u K) (fun _ a => le a) ?_ .bottom
  intro x y a b
  rw [comm]
  exact Subgroup.commutator_le.mp ab _ a _ b

end index

end

section
open scoped commutatorElement
variable {U V : Type} [Group U] [Group V] {T : FinGroup m} {J K : Subgroup U}

/-! ## The numbered quotient of the full classical group -/

/-- The classical inclusions J' ≤ K ≤ J. -/
structure Between (K J : Subgroup U) : Prop where
  sub : K ≤ J
  derived : ⁅J,J⁆ ≤ K

namespace Between

theorem comm (h : Between K J) (x y : J) : ⁅x.val,y.val⁆ ∈ K :=
  Subgroup.commutator_le.mp h.derived _ x.property _ y.property

theorem normal (h : Between K J) : (K.subgroupOf J).Normal := by
  constructor
  intro x hx y
  have step := K.mul_mem (h.comm y x) (show x.val ∈ K from hx)
  rw [commutatorElement_def,mul_assoc _ x.val⁻¹,inv_mul_cancel,mul_one] at step
  exact step

theorem soluble (h : Between K J) (v : J ≃ Fin n) :
    Pairing.SolubleOver (transportGroup v) (fun i => (v.symm i).val ∈ K) (fun _ => True) := by
  refine .next (index.subgroup v (K.subgroupOf J)) (fun _ _ => trivial) ?_ .bottom
  intro x y _ _
  rw [index.comm]
  exact h.comm _ _

/-- The index and the quotient map are obtained from the ordinary
group quotient. Every subgroup used here contains the commutators of J. -/
theorem quotient [Finite U] (h : Between K J) (v : J ≃ Fin n) :
    ∃ (d : Nat) (H : FinGroup d) (π : Fin n → Fin d),
      SimpleQuotients.Epi (transportGroup v) H π ∧ d = K.relIndex J ∧
      ∀ i, π i = H.one ↔ (v.symm i).val ∈ K := by
  classical
  let N := K.subgroupOf J
  have hn : N.Normal := h.normal
  let _ : Fintype (J ⧸ N) := Fintype.ofFinite _
  let u := Fintype.equivFin (J ⧸ N)
  refine ⟨_,transportGroup u,_,index.epi v u _ (QuotientGroup.mk'_surjective N),?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
    rfl
  intro i
  change u (QuotientGroup.mk' N (v.symm i)) = u 1 ↔ _
  rw [u.injective.eq_iff]
  exact QuotientGroup.eq_one_iff (N:=N) _

end Between

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}

/-! ## The natural matrix group in vector coordinates -/

abbrev LinearGroup (R : Type) [Field R] (r : Nat) := Vec R r ≃ₗ[R] Vec R r

theorem finiteGL [Finite R] : Finite (LinearGroup R r) := by
  apply Finite.of_injective (fun g : LinearGroup R r => (⇑g : Vec R r → Vec R r))
  exact fun _ _ h => LinearEquiv.ext (congrFun h)

def array (g : LinearGroup R r) : Mat R r := matrix g

theorem array_eval (g : LinearGroup R r) (x) : mv (array g) x = g x :=
  (linear_apply g.toLinearMap).eval x

theorem array_one : MatrixReader.Same (array (1 : LinearGroup R r)) (Pairing.eye R r) := by
  intro i j
  rw [← Rank.mv_unit (array (1 : LinearGroup R r)) j i,array_eval,Pairing.eye_at]
  rfl

theorem array_mul (g h : LinearGroup R r) :
    MatrixReader.Same (array (g*h)) (Rank.mm (array g) (array h)) := by
  intro i j
  rw [← Rank.mv_unit (array (g*h)) j i,← Rank.mv_unit (Rank.mm _ _) j i,Rank.mv_mm,
    array_eval,array_eval,array_eval]
  rfl

theorem array_inj {g h : LinearGroup R r} (same : MatrixReader.Same (array g) (array h)) :
    g = h := by
  apply LinearEquiv.ext
  intro x
  rw [← array_eval,← array_eval h]
  exact funext (MatrixReader.same_mv same _)

variable {J : Subgroup (LinearGroup R r)}

def table (v : J ≃ Fin n) (i : Fin n) := array (v.symm i).val

theorem table_rep (v : J ≃ Fin n) : BlockReader.Rep (transportGroup v) (table v) := by
  refine ⟨?_,?_,?_⟩
  · rw [table,index.one]
    exact array_one
  · intro i j
    rw [table,index.mul]
    exact array_mul _ _
  intro i j same
  exact v.symm.injective (Subtype.ext (array_inj same))

theorem table_eval (v : J ≃ Fin n) (i : Fin n) (x) : mv (table v i) x = (v.symm i).val x :=
  array_eval _ _

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}

/-! ## Full groups of the four classical actions -/

namespace Polar

def isometries (P : Polar R r) : Subgroup (LinearGroup R r) where
  carrier := {g | P.Preserves g}
  one_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun x y => (hf.1 (g x) (g y)).trans (hg.1 x y),
      fun q x => (hf.2 q (g x)).trans (hg.2 q x)⟩
  inv_mem' := by
    intro g hg
    refine ⟨fun x y => ?_,fun q x => ?_⟩
    · have eq := (hg.1 (g.symm x) (g.symm y)).symm
      rw [g.apply_symm_apply,g.apply_symm_apply] at eq
      exact eq
    have eq := (hg.2 q (g.symm x)).symm
    rw [g.apply_symm_apply] at eq
    exact eq

theorem table_full (P : Polar R r) (v : P.isometries ≃ Fin n) : P.Full (table v) := by
  refine ⟨fun i x y => ?_,fun q i x => ?_,?_⟩
  · rw [table_eval,table_eval]
    exact (v.symm i).property.1 _ _
  · rw [table_eval]
    exact (v.symm i).property.2 q _
  intro g hg
  refine ⟨v ⟨g,hg⟩,fun x => ?_⟩
  rw [table_eval,v.symm_apply_apply]

end Polar

theorem top_full (v : (⊤ : Subgroup (LinearGroup R r)) ≃ Fin n) :
    BlockReader.Full (transportGroup v) (table v) := by
  intro A B inv
  let u : (⊤ : Subgroup (LinearGroup R r)) := ⟨equiv inv,Subgroup.mem_top _⟩
  have h (x) : mv (table v (v u)) x = mv A x := by
    rw [table_eval,v.symm_apply_apply]
    rfl
  have p (x) : mv (table v ((transportGroup v).inv (v u))) x = mv B x := by
    rw [table_eval,index.inv,v.symm_apply_apply]
    rfl
  refine ⟨v u,?_,?_⟩
  · intro i j
    rw [← Rank.mv_unit (table v _),h,Rank.mv_unit]
  intro i j
  rw [← Rank.mv_unit (table v _),p,Rank.mv_unit]

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}
variable {J K : Subgroup (LinearGroup R r)}

/-! ## The scalar kernel of the projective action -/

def Dilation (g : LinearGroup R r) :=
  ∃ c : Rˣ, ∀ x, g x = c.val • x

/-- The projection of the specified natural subgroup on its projective
image, with the projective image numbered by T. -/
structure ImageMap (K : Subgroup (LinearGroup R r)) (T : FinGroup m) where
  hom : K →* Carrier T
  onto : Function.Surjective hom
  kernel : ∀ g : K, hom g = 1 ↔ Dilation g.val

namespace ImageMap

variable (p : ImageMap K T)

noncomputable def project (p : ImageMap K T) (g : LinearGroup R r) : Fin m := by
  classical
  exact if h : g ∈ K then (p.hom ⟨g,h⟩).val else T.one

theorem project_mem {g : LinearGroup R r} (h : g ∈ K) :
    p.project g = (p.hom ⟨g,h⟩).val := by
  classical
  rw [project,dite_eq_left h]

theorem project_mul {f g : LinearGroup R r} (hf : f ∈ K) (hg : g ∈ K) :
    p.project (f*g) = T.mul (p.project f) (p.project g) := by
  rw [p.project_mem (K.mul_mem hf hg),p.project_mem hf,p.project_mem hg]
  exact congrArg Carrier.val (map_mul p.hom ⟨f,hf⟩ ⟨g,hg⟩)

theorem project_kernel {g : LinearGroup R r} (hg : g ∈ K) :
    p.project g = T.one ↔ Dilation g := by
  rw [p.project_mem hg,← p.kernel (⟨g,hg⟩ : K)]
  exact ⟨fun h => Carrier.of_val h,congrArg Carrier.val⟩

theorem project_onto (t : Fin m) : ∃ g : LinearGroup R r, g ∈ K ∧ p.project g = t := by
  obtain ⟨g,eq⟩ := p.onto ⟨t⟩
  exact ⟨g.val,g.property,(p.project_mem g.property).trans (congrArg Carrier.val eq)⟩

theorem same (x y : K) : p.hom x = p.hom y ↔
    ∃ c : Rˣ, ∀ v, x.val v = c.val • (y.val v) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,p.kernel]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun v => ?_⟩
    have eq := h (y.val v)
    change x.val (y.val.symm (y.val v)) = _ at eq
    rwa [y.val.symm_apply_apply] at eq
  rintro ⟨c,h⟩
  refine ⟨c,fun v => ?_⟩
  change x.val (y.val.symm v) = _
  rw [h,y.val.apply_symm_apply]

end ImageMap

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}
variable {J K : Subgroup (LinearGroup R r)}

/-! ## Constructing the projective reader data from J and K -/

namespace ImageMap

variable (p : ImageMap K T)

theorem scalar_eq {g z : LinearGroup R r} (hg : g ∈ K) (hz : z ∈ K)
    {c : R} (nz : c ≠ 0) (eq : MatrixReader.Same (array g) (Candidates.scale c (array z))) :
    p.project g = p.project z := by
  rw [p.project_mem hg,p.project_mem hz]
  apply congrArg Carrier.val
  apply (p.same _ _).mpr
  refine ⟨Units.mk0 c nz,fun v => ?_⟩
  change g v = c • z v
  rw [← array_eval,← array_eval z]
  funext i
  rw [mv,Pi.smul_apply,smul_eq_mul,mv,funext (eq i)]
  exact dot_smul _ _ _

theorem isScalar {g : LinearGroup R r} (hg : g ∈ K) (eq : p.project g = T.one) :
    Restriction.IsScalar (array g) := by
  obtain ⟨c,h⟩ := (p.project_kernel hg).mp eq
  refine ⟨c.val,fun v i => ?_⟩
  rw [array_eval,h]
  rfl

noncomputable def fromFull (v : J ≃ Fin n) (i : Fin n) := p.project (v.symm i).val

theorem reader [Finite R] (between : Between K J) (simple : SimpleQuotients.NonabelianSimple T)
    (v : J ≃ Fin n) (small : K.relIndex J ≤ 4*(q+1)) :
    ∃ (d : Nat) (H : FinGroup d) (π : Fin n → Fin d),
      ProjectiveData (transportGroup v) H π T (p.fromFull v) (table v) q ∧
      ∀ i, π i = H.one ↔ (v.symm i).val ∈ K := by
  have : Finite (LinearGroup R r) := finiteGL
  obtain ⟨d,H,π,epi,rfl,ker⟩ := between.quotient v
  have sol := between.soluble v
  rw [← show (fun i => π i = H.one) = _ from funext fun i => propext (ker i)] at sol
  refine ⟨_,H,π,⟨⟨table_rep _,epi,small,?_,?_⟩,sol,simple,?_,?_⟩,ker⟩
  · intro x y hx hy
    rw [fromFull,index.mul]
    exact p.project_mul ((ker x).mp hx) ((ker y).mp hy)
  · intro g z c hg hz hc eq
    exact p.scalar_eq ((ker _).mp hg) ((ker _).mp hz) hc eq
  · intro x
    obtain ⟨g,hg,e⟩ := p.project_onto x
    refine ⟨v ⟨g,between.sub hg⟩,(ker _).mpr ?_,?_⟩
    · rw [v.symm_apply_apply]
      exact hg
    rw [fromFull,v.symm_apply_apply]
    exact e
  intro g hg
  exact p.isScalar ((ker g).mp hg)

end ImageMap

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}
open SWP.Pairing (Space)
open SWP.LinearSeries (natural flatten unpack flatten_unpack unpack_flatten same_of_flat
  same_eq flatten_mix inBasis inBasis_linear)
variable (u : LinearGroup R (128+e) ≃ Fin l)

/-! ## The full linear ambient group on the paired coordinates -/

theorem all_rep (v : LinearGroup R r ≃ Fin n) :
    BlockReader.Rep (transportGroup v) (fun i => array (v.symm i)) := by
  refine ⟨?_,?_,?_⟩
  · rw [index.one]
    exact array_one
  · intro i j
    rw [index.mul]
    exact array_mul _ _
  intro i j eq
  exact v.symm.injective (array_inj eq)

def spaceAction := ambient (all_rep u)

theorem space_eval (g) (v : Space R 64 e) :
    flatten ((spaceAction u).act g v) = u.symm g (flatten v) := by
  rw [spaceAction,ambient,flatten_unpack,array_eval]

theorem space_array (g) : natural (spaceAction u) g = array (u.symm g) := by
  have f : inBasis ((spaceAction u).act g) = (u.symm g : Vec R (128+e) → Vec R (128+e)) := by
    funext v
    rw [inBasis,space_eval,flatten_unpack]
  rw [natural,f]
  rfl

theorem space_linear : Offered.ActsLinearly (spaceAction u) := by
  intro g
  refine ⟨fun _ _ h => (same_eq h) ▸ Pairing.Same.refl _,?_⟩
  intro s x y
  apply same_of_flat
  rw [space_eval,flatten_mix,flatten_mix,space_eval,space_eval]
  exact linear_apply (u.symm g).toLinearMap _ _ _

theorem space_full : Pairing.Full (spaceAction u) := by
  intro f g lf lg left right
  have ab (x : Vec R (128+e)) : mv (matrix (inBasis g)) (mv (matrix (inBasis f)) x) = x := by
    rw [(inBasis_linear lf).eval,(inBasis_linear lg).eval,inBasis,inBasis,
      unpack_flatten,same_eq (left _),flatten_unpack]
  have ba (x : Vec R (128+e)) : mv (matrix (inBasis f)) (mv (matrix (inBasis g)) x) = x := by
    rw [(inBasis_linear lg).eval,(inBasis_linear lf).eval,inBasis,inBasis,
      unpack_flatten,same_eq (right _),flatten_unpack]
  let z := equiv (inverse_of_actions ab ba)
  refine ⟨u z,fun x => same_of_flat ?_⟩
  rw [space_eval,u.symm_apply_apply]
  change mv (matrix (inBasis f)) (flatten x) = _
  rw [(inBasis_linear lf).eval,inBasis,unpack_flatten]

end

section
open SWP.Rank (mv)
open SWP.LinearSeries (matrix)
variable {T : FinGroup m}
open SWP.Pairing (Space)
open SWP.LinearSeries (natural flatten unpack flatten_unpack unpack_flatten same_of_flat
  same_eq flatten_mix inBasis inBasis_linear)
variable (u : LinearGroup R (128+e) ≃ Fin l)
variable {K J : Subgroup (LinearGroup R (128+e))} (p : ImageMap K T)

/-! ## The projective map on the numbered ambient group -/

def inside (K : Subgroup (LinearGroup R (128+e))) (i : Fin l) := u.symm i ∈ K

noncomputable def quotientMap (p : ImageMap K T) (i : Fin l) := p.project (u.symm i)

theorem numbered_hom :
    Counting.Onto (transportGroup u) (inside u K) T (quotientMap u p) := by
  constructor
  · intro x y hx hy
    rw [quotientMap,index.mul]
    exact p.project_mul hx hy
  intro t
  obtain ⟨g,hg,eq⟩ := p.project_onto t
  exact ⟨u g,by rw [inside,u.symm_apply_apply]; exact hg,by rw [quotientMap,u.symm_apply_apply,eq]⟩

theorem dilation_central {g : Fin l} (s : Dilation (u.symm g)) :
    Offered.Central (transportGroup u) g := by
  obtain ⟨c,s⟩ := s
  intro x
  apply u.symm.injective
  rw [index.mul,index.mul]
  apply LinearEquiv.ext
  intro v
  change u.symm g (u.symm x v) = u.symm x (u.symm g v)
  rw [s,s,map_smul]

theorem from_center (simple : SimpleQuotients.NonabelianSimple T) (g : Fin l)
    (mem : inside u K g) (central : Offered.Central (transportGroup u) g) :
    quotientMap u p g = T.one := by
  have ep := numbered_hom u p
  apply Mixed.center simple
  intro t
  obtain ⟨x,hx,rfl⟩ := ep.surj t
  have h : T.mul (quotientMap u p g) (quotientMap u p x) =
      T.mul (quotientMap u p x) (quotientMap u p g) := by
    rw [← ep.mul _ _ mem hx,central,ep.mul _ _ hx mem]
  rw [conjugate,h,T.mul_assoc,T.mul_inv,T.mul_one]

theorem numbered_projection (simple : SimpleQuotients.NonabelianSimple T) :
    Offered.Projection (spaceAction u) (inside u K) T (quotientMap u p) := by
  refine ⟨index.subgroup u K,numbered_hom u p,fun g hg =>
    ⟨fun eq => dilation_central u ((p.project_kernel hg).mp eq),
      from_center u p simple g hg⟩,?_⟩
  intro g hg eq
  obtain ⟨c,h⟩ := (p.project_kernel hg).mp eq
  refine ⟨c.val,fun v => ?_⟩
  have a := congrArg (unpack (d:=64) (e:=e)) ((space_eval u g v).trans (h _))
  rw [unpack_flatten] at a
  have b := unpack_flatten v
  rw [a]
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact congrArg (c.val * ·) (congrArg (fun z => z.x i) b)
  · exact congrArg (c.val * ·) (congrArg (fun z => z.y i) b)
  exact congrArg (c.val * ·) (congrArg (fun z => z.rest i) b)

/-! ## Identifying the two numberings on the same classical subgroup -/

theorem inclusion (v : J ≃ Fin n) (between : Between K J)
    {H : FinGroup d} {π : Fin n → Fin d} (ker : ∀ i, π i = H.one ↔ (v.symm i).val ∈ K) :
    ∃ ι : Fin l → Fin n, ClassicalData.Inclusion (transportGroup u) (inside u K)
      (quotientMap u p) (transportGroup v) H π (p.fromFull v) ι ∧
      ∀ g, inside u K g → table v (ι g) = natural (spaceAction u) g := by
  classical
  let ι (g : Fin l) := if hg : inside u K g then v ⟨u.symm g,between.sub hg⟩
    else (transportGroup v).one
  have eq (g) (hg : inside u K g) : (v.symm (ι g)).val = u.symm g := by
    dsimp only [ι]
    rw [dite_eq_left hg,v.symm_apply_apply]
  refine ⟨ι,⟨?_,fun i hi => (ker _).mpr (by rw [eq i hi]; exact hi),?_⟩,?_⟩
  · intro x y hx hy
    apply v.symm.injective
    apply Subtype.ext
    have hh : inside u K ((transportGroup u).mul x y) := (index.subgroup u K).2.1 x y hx hy
    rw [eq _ hh,index.mul,index.mul,Subgroup.coe_mul,eq x hx,eq y hy]
  · intro g hg
    rw [ImageMap.fromFull,eq g hg]
    rfl
  intro g hg
  rw [table,space_array,eq g hg]

end

end SWP.ClassicalGeometry
