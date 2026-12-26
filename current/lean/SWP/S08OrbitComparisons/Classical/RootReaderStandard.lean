import SWP.S08OrbitComparisons.Classical.RootWittAction

/-! # A single elementary conjugacy class suffices for the reader -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b d e h m n t q p r u : Nat}
open SWP.Pairing (unit combine)
open SWP.Rank (mv)
open SWP.BlockReader (Rep)
variable {G : FinGroup n} {X : Fin n → Mat R (128+e)}
open SWP.LinearSeries (flatten_unpack same_of_flat)
variable {H : FinGroup d} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {T : FinGroup m}
  {S : Fin a → Fin m} {x : Fin n} {N : Fin n → Prop}

def Atom (X : Fin n → Mat R (128+e)) (x : Fin n) :=
  ∀ v, mv (X x) v = shear e 0 1 1 v

theorem ElementaryIn.atom (elts : ElementaryIn X N) : ∃ x, N x ∧ Atom X x := by
  obtain ⟨x,hx,eq⟩ := elts 0 1 (by decide) 1 (Pairing.prime R).one
  refine ⟨x,hx,fun v => ?_⟩
  rw [← flatten_unpack (d:=64) (e:=e) v,eq,shear_flat]

theorem Atom.elem (h : Atom X x) (rep : Rep G X) : Pairing.Elementary (ambient rep) 0 1 1 x := by
  intro v
  apply same_of_flat
  rw [ambient,flatten_unpack,h,shear_flat]

theorem Atom.listed (h : Atom X x) (rep : Rep G X)
    (xs : ClassicalData.Listing (ambient rep) T ρ S) (g : Fin m) :
    ∃ i, S i = conjugate T g (ρ x) :=
  xs.all _ _ ⟨0,1,1,by decide,(Pairing.prime R).one,h.elem rep⟩ (ClassicalData.inner_auto _ _)

theorem Atom.nonscalar (h : Atom X x) : ¬Restriction.IsScalar (X x) := by
  rintro ⟨c,hc⟩
  have u := hc (unit (pos e 1)) (pos e 0)
  have ne := (pos_inj e).ne (by decide : (0 : Fin 64) ≠ 1)
  rw [h,shear_eq,Pairing.unit_eq,Pi.add_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pairing.unit_eq,Pairing.unit_ne ne,Pi.smul_apply,smul_eq_mul,
    Pairing.unit_ne (opposite_ne _ _),mul_zero,mul_zero,add_zero,add_zero,one_mul,one_mul] at u
  exact one_ne_zero u

theorem Atom.unipotent [Fintype R] (h : Atom X x) (rep : Rep G X) (g : Fin n) :
    Candidates.Unipotent (X (conjugate G g x)) := by
  obtain ⟨p,ch,ge,_⟩ := characteristic R
  apply ClassicalData.unipotent rep ch (by omega)
  rw [Minimal.conjugate_gp,ClassicalData.period (h.elem rep) (by decide) ch.1,
    conjugate_identity]

/-! ## Two columns and two rows determine the conjugate -/

abbrev Four (R : Type) (r : Nat) :=
  (Vec R r × Vec R r) × (Vec R r × Vec R r)

def four (G : FinGroup n) (X : Fin n → Mat R (128+e)) (g : Fin n) : Four R (128+e) :=
  ((mv (X g) (unit (pos e 0)),mv (X g) (unit (negPos e 1))),
   (X (G.inv g) (pos e 1),X (G.inv g) (negPos e 0)))

def conjugated (c : Four R r) (v : Vec R r) :=
  combine (1 * Pairing.dot c.2.1 v) c.1.1 (combine (-1 * Pairing.dot c.2.2 v) c.1.2 v)

theorem Atom.read (h : Atom X x) (rep : Rep G X) (g : Fin n) (v : Vec R (128+e)) :
    mv (X (conjugate G g x)) v = conjugated (four G X g) v := by
  rw [conjugate,funext (rep.product _ _ _),funext (rep.product _ _ _),h,shear_eq]
  have lin := LinearSeries.Linear.mv (X g)
  change mv (X g) (combine _ _ (combine _ _ _)) = _
  rw [lin _,lin _,funext (rep.cancel _ _)]
  rfl

theorem Atom.same (h : Atom X x) (rep : Rep G X) {g j}
    (eq : four G X g = four G X j) : conjugate G g x = conjugate G j x := by
  apply rep.faith
  intro u v
  rw [← Rank.mv_unit (X (conjugate G g x)) v u,h.read rep,eq,← h.read rep,Rank.mv_unit]

omit [Field R] in
theorem four_card [Fintype R] :
    Fintype.card (Four R r) = (Fintype.card R)^(4*r) := by
  simp only [Four,Vec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  congr 1
  omega

/-! ## Enumerating one class and bounding its size by the four vectors -/

def Orbit (T : FinGroup m) (z : Fin m) (y : Fin m) := ∃ t, conjugate T t z = y

theorem Atom.class_size [Fintype R] (h : Atom X x) (rep : Rep G X)
    (grp : FiniteSubgroup G N) (hom : Section.Hom G N T ρ)
    (surj : ∀ t, ∃ g, N g ∧ ρ g = t) (hx : N x)
    [Fintype {y // Orbit T (ρ x) y}] :
    Fintype.card {y // Orbit T (ρ x) y} ≤ (Fintype.card R)^(4*(128+e)) := by
  classical
  have lifts (y : {y // Orbit T (ρ x) y}) : ∃ g, ρ (conjugate G g x) = y.val := by
    obtain ⟨t,ht⟩ := y.property
    obtain ⟨g,hg,rfl⟩ := surj t
    exact ⟨g,(hom.conj grp hg hx).trans ht⟩
  choose f good using lifts
  rw [← four_card]
  apply Fintype.card_le_of_injective (fun y => four G X (f y))
  intro u v eq
  exact Subtype.ext ((good u).symm.trans
    ((congrArg ρ (h.same rep eq)).trans (good v)))

structure ClassList (T : FinGroup m) (z : Fin m) (S : Fin a → Fin m) : Prop where
  onto : ∀ g, ∃ i, S i = conjugate T g z
  all : ∀ i, Orbit T z (S i)
  distinct : Function.Injective S

theorem Atom.enumerate [Fintype R] (h : Atom X x) (rep : Rep G X)
    (grp : FiniteSubgroup G N) (hom : Section.Hom G N T ρ)
    (surj : ∀ t, ∃ g, N g ∧ ρ g = t) (hx : N x) :
    ∃ (k : Nat) (V : Fin k → Fin m), k ≤ (Fintype.card R)^(4*(128+e)) ∧
      ClassList T (ρ x) V := by
  classical
  let f := (Fintype.equivFin {y // Orbit T (ρ x) y}).symm
  refine ⟨_,fun i => (f i).val,h.class_size rep grp hom surj hx,?_,
    fun i => (f i).property,Subtype.val_injective.comp f.injective⟩
  intro g
  obtain ⟨i,hi⟩ := f.surjective ⟨_,g,rfl⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem ClassList.stable {z} (p : ClassList T z S) : ClassicalReader.Stable T S := by
  intro i g
  obtain ⟨y,eq⟩ := p.all i
  rw [← eq,← conjugate_mul]
  exact p.onto _

section

/-! ## The projective image and its one-class probe model -/

/-- The simple projective image on the kernel of the quotient map.
The quotient index and solubility are the inputs from A.13. -/
structure ProjectiveData (G : FinGroup n) (H : FinGroup d) (π : Fin n → Fin d)
    (T : FinGroup m) (ρ : Fin n → Fin m) (X : Fin n → Mat R r) (q : Nat) : Prop where
  group : ClassicalReader.Quotient G H π T ρ X q
  soluble : Pairing.SolubleOver G (fun g => π g = H.one) (fun _ => True)
  simple : SimpleQuotients.NonabelianSimple T
  surj : ∀ x, ∃ g, π g = H.one ∧ ρ g = x
  kernel : ∀ g, π g = H.one → ρ g = T.one → Restriction.IsScalar (X g)

variable [Fintype R]

theorem ProjectiveData.model (p : ProjectiveData G H π T ρ X (Fintype.card R))
    (act : Action G X) (hx : π x = H.one) (atom : Atom X x)
    (xs : ClassList T (ρ x) S) :
    ∃ J, ClassicalReader.Model G H π T ρ X J S (Fintype.card R) := by
  obtain ⟨J,tests⟩ := act.tests p.group.rep
  have ne : ρ x ≠ T.one := fun h => atom.nonscalar (p.kernel x hx h)
  refine ⟨J,p.group,p.simple,p.surj,p.kernel,fun g _ => tests.member g,tests.full,
    ⟨ρ x,ne,xs.onto⟩,xs.stable,?_⟩
  intro i
  obtain ⟨u,eq⟩ := xs.all i
  obtain ⟨g,hg,rfl⟩ := p.surj u
  have grp := p.group.epi.ker.1
  exact ⟨conjugate G g x,grp.2.1 _ _ (grp.2.1 _ _ hg hx) (grp.2.2 _ hg),
    (p.group.hom.conj grp hg hx).trans eq,atom.unipotent p.group.rep g⟩

theorem ProjectiveData.select (p : ProjectiveData G H π T ρ X (Fintype.card R))
    (act : Action G X) :
    ∃ (x : Fin n) (k : Nat) (V : Fin k → Fin m), Atom X x ∧
      k ≤ (Fintype.card R)^(4*(128+e)) ∧ ClassList T (ρ x) V ∧
      ∃ J, ClassicalReader.Model G H π T ρ X J V (Fintype.card R) := by
  have rep := p.group.rep
  obtain ⟨g,mem,atom⟩ := (act.elementary rep p.soluble).atom
  obtain ⟨k,V,count,xs⟩ := atom.enumerate rep p.group.epi.ker.1 p.group.hom p.surj mem
  exact ⟨_,k,V,atom,count,xs,p.model act mem atom xs⟩

end

/-! ## Reindexing a reader on the full probe list -/

theorem reader_subset {k L : Nat} {V : Fin k → Fin m}
    (subset : ∀ i, ∃ j, S j = V i)
    (short : ∃ w : Mixed.Word k, w.length ≤ L ∧ Mixed.Reader T V w) :
    ∃ w : Mixed.Word a, w.length ≤ L ∧ Mixed.Reader T S w := by
  choose f hf using subset
  let change : Mixed.Letter k → Mixed.Letter a := fun e => (f e.1,e.2)
  have eval (x : Fin m) (w : Mixed.Word k) : Mixed.eval T S x (w.map change) = Mixed.eval T V x w := by
    induction w with
    | nil => rfl
    | cons e w ih => simp only [List.map_cons,Mixed.eval,ih,Mixed.readLetter,change,hf]
  obtain ⟨w,bound,h⟩ := short
  exact ⟨w.map change,by rwa [List.length_map],fun x => (eval x w).trans (h x)⟩

theorem ClassList.subset {k : Nat} {V : Fin k → Fin m}
    (xs : ClassList T (ρ x) V) (atom : Atom X x) (rep : Rep G X)
    (all : ClassicalData.Listing (ambient rep) T ρ S) : ∀ i, ∃ j, S j = V i := by
  intro i
  obtain ⟨g,eq⟩ := xs.all i
  rw [← eq]
  exact atom.listed rep all g

section
variable {Z : Fin n → Mat R (128+(h+h+b))}

/-! ## Lemma 8.32 with a reader on just one inner conjugacy class -/

/-- Restrict the classical probes to the conjugates of a single shear.
The class has a four-vector encoding. The resulting length estimate
is independent of the number of outer automorphisms or offered copies. -/
theorem Standard.source [Fintype R] (std : Standard G Z)
    (p : ProjectiveData G H π T ρ Z (Fintype.card R))
    (xs : ClassicalData.Listing (ambient p.group.rep) T ρ S)
    (ore : Mixed.Ore T)
    (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T u) :
    ∃ (k : Nat) (V : Fin k → Fin m) (w : Mixed.Word k),
      (∀ i, ∃ j, S j = V i) ∧ Integer.Source T V w ∧
      k ≤ (Fintype.card R)^(4*(128+(h+h+b))) ∧
      w.length ≤ (Fintype.card R)^(ClassicalReader.exponent 4 u * (128+(h+h+b))) := by
  classical
  have rep := p.group.rep
  obtain ⟨g,k,V,atom,count,cls,J,M⟩ := p.select std.action
  obtain ⟨t,B,basis⟩ := std.basis rep
  have abs := std.action.absolute rep p.group.epi.ker p.soluble (AlgebraicClosure R)
  obtain ⟨label,alpha,onto⟩ := labels R
  obtain ⟨w,le,r⟩ := ClassicalReader.classical_reader M basis alpha onto (LinearSeries.closure_data R).1
    abs (LinearSeries.has_eigen (by omega)) ore (GlobalInputs.uniform_class_width width)
    (by omega) count
  exact ⟨k,V,w,cls.subset atom rep xs,
    ⟨M.simple,fun _ _ eq => cls.distinct eq,fun g i => M.stable i g,r⟩,count,le⟩

/-- Lemma 8.32 on the original ordering of all classical probes. -/
theorem Standard.reader [Fintype R] (std : Standard G Z)
    (p : ProjectiveData G H π T ρ Z (Fintype.card R))
    (xs : ClassicalData.Listing (ambient p.group.rep) T ρ S)
    (ore : Mixed.Ore T)
    (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T u) :
    ∃ w : Mixed.Word a,
      w.length ≤ (Fintype.card R)^(ClassicalReader.exponent 4 u * (128+(h+h+b))) ∧
      Mixed.Reader T S w := by
  obtain ⟨k,V,w,sub,source,_,le⟩ := std.source p xs ore width
  exact reader_subset sub ⟨w,le,source.reader⟩

/-- Corollary 8.33. The power words for all integer exponents are
obtained from the same injectively numbered list and the same reader. -/
theorem Standard.powers [Fintype R] (std : Standard G Z)
    (p : ProjectiveData G H π T ρ Z (Fintype.card R))
    (xs : ClassicalData.Listing (ambient p.group.rep) T ρ S)
    (ore : Mixed.Ore T)
    (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T u) :
    ClassicalPowers.Uniform T
      ((Fintype.card R)^(ClassicalPowers.exponent 4 u * (128+(h+h+b)))) := by
  obtain ⟨k,V,w,_,source,count,le⟩ := std.source p xs ore width
  have two : 2 ≤ Fintype.card R := Fintype.one_lt_card
  exact ClassicalPowers.spell (c:=4) (v:=u) two (by omega) source count le

end

end SWP.ClassicalGeometry
