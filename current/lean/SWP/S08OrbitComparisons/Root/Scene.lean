import SWP.S08OrbitComparisons.Assembly.OrbitPointSize

/-! # Actual local-action scenes from the joint permutation separation

Each homomorphism to a symmetric model is retained through its genuine
quotient image.  The injections into the common symmetric model prove that
these quotient targets jointly separate.  This avoids incorrectly assuming
that every map onto a permutation action is onto the whole symmetric group.
-/

namespace SWP.RootScene

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
open SWP.Support (Action)
open SWP.Transport (Full)

variable {n : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {K : Nat}

set_option genInjectivity false in
/-- The image of one homomorphism, kept with its injection into the model. -/
structure ImageData {m : Nat} (G : FinGroup n) (T : FinGroup m)
    (Y : Fin n → Fin m) where
  size : Nat
  group : FinGroup size
  map : Fin n → Fin size
  into : Fin size → Fin m
  epi : Epi G group map
  hom : KernelTests.Hom group T into
  injective : ∀ x y, into x = into y → x = y
  link : ∀ x, into (map x) = Y x

/-- Every homomorphism has its actual quotient image. -/
theorem imageData {m : Nat} {T : FinGroup m} (Y : Fin n → Fin m)
    (hom : KernelTests.Hom G T Y) : ∃ _ : ImageData G T Y, True := by
  obtain ⟨u,R,p,a,ep,inj,hom,link⟩ := Reduce.image_group hom
  exact ⟨⟨u,R,p,a,ep,inj,hom,link⟩,trivial⟩

/-- A quotient image of a given map can be included in the joint family
without pretending that its injection is surjective. -/
theorem family (j : Reduce.Separating G gen K) :
    ∃ m, ∃ T : FinGroup m, ∃ U : Action T K, Transport.Full U ∧ Faithful U Whole ∧
      ∃ q, ∃ Y : Fin q → Fin n → Fin m,
        (∃ D : ∀ i, ImageData G T (Y i),
          OrbitAction.Family G (fun i => (D i).group) (fun i => (D i).map)) := by
  obtain ⟨m,T,U,faith,full⟩ := Gain.symmetric K
  obtain ⟨q,Y,maps,all⟩ := ModelList.all_maps G T
  obtain ⟨D,source⟩ := Extract.choose
    (fun i : Fin q => fun data : ImageData G T (Y i) => True)
    (fun i => show ∃ _ : ImageData G T (Y i), True from imageData (Y i) (maps i))
  have faithful : Faithful U Whole :=
    fun x _ => fun h => faith _ _ (fun i => (h i).trans (U.one i).symm)
  refine ⟨m,T,U,full,faithful,q,Y,D,fun i => (D i).epi,?_⟩
  intro x fixed
  apply j.separates x
  intro m' r Q A ρ trans
  obtain ⟨_,degree,_⟩ := trans.table
  obtain ⟨rfl,_⟩ := degree
  obtain ⟨p,hom,eq⟩ := ModelList.lift_action (F:=U) full
    (fun x y => faith x y)
    (Reduce.induced A trans.onto.map_mul)
  obtain ⟨i,e⟩ := all p hom
  apply trans.faithful _ trivial
  intro z
  have move := eq x z
  rw [← e x] at move
  have unit := congrArg (D i).into (fixed i)
  rw [(D i).hom.one] at unit
  rw [← (D i).link,unit,U.one] at move
  exact move.symm

/-- A valid catalogue orbit has a faithful local-action scene over its
literal wreath coordinate model. -/
theorem scene {lab : Nat → Schedule.Model → Nat} {steps : List Schedule.Step}
    {o : Earlier.Orbit G steps}
    (j : Reduce.Separating G gen K) (v : Catalogue.Valid lab o)
    (input : Outer.OuterDegreeInput o.node.T) :
    LocalActions.Scene K gen o.node := by
  obtain ⟨m,T,U,_,faith,q,Y,D,fam⟩ := family j
  exact LocalActions.scene o.node fam (OrbitPoint.positive v)
    (fun i => Reduce.induced U (D i).hom)
    (fun i => Reduce.restricted (D i).hom (D i).injective faith)
    j.generated v.1.1 (OrbitPoint.degree j v) input

end SWP.RootScene
