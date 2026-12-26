import SWP.S06FactorActions.Models.ModelListRoot

/-! # The exact alternating-factor diameter parameter of a collection -/
namespace SWP.Reduce

open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.CosetWords (Whole whole_subgroup)

variable {n m r : Nat} {G : FinGroup n} {T : FinGroup m} {S : Fin 2 → Fin n} {Y : Fin 2 → Fin m}
  {C : ∀ d, Table (Fin d) → Prop} {t : Table (Fin r)} {F : Action G r} {A : Action T r}
open SWP.Section (Hom NormalIn intersection_onto)
open SWP.ModelList (Occurs Lists delta delta_iff)
open SWP.Schedule (Model)
open SWP.Pure (Alternating)
open SWP.OrbitBudget (Fee)
variable {D : Model} {ys zs : List Fee} {Δ : Nat}

/-- A nonabelian simple section of a joint group occurs in a transition
group of one of the original assignments. We need only finitely many
kernels, one separating each nonidentity element. -/
theorem Jointly.coordinate (j : Jointly G S C) (occ : Occurs G D) :
    ∃ m r, ∃ T : FinGroup m, ∃ F : Action T r, ∃ π, Transition G S C T F π ∧ Occurs T D := by
  classical
  obtain ⟨H,f,ch,ep⟩ := occ
  have group := ch.group (whole_subgroup G)
  apply Classical.byContradiction
  intro none
  have each (i : Fin n) :
      ∃ K, NormalIn G H K ∧ Onto G K D.group f ∧ (K i → i = G.one) := by
    apply Classical.byContradiction
    intro no
    have self : NormalIn G H H :=
      ⟨group,fun _ h => h,fun g hg x hx => group.2.1 _ _ (group.2.1 _ _ hg hx) (group.2.2 _ hg)⟩
    refine no ⟨H,self,ep,fun _ => j.separates i ?_⟩
    intro m r T F π w
    have hom : Hom G H T π := fun x y _ _ => w.onto.map_mul x y
    have norm := hom.normal group
    apply Classical.byContradiction
    intro ne
    refine no ⟨_,norm,norm.full group ep D.simple ?_,fun hi => (ne hi.2).elim⟩
    apply Classical.byContradiction
    intro empty
    refine none ⟨m,r,T,F,π,w,ModelList.descend w.onto ch ep ?_⟩
    intro x hx e
    exact Classical.byContradiction fun h => empty ⟨x,⟨hx,e⟩,h⟩
  obtain ⟨K,h⟩ := CosetWords.finite_selection _ each
  obtain ⟨z,ne⟩ := Catalogue.live D.simple
  obtain ⟨x,_,all,rfl⟩ := intersection_onto group D.simple ep (fun i => (h i).1)
    (fun i => (h i).2.1) z
  have map : Hom G H D.group f := ep.mul
  exact ne ((congrArg f ((h x).2.2 (all x))).trans (map.one group))

/-- The cutoff and the diameters of all alternating composition factors
of degree at least ten of the transition groups represented in C. -/
def Majorizes (C : ∀ d, Table (Fin d) → Prop) (Δ : Nat) :=
  2 ≤ Δ ∧ ∀ {r t}, C r t → ∀ {m} {T : FinGroup m} (A : Action T r) (Y : Fin 2 → Fin m),
    Tracks A Y t → EdgeRead.Generated T Y → Faithful A Whole →
    ∀ {H l d} {D : FinGroup l} {ρ} {J : Action D d}, Subnormal.Chain T Whole H →
      Onto T H D ρ → 10 ≤ d → Alternating J → CosetWords.diam D ≤ Δ

def Diameter (C : ∀ d, Table (Fin d) → Prop) (Δ : Nat) :=
  Majorizes C Δ ∧ ∀ L, Majorizes C L → Δ ≤ L

theorem Jointly.diameter_iff (j : Jointly G S C) (ls : Lists G ys zs) :
    delta ys ≤ Δ ↔ Majorizes C Δ := by
  rw [delta_iff]
  constructor
  · intro w
    refine ⟨w.1,?_⟩
    intro r t ht m T A Y p gen faith H l d D ρ J c ep low alt
    obtain ⟨π,onto,e⟩ := j.projects ht p gen faith
    have tr : Transition G S (atDegree r) T A π :=
      ⟨onto,faith,table A (fun i => π (S i)),⟨rfl,table_perm _ _⟩,table_action _ _⟩
    exact (ls.majorant w S r).2 A π tr c ep low alt
  intro w
  refine ⟨w.1,?_⟩
  intro e mem
  obtain ⟨occ,low,J,alt⟩ := ls.first mem
  obtain ⟨_,_,T,A,π,tr,H,ρ,c,ep⟩ := j.coordinate occ
  obtain ⟨t,ht,p⟩ := tr.table
  exact w.2 ht A _ p (tr.generated j) tr.faithful c ep low alt

theorem Jointly.diameter (j : Jointly G S C) (ls : Lists G ys zs) : Diameter C (delta ys) :=
  ⟨(j.diameter_iff ls).mp (Nat.le_refl _),fun _ => (j.diameter_iff ls).mpr⟩

end SWP.Reduce
