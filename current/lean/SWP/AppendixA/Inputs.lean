import SWP.AppendixA.ClassicalList
import SWP.S08OrbitComparisons.Root.Search

/-! # Uniform mathematical inputs at the root

The parameters precede the degree, every finite group and the generating
pair. The simple-group and classification fields record the Appendix A
inputs. The high-rank construction uses the actual classical groups in
Witt coordinates. A.15 gives only the numerical order of Out(T).
-/
namespace SWP.RootCitations

open SWP.PositiveWalk
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.RootSearch
open SWP.RootAlphabetBound (power spelling)
open SWP.OrbitBudget (Fee)

structure Parameters where
  lie : Degree.Family
  names : Nat
  exceptions : Nat
  degree : Nat
  order : Nat
  width : Nat

/-- A.6 uses the natural projective images for all ranks above eight.
The full classical presentations in A.11 coordinates start at rank 160. -/
def Parameters.family (p : Parameters) : Degree.Family := ClassicalGeometry.classicalList p.lie

/-- The conjugacy and joint kernel costs are both fixed by A.3. -/
def Parameters.u (p : Parameters) := p.width
def Parameters.z (p : Parameters) := 120 * p.width

structure Simple (v : Nat) : Prop where
  two : ∀ {n} (T : FinGroup n), NonabelianSimple T → Readout.Two T
  ore : ∀ {n} (T : FinGroup n), NonabelianSimple T → Mixed.Ore T
  width : ∀ {n} (T : FinGroup n), NonabelianSimple T → NormalSubsetWidth T v
  schreier : Projective.Schreier
  even : ∀ {n} (T : FinGroup n), NonabelianSimple T → 2 ∣ n

structure Classification (p : Parameters) : Prop where
  list : ModelBounds.ListInput p.family ModelList.Alt p.names p.exceptions
  orders : Degree.OrderInput p.lie p.order
  degrees : Degree.DegreeInput p.lie p.degree

theorem Classification.order {p : Parameters} (a : Classification p) :
    Degree.OrderInput p.family p.order :=
  ClassicalGeometry.classicalList_order a.orders

theorem Classification.degree {p : Parameters} (a : Classification p) :
    Degree.DegreeInput p.family p.degree :=
  ClassicalGeometry.classicalList_degree a.degrees

/-- All global inputs are external statements in Appendix A. -/
structure Inputs (p : Parameters) : Prop where
  simple : Simple p.width
  classification : Classification p
  indices : ClassicalGeometry.IsometryIndices
  witt : ClassicalGeometry.WittExtension
  outer : ClassicalGeometry.OuterOrders
  classes : ClassicalGeometry.ClassNumbers p.lie

variable {v : Nat} {p : Parameters}

theorem Simple.inputs (a : Simple v) : ModelProbes.SimpleInputs :=
  fun {_} {T} s => ⟨a.two T s,a.even T s,a.ore T s⟩

theorem Simple.classes (a : Simple v) : SimultaneousLinear.ClassWidth v :=
  GlobalInputs.uniform_class_width a.width

theorem Inputs.classified (a : Inputs p) :
    ModelProbes.Classified p.family p.names p.exceptions p.degree p.order 159 p.u p.z :=
  ClassicalGeometry.classified_models a.classification.list a.classification.degrees
    a.classification.orders a.indices a.witt a.outer a.classes a.simple.width a.simple.schreier

/-- Lemma 6.20 with an exponent fixed before the scale and the simple group. -/
theorem Inputs.models (a : Inputs p) :
    ∃ c, ∀ k m (T : FinGroup m), NonabelianSimple T →
      (∃ d, Section.Degree T d ∧ d ≤ k) →
        ∃ b, ∃ Y : Fin b → Fin m, ModelProbes.Ready T k c Y :=
  ModelProbes.models a.classified a.simple.inputs

namespace Parameters

variable (p)
def C := labels p.names p.degree
def e := ModelProbes.exponent p.exceptions p.degree p.order 159 p.u p.z
def h := power p.names p.exceptions p.degree p.order p.e
def w := inversePower p.names p.exceptions p.degree p.order p.C p.e
def cost := spelling p.names p.exceptions p.degree p.order p.e
def s (d : Nat) := controlPower p.C d p.e

theorem wide : 10 ≤ p.e := by
  unfold e ModelProbes.exponent
  dsimp only
  omega

end Parameters

variable {n K d : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}
abbrev Search (p : Parameters) (K : Nat) (G : FinGroup n) (gen : Fin 2 → Fin n)
    (ys zs : List Fee) :=
  Data K p.C p.h p.w p.cost (ModelList.delta ys) G gen (ModelList.plan ys zs K)

theorem Inputs.prepare (a : Inputs p) (big : 2 ≤ K) (joint : Reduce.Separating G gen K)
    (ls : ModelList.Lists G ys zs) :
    ∃ x : Search p K G gen ys zs, RootUniform.AllRaw K p.e x.lettersAt x.O :=
  RootSearch.prepare a.classification.list a.classification.degree a.classification.order
    (ClassicalGeometry.classicalList_numbered p.lie) a.simple.inputs a.simple.schreier big joint ls
    (ModelList.within_delta ys) p.wide

end SWP.RootCitations
