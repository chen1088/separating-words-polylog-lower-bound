import SWP.S08OrbitComparisons.Root.DirectoryBits

/-! # The action in the canonical labels of one model

The label at the source of an edge can differ from the label at its
destination. A change of coordinates must use both. -/
namespace SWP.RootBatch

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.Readout (Iso)
open SWP.Outer (Auto)
open SWP.EdgeRead (frame target target_cancel)
open SWP.LocalActions (ActsBy)

variable {n m d a b K e : Nat} {G : FinGroup n} {steps : List Step} {o : Orbit G steps}
  {T : FinGroup m} {F : FinGroup d} {S : Fin b → Fin n}

theorem auto_of_square {f h : Fin m → Fin d} {s : Fin d → Fin d} {t : Fin m → Fin m}
    (l : Iso T F f) (u : Iso T F h) (a : Auto F s) (eq : ∀ z, h (t z) = s (f z)) :
    Auto T t := by
  constructor
  · intro x y
    apply u.2
    rw [eq,l.1.map_mul,a.mul,u.1.map_mul,eq,eq]
  · intro x y e
    apply l.2
    apply a.inj
    rw [← eq,← eq,e]
  intro y
  obtain ⟨z,hz⟩ := a.onto (h y)
  obtain ⟨x,rfl⟩ := l.1.onto z
  exact ⟨x,u.2 _ _ ((eq _).trans hz)⟩

structure Coordinates (o : Orbit G steps) (T : FinGroup m) where
  send : Fin o.node.b → Fin m → Fin o.node.d
  iso : ∀ i, Iso T o.node.T (send i)

namespace Coordinates
variable (v : Coordinates o T)

noncomputable def back (i : Fin o.node.b) (z : Fin o.node.d) :=
  Classical.choose ((v.iso i).1.onto z)

theorem right (i z) : v.send i (v.back i z) = z := Classical.choose_spec ((v.iso i).1.onto z)

theorem left (i z) : v.back i (v.send i z) = z := (v.iso i).2 _ _ (v.right _ _)

noncomputable def spin (g i z) :=
  v.back (o.node.F.act g i) (o.node.σ g i (v.send i z))

theorem square (g i z) :
    v.send (o.node.F.act g i) (v.spin g i z) = o.node.σ g i (v.send i z) :=
  v.right _ _

theorem wreath : OrbitAction.Wreath G T o.node.F v.spin := by
  refine ⟨fun g i => auto_of_square (v.iso i) (v.iso _) (o.node.wreath.auto g i)
    (v.square g i),?_,?_⟩
  · intro i z
    rw [spin,o.node.F.one,o.node.wreath.one,v.left]
  intro g h i z
  apply (v.iso (o.node.F.act (G.mul g h) i)).2
  rw [v.square,o.node.wreath.mul,o.node.F.mul,v.square,v.square]

theorem frames (g i z) :
    v.send i (frame o.node.F v.spin g i z) =
      frame o.node.F o.node.σ g i (v.send (target o.node.F g i) z) := by
  have h := v.square g (target o.node.F g i) z
  rw [target_cancel] at h
  exact h

theorem acts (i g z) :
    ActsBy o.node.F v.spin T i g z ↔ ActsBy o.node.F o.node.σ o.node.T i g (v.send i z) := by
  constructor
  · rintro ⟨fix,eq⟩
    refine ⟨fix,fun y => ?_⟩
    obtain ⟨t,rfl⟩ := (v.iso i).1.onto y
    rw [← v.square,fix,eq,(v.iso i).1.conj]
  rintro ⟨fix,eq⟩
  refine ⟨fix,fun y => (v.iso i).2 _ _ ?_⟩
  have h := v.square g i y
  rw [fix,eq,← (v.iso i).1.conj] at h
  exact h

theorem raw (p : RootRequests.Offers T K e)
    (src : ∀ l (Y : Fin l → Fin o.node.d) k, 0 < k → k ≤ K^e →
      LocalActions.Dense o.node.T Y k (K^e) →
      Triples.Raw o.node.F o.node.σ S o.node.T Y) :
    Triples.Raw o.node.F v.spin S T p.probes := by
  intro i j y
  obtain ⟨k,pos,le,dev⟩ := p.ready.dense
  obtain ⟨t,fix,act,quiet⟩ :=
    src _ _ _ pos le (RootUniform.rename_dense (v.iso i) dev) i j y
  refine ⟨t,fix,((v.acts _ _ _).mpr ⟨fix,act⟩).2,fun ne => ?_⟩
  obtain ⟨fj,hj⟩ := quiet ne
  refine ⟨fj,fun z => ?_⟩
  rw [spin,fj,hj,v.left]

end Coordinates
end SWP.RootBatch
