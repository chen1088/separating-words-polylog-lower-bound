import SWP.S08OrbitComparisons.Root.Zones

/-! # Transport through the original point action in normalized coordinates -/
namespace SWP.RootLevel.Zone

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (term term_normal Step)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.OrbitAction (Coordinates Sends Wreath Realizes)
variable {n b K h R : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {o : Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index}

variable (v : Zone u s j o)

include v in
theorem atLevel : term G steps o.level = term G steps s.i :=
  congrArg (term G steps) v.level

theorem iso (a) : Readout.Iso o.node.T (s.T j) (v.f a) := (v.ok a).2.1

theorem law (a x) (hx : term G steps s.i x) :
    v.π a x = v.f a (o.node.π a x) :=
  (v.ok a).2.2 x (v.atLevel.symm ▸ hx)

theorem ker (a x) (hx : term G steps s.i x) :
    v.π a x = (s.T j).one ↔ o.node.π a x = o.node.T.one := by
  rw [v.law a x hx]
  exact kernel (v.iso a) _

theorem sends_iff (g a c) :
    Sends G (term G steps s.i) (s.T j) v.π g a c ↔
    Sends G (term G steps o.level) o.node.T o.node.π g a c := by
  have norm := term_normal G steps s.i
  have eq x hx := iff_congr (v.ker c _ (norm.stable g trivial x hx)) (v.ker a x hx)
  constructor
  · intro m x hx
    have hx' : term G steps s.i x := v.atLevel ▸ hx
    exact (eq x hx').mp (m x hx')
  intro m x hx
  exact (eq x hx).mpr (m x (v.atLevel.symm ▸ hx))

theorem coords : Coordinates G (term G steps s.i) (s.T j) v.π := by
  refine ⟨term_normal _ _ _,(s.ms.get j).simple,fun a => (u.frame s).onto j _ (v.ok a).1,?_,?_,?_⟩
  · intro a c eq
    apply o.node.coord.distinct a c
    intro x h
    have hx : term G steps s.i x := v.atLevel ▸ h
    exact (v.ker a x hx).symm.trans ((eq x hx).trans (v.ker c x hx))
  · intro g a
    obtain ⟨c,h⟩ := o.node.coord.closed g a
    exact ⟨c,(v.sends_iff _ _ _).mpr h⟩
  intro a c
  obtain ⟨g,h⟩ := o.node.coord.orbit a c
  exact ⟨g,(v.sends_iff _ _ _).mpr h⟩

theorem sends (g a) : Sends G (term G steps s.i) (s.T j) v.π g a (o.node.F.act g a) := by
  apply (v.sends_iff _ _ _).mpr
  intro x hx
  rw [← o.node.law g a x hx]
  have auto := o.node.wreath.auto g a
  exact kernel (f:=o.node.σ g a) (T:=o.node.T) (F:=o.node.T)
    ⟨⟨auto.mul,auto.onto⟩,auto.inj⟩ _

include v in
theorem transitive : Blocks.Transitive o.node.F := by
  intro a c
  obtain ⟨g,h⟩ := v.coords.orbit a c
  exact ⟨g,Sends.unique v.coords (v.sends _ _) h⟩

/-- Keep the original permutation action. Only the transport maps change. -/
theorem action : ∃ σ, Wreath G (s.T j) o.node.F σ ∧
    Realizes G (term G steps s.i) (s.T j) v.π o.node.F σ := by
  obtain ⟨σ,e⟩ := CosetWords.finite_selection
    (fun g (c : Fin o.node.b → Fin (s.order j) → Fin (s.order j)) =>
      ∀ a, Outer.Auto (s.T j) (c a) ∧ OrbitAction.Carries G (term G steps s.i) (s.T j)
        v.π g a (o.node.F.act g a) (c a))
    (fun g => CosetWords.finite_selection _ (fun a => OrbitAction.label v.coords (v.sends g a)))
  have q : Realizes G (term G steps s.i) (s.T j) v.π o.node.F σ :=
    fun g a => (e g a).2
  refine ⟨σ,⟨fun g a => (e g a).1,?_,?_⟩,q⟩
  · intro a z
    obtain ⟨x,hx,rfl⟩ := (v.coords.onto a).surj z
    rw [q _ _ _ hx,conjugate_one,o.node.F.one]
  intro g l a z
  obtain ⟨x,hx,rfl⟩ := (v.coords.onto a).surj z
  rw [q _ _ _ hx,q _ _ _ hx,q _ _ _ ((v.coords.conj l).into _ hx),conjugate_mul,o.node.F.mul]

theorem intertwines {σ}
    (law : Realizes G (term G steps s.i) (s.T j) v.π o.node.F σ) (g a z) :
    σ g a (v.f a z) = v.f (o.node.F.act g a) (o.node.σ g a z) := by
  obtain ⟨x,hx,rfl⟩ := (o.node.coord.onto a).surj z
  have mem : term G steps s.i x := v.atLevel ▸ hx
  rw [← v.law a x mem,law g a x mem,v.law _ _ ((v.coords.conj g).into x mem),o.node.law g a x hx]

end SWP.RootLevel.Zone
