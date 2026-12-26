import SWP.S08OrbitComparisons.Branches.SingleSplitRows
import SWP.Foundations.Mathlib.Fintypes

/-! # The full preimage of an orbit's base group

A change returned by an ordinary child has a presentation in each
active orbit. Its representative in the level subgroup can depend on the
orbit. Pull the coordinates back to all such changes, preserving both
the action kernel and the point action. -/
namespace SWP.BaseAction

open SWP.PositiveWalk
open SWP.Schedule (Step term)
open SWP.Earlier (Orbit)
open SWP.Prepare (Presents Tuple)
open SWP.ControlGate (Based)
open SWP.OrbitAction (Sends Coordinates Realizes)
open SWP.Section (NormalIn)
open SWP.CosetWords (Whole)
variable {n : Nat} {G : FinGroup n} {steps : List Step} (o : Orbit G steps)

def base (g : Fin n) := Based o (o.ψ g)

theorem normal : NormalIn G Whole (base o) := by
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => trivial,?_⟩
  · unfold base
    rw [o.node.action.one]
    exact Based.one _
  · rintro _ _ ⟨u,p⟩ ⟨v,q⟩
    unfold base
    rw [o.node.action.map_mul]
    exact ⟨_,p.mul q⟩
  · rintro _ ⟨_,p⟩
    unfold base
    rw [o.node.action.inv]
    exact ⟨_,p.inv⟩
  intro g _ h hh
  unfold base
  rw [o.node.action.conj]
  exact Based.transport hh _

noncomputable def π (i : Fin o.node.b) (g : Fin n) := by
  classical
  exact if h : base o g then Classical.choose h i else o.node.T.one

theorem presents {g} (hg : base o g) :
    Presents o (fun i => π o i g) (o.ψ g) := by
  have e (i) : π o i g = Classical.choose hg i := by
    unfold π
    rw [dite_eq_left hg]
  rw [funext e]
  exact Classical.choose_spec hg

theorem map {g} {v : Tuple o} (p : Presents o v (o.ψ g)) (i) : π o i g = v i :=
  ((presents o (g:=g) ⟨v,p⟩).equivalent p).mp rfl i

theorem lift {g} (h : term G steps o.level g) : base o g :=
  ⟨fun i => o.node.π i g,g,h,rfl,fun _ => rfl⟩

theorem original {g} (h : term G steps o.level g) (i) : π o i g = o.node.π i g :=
  map o (g:=g) (v:=fun i => o.node.π i g) ⟨_,h,rfl,fun _ => rfl⟩ i

theorem same {g h} (hg : base o g) (hh : base o h) :
    o.ψ g = o.ψ h ↔ ∀ i, π o i g = π o i h :=
  (presents o hg).equivalent (presents o hh)

theorem sends {g i j} (h : Sends G (term G steps o.level) o.node.T o.node.π g i j) :
    Sends G (base o) o.node.T (π o) g i j := by
  intro x hx
  obtain ⟨_,y,hy,e,_⟩ := hx
  have h₀ : base o x := by unfold base; rw [← e]; exact lift o hy
  have eq : o.ψ (conjugate G g x) = o.ψ (conjugate G g y) := by
    rw [o.node.action.conj,o.node.action.conj,e]
  have hy' := o.node.coord.normal.stable g trivial _ hy
  rw [(same o h₀ (lift o hy)).mp e.symm i,
    (same o ((normal o).stable g trivial _ h₀) (lift o hy')).mp eq j,
    original o hy,original o hy']
  exact h y hy

theorem coords : Coordinates G (base o) o.node.T (π o) := by
  refine ⟨normal o,o.node.coord.simple,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro x y hx hy
      apply map o (g:=G.mul x y)
        (v:=fun i => o.node.T.mul (π o i x) (π o i y)) _ i
      rw [o.node.action.map_mul]
      exact (presents o hx).mul (presents o hy)
    intro z
    obtain ⟨x,hx,h⟩ := (o.node.coord.onto i).surj z
    exact ⟨x,lift o hx,(original o hx i).trans h⟩
  · intro i j h
    apply o.node.coord.distinct i j
    intro x hx
    rw [← original o hx,← original o hx]
    exact h x (lift o hx)
  · intro g i
    obtain ⟨j,p⟩ := o.node.coord.closed g i
    exact ⟨j,sends o p⟩
  intro i j
  obtain ⟨g,p⟩ := o.node.coord.orbit i j
  exact ⟨g,sends o p⟩

theorem law : Realizes G (base o) o.node.T (π o) o.node.F o.node.σ := by
  intro g i x hx
  obtain ⟨y,hy,e,f⟩ := presents o hx
  have eq : o.ψ (conjugate G g x) = o.ψ (conjugate G g y) := by
    rw [o.node.action.conj,o.node.action.conj,e]
  have hy' := o.node.coord.normal.stable g trivial _ hy
  rw [(same o ((normal o).stable g trivial _ hx) (lift o hy')).mp eq,
    original o hy',← o.node.law _ _ _ hy]
  exact congrArg _ (f i).symm

noncomputable def node : OrbitPull.Node G (base o) o.A o.ψ o.P o.θ :=
  ⟨o.node.b,o.node.d,o.node.T,π o,o.node.F,o.node.σ,coords o,o.node.wreath,law o,
    o.node.action,o.node.point,fun x => (o.node.kernel x).trans
      ((OrbitTests.action_kernel o.node.coord o.node.wreath o.node.law x).trans
        (OrbitTests.action_kernel (coords o) o.node.wreath (law o) x).symm),o.node.fixed⟩

end SWP.BaseAction
