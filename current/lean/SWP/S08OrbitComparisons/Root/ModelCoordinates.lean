import SWP.S08OrbitComparisons.Root.Coordinates

/-! # Point numbers and canonical labels in an orbit of a given model -/
namespace SWP.RootRequests.Labels

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootModels (Index)
open SWP.RootBatch (Coordinates)
open SWP.RootLevel (reports reports_here)
open SWP.LocalActions (ActsBy)
open SWP.Prepare (Presents)
open SWP.ReadingShift (singleton)

variable {n b r K C : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {M : Index K C O} (l : Labels M) {x : Fin r} {j : Fin M.size}

noncomputable def order (x) := Equiv.ofBijective (l.row x) (l.bijective x)
noncomputable def index (x) (i : Fin (O x).node.b) :=
  ((l.order x).symm i).castLE (l.small x)

theorem index_row (x i) :
    l.index x (l.row x i) = i.castLE (l.small x) := by
  unfold index
  change ((l.order x).symm (l.order x i)).castLE _ = _
  rw [Equiv.symm_apply_apply]

theorem unique (x i k) (eq : l.index x i = l.index x k) : i = k :=
  (l.order x).symm.injective (Fin.ext (congrArg (@Fin.val (K^2)) eq))

theorem present (x u) :
    (∃ i, l.index x i = u) ↔ u.val < (O x).node.b := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ((l.order x).symm i).isLt
  intro h
  refine ⟨l.row x ⟨u.val,h⟩,?_⟩
  rw [l.index_row]
  rfl

noncomputable def localMap (hx : M.index x = j) : Coordinates (O x) (group M j) := by
  subst j
  exact ⟨fun i => l.map x ((l.order x).symm i),fun i => l.iso x _⟩

theorem send_row (x i z) :
    (l.localMap (x:=x) rfl).send (l.row x i) z = l.map x i z := by
  change l.map x ((l.order x).symm (l.order x i)) z = _
  rw [Equiv.symm_apply_apply]

theorem report (hx : M.index x = j) (u : Fin (K^2)) (g z) :
    (∃ i, l.index x i = u ∧ ActsBy (O x).node.F (l.localMap hx).spin (group M j) i g z) ↔
      reports l x j u.val g z := by
  subst j
  rw [reports_here]
  constructor
  · rintro ⟨i,hi,act⟩
    obtain ⟨k,rfl⟩ := (l.bijective x).2 i
    rw [l.index_row] at hi
    rw [Coordinates.acts,l.send_row] at act
    exact ⟨k,congrArg Fin.val hi,act⟩
  rintro ⟨k,eq,act⟩
  refine ⟨l.row x k,?_,?_⟩
  · rw [l.index_row]
    exact Fin.ext eq
  rw [Coordinates.acts,l.send_row]
  exact act

theorem single (pts : Points l) (hx : M.index x = j) (u : Fin (K^2))
    (z : Fin (M.fee j).model.size) :
    Presents (O x) (fun i => (l.localMap hx).send i
      (if l.index x i = u then z else (group M j).one)) ((pts.place j u).put x z) := by
  subst j
  by_cases h : u.val < (O x).node.b
  · let k : Fin (O x).node.b := ⟨u.val,h⟩
    have eq : l.index x (l.row x k) = u := l.index_row x k
    have point (i) : (l.localMap (x:=x) rfl).send i
        (if l.index x i = u then z else (group M (M.index x)).one) =
        ReadingShift.singleton (O x).node.T (l.row x k) (l.map x k z) i := by
      unfold ReadingShift.singleton
      by_cases same : i = l.row x k
      · subst i
        rw [ite_eq_left eq,ite_eq_left rfl,l.send_row]
      have ne : l.index x i ≠ u := fun h => same (l.unique x i _ (h.trans eq.symm))
      rw [ite_eq_right ne,ite_eq_right same]
      exact ((l.localMap rfl).iso i).1.one
    rw [funext point]
    exact pts.actual x k z
  rw [pts.absent _ _ _ (Nat.le_of_not_gt h)]
  have blank (i) : (l.localMap (x:=x) rfl).send i
      (if l.index x i = u then z else (group M (M.index x)).one) = (O x).node.T.one := by
    rw [ite_eq_right (fun eq => h ((l.present x u).mp ⟨i,eq⟩))]
    exact ((l.localMap rfl).iso i).1.one
  rw [funext blank]
  exact TempLabels.one_tuple _

end SWP.RootRequests.Labels
