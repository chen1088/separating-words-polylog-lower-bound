import SWP.S08OrbitComparisons.Root.ModelCoordinates

/-! # A common spelling and one gate per request on a fixed model -/
namespace SWP.RootRequests.Book

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootModels (Index)
open SWP.Prepare (Presents)
open SWP.OneSplit (entry)

variable {n r K C e t L : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {M : Index K C O} {l : Labels M} (a : Book l e t) (j : Fin M.size)

def Writes (z : Fin (K^2) → Fin (M.fee j).model.size) (bit : Option (Fin t))
    (q : ControlGate.Values O) :=
  ∀ x (hx : M.index x = j), Presents (O x) (fun i => (l.localMap hx).send i
    (if a.gate bit x then z (l.index x i) else (group M j).one)) (q x)

theorem blank (q : ControlGate.Values O) (off : ∀ x, M.index x = j → q x = (O x).A.one) :
    a.Writes j (fun _ => (group M j).one) none q := by
  intro x hx
  rw [off x hx]
  have eq (i) : (l.localMap hx).send i
      (if a.gate none x then (group M j).one else (group M j).one) = (O x).node.T.one :=
    ((l.localMap hx).iso i).1.one
  rw [funext eq]
  exact TempLabels.one_tuple _

theorem one_gate (w : Address M e t) :
    ∃ z bit, a.Writes j z bit (a.wanted w) := by
  rcases w with _ | ⟨m,u,k,y⟩
  · exact ⟨_,_,a.blank j _ (fun _ _ => rfl)⟩
  by_cases eq : j = m
  · subst m
    let z := (a.offers j).value y
    refine ⟨fun v => if v = u then z else (group M j).one,k,?_⟩
    intro x hx
    unfold wanted Restore.letter
    by_cases onbit : a.gate k x = true
    · simp only [onbit,ite_eq_left]
      exact l.single a.pts hx u z
    simp only [ite_eq_right onbit]
    have he (i) := ((l.localMap hx).iso i).1.one
    rw [funext he]
    exact TempLabels.one_tuple _
  refine ⟨_,_,a.blank j _ ?_⟩
  intro x hx
  have ne : M.index x ≠ m := fun h => eq (hx.symm.trans h)
  simp only [wanted,Restore.letter,a.pts.other _ _ x ne,ite_self]

theorem digits (data : Mixed.Data (group M j) (a.offers j).probes L) :
    ∃ bits : Fin (count M e t) → Option (Fin t),
      ∃ code : Fin (count M e t) → Fin (K^2) → Fin L → Fin (a.offers j).a,
        ∀ i, a.Writes j (fun u => entry (group M j) (a.offers j).probes (code i u))
          (bits i) (a.req i) := by
  obtain ⟨z,hz⟩ := CosetWords.finite_selection (fun i z => ∃ bit, a.Writes j z bit (a.req i))
    (fun _ => a.one_gate j _)
  obtain ⟨bits,ok⟩ := CosetWords.finite_selection _ hz
  obtain ⟨f,hf⟩ := OneSplit.spell_all data z
  refine ⟨bits,f,fun i => ?_⟩
  rw [funext (hf i)]
  exact ok i

end SWP.RootRequests.Book
