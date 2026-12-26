import SWP.S07OrbitRouting.Relations.RootPositionTests

/-! # All three partitions from one conditional-name source

Use the very same child name as the parent of its position cell.
In particular the homomorphisms chosen for this name in a quotient
are definitionally identical across both uses.
-/
namespace SWP.RootRelations.Context.Data
open SWP.PositiveWalk
variable {X : Context} {a r v U L t h K f d : Nat} {I : Type} {D : Data X a r v U L}
  (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h)

namespace Reads

include rd src high in
theorem refinement (model : I → Fin X.s)
    (loc : ∀ j, (Fin X.n → Fin (X.D j).size) → I)
    (test : ∀ i, X.Tested (model i) t h (fun j π => loc j π = i))
    (i k u) : ∃ n : Name X (D.pres (model i)) L,
      D.Marks (model i) (fun j π => loc j π = i ∧ D.pos j π k = u) n :=
  name src ((test i).both ((rd.position (model i) k u).mono high)) D

noncomputable def fill (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h)
    (model : I → Fin X.s) (loc : ∀ j, (Fin X.n → Fin (X.D j).size) → I)
    (index : ∀ j π, X.valid j π → model (loc j π) = j)
    (test : ∀ i, X.Tested (model i) t h (fun j π => loc j π = i))
    (parent : ∀ i, Name X (D.pres (model i)) L)
    (whole : ∀ i, D.Marks (model i) (fun j π => loc j π = i) (parent i)) :
    D.Cells I where
  model := model
  loc := loc
  index := index
  parent := parent
  whole := whole
  child i k u := Classical.choose (rd.refinement src high model loc test i k u)
  part i k u := Classical.choose_spec (rd.refinement src high model loc test i k u)

noncomputable def named (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h)
    (model : I → Fin X.s) (loc : ∀ j, (Fin X.n → Fin (X.D j).size) → I)
    (index : ∀ j π, X.valid j π → model (loc j π) = j)
    (test : ∀ i, X.Tested (model i) t h (fun j π => loc j π = i)) :
    D.Cells I :=
  let names := fun i => name src ((test i).mono (Nat.le_succ _)) D
  rd.fill src high model loc index test (fun i => Classical.choose (names i))
    (fun i => Classical.choose_spec (names i))

noncomputable def base (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h) :
    D.Cells (Fin X.s) :=
  rd.named src high id (fun j _ => j) (fun _ _ _ => rfl)
    (fun _ => Tested.yes (fun _ _ => rfl))

noncomputable def split (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h)
    (k : Fin r) : D.Cells (Fin X.s × Fin v) :=
  rd.fill src high Prod.fst (fun j π => (j,D.pos j π k)) (fun _ _ _ => rfl)
    (fun i => ((rd.position i.1 k i.2).mono high).congr
      (fun _ _ => ⟨fun e => Prod.ext rfl e,fun e => congrArg Prod.snd e⟩))
    (fun i => (rd.base src high).child i.1 k i.2)
    (fun i => by
      have marks := (rd.base src high).part i.1 k i.2
      refine ⟨fun π p e z => marks.1 π p ⟨rfl,congrArg Prod.snd e⟩ z,?_⟩
      exact fun j π p ne z => marks.2 j π p (fun a => ne (Prod.ext a.1 a.2)) z)

noncomputable def partitions (rd : D.Reads t) (src : X.Source t (h+1) L) (high : 1 ≤ h)
    {B : Hashes r v K f d} (p : B.Reads h) : D.Family B where
  base := rd.base src high
  split := rd.split src high
  hashed i := rd.named src high Prod.fst (fun j π => (j,B.tag i (D.pos j π)))
    (fun _ _ _ => rfl) (fun z => (rd.hash p z.1 i z.2).congr
      (fun _ _ => ⟨fun e => Prod.ext rfl e,fun e => congrArg Prod.snd e⟩))
  linked _ _ _ _ _ _ _ hit := hit
  codes _ _ _ _ := rfl

end Reads
end SWP.RootRelations.Context.Data
