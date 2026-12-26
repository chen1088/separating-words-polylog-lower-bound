import SWP.S08OrbitComparisons.Root.Trials.Tour

/-! # The third search reads the original directory through the low letters -/
namespace SWP.Stored

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
variable {n l r t K C e : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n} {I : Dictionary l l} {a : Book lab e t}
  {j : Fin M.size} {x : Fin r}

open SWP.Extract (pack)
open SWP.Gain (Pair)
open SWP.RootUniform (AllRaw)

variable (code : Pair l 2)

def original (i : Fin (l*2)) := pack (code.left i) lo

theorem allRaw (raw : AllRaw K e S O) (I : Dictionary l l) :
    AllRaw K e (fun i => letters G S code I (original code i)) O := by
  intro x l Y k pos fit dense i j y
  obtain ⟨z,h⟩ := raw x l Y k pos fit dense i j y
  refine ⟨pack z lo,?_⟩
  simp only [original,code.fst,old]
  exact h

theorem indexed (ind : a.Indexed S) (I : Dictionary l l) :
    a.Indexed (fun i => letters G S code I (original code i)) := by
  refine ⟨ind.point,?_⟩
  intro j z i y
  simp only [original,old]
  exact ind.action j z (code.left i) y

theorem generated (gen : EdgeRead.Generated G S) (I : Dictionary l l) :
    EdgeRead.Generated G (letters G S code I) := by
  intro g
  obtain ⟨w,rfl⟩ := gen g
  refine ⟨w.map (fun z => (pack z.1 lo,z.2)),?_⟩
  induction w with
  | nil => rfl
  | cons z w ih => simp only [List.map_cons,evalWord,evalLetter,old,ih]

theorem count {h} (big : 2 ≤ K) (small : l ≤ K^h) : l*2 ≤ K^(h+1) := by
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul small big

end SWP.Stored
