import SWP.S08OrbitComparisons.Assembly.AtRowsLift

/-! # 8.18. A common positive reference for signed readings at row boundaries -/
namespace SWP.AtRows
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary)
open SWP.Boundary (Stops)
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.WordMerge (copies)
variable {a b d h n q r t H N : Nat} {G : FinGroup n} {S : Fin b → Fin n} {steps : List Step}
  {O : Fin r → Orbit G steps} {A : Fin r → Prop} {x : Fin r} {w : PositiveWord a}
  {V P : PositiveWord b}
variable {U : Dictionary b a}
variable {s₀ : Stops w}
variable {idx : Fin q → Fin (w.length+1)} {E : Dictionary b q} {B₀ : Fin r → Prop}

/-- A finite collection of signed products uses the same count and the
    same reference. Every occurrence keeps its own initial prefix. -/
theorem realize_all (layout : Layout U V s₀) (idx : Fin q → Fin (w.length+1))
    (program : Fin d → SignedWord q)
    (ok : ∀ z, Legal O A S V H E (program z))
    (fit : ∀ z, (program z).length*H ≤ N)
    (rest : ∀ x, B₀ x → A x)
    (off : ∀ x, B₀ x → ∀ z, ∀ t ∈ program z, projection (O x) S V (E t.1) = (O x).A.one) :
    ∃ P : Dictionary b d, ∀ z, ExtraCalls.Balanced (P z) (copies (tail U V w) N) ∧
      (∀ x, A x → projection (O x) S (copies (tail U V w) N) (P z) =
        answer (O x) S U V s₀ idx E (program z)) ∧
      ∀ x, B₀ x → (O x).ψ (evalPositive G S (P z)) =
        (O x).ψ (evalPositive G S (copies (tail U V w) N)) := by
  obtain ⟨P,h⟩ := CosetWords.finite_selection (fun z P =>
    ExtraCalls.Balanced P (copies (tail U V w) N) ∧
      ∀ x, A x → projection (O x) S (copies (tail U V w) N) P =
        answer (O x) S U V s₀ idx E (program z))
      (fun z => read layout idx (ok z) (fit z))
  refine ⟨P,fun z => ⟨(h z).1,(h z).2,?_⟩⟩
  intro x hx
  apply (ExtraCalls.passed (O x).node.action).mp
  exact ((h z).2 x (rest x hx)).trans (quiet s₀ idx U (off x hx z))

end SWP.AtRows
