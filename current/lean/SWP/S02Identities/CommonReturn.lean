import SWP.S02Identities.Diagonal

/-! The common return property used by the quantitative sweep in Section 2. -/
namespace SWP
variable {k : Nat}

/-- Include the empty move as well as both letters, as in def:return. -/
def ShortMove (w : Word) : Prop := w = [] ∨ w = [.x] ∨ w = [.y]

def CommonReturn (k : Nat) (W : Word) : Prop :=
  ∀ (t : Table (Fin k)) (g : Word), ShortMove g →
    (∀ p q, InImage t W p → InImage t W q →
      run t p (g ++ W) = run t q (g ++ W) → p = q) ∧
    (∀ q, InImage t W q → ∃ p, InImage t W p ∧ run t p (g ++ W) = q)

theorem CommonReturn.letters {W : Word} (h : CommonReturn k W) : Returns k W := by
  intro t a
  have ha : ShortMove [a] := by
    cases a with
    | x => exact .inr (.inl rfl)
    | y => exact .inr (.inr rfl)
  exact h t [a] ha

end SWP
