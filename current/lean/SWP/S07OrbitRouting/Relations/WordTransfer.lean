import SWP.S03GroupWords.Walk.PositiveAverage

/-!
# Positive spellings and averaged word laws

The signed-word estimate is specialized to the concrete positive-word map and
to the table-independent time average.  The latter has exact geometric mass.
-/
namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Positive letters as true-signed letters, preserving the original order. -/
def positiveToSigned {a : Nat} (w : PositiveWord a) : SignedWord a :=
  w.map (fun i => (i, true))

theorem positiveToSigned_length {a : Nat} : ∀ w : PositiveWord a,
    (positiveToSigned w).length = w.length
  | [] => rfl
  | _ :: w => congrArg Nat.succ (positiveToSigned_length w)

theorem evalPositive_asSigned {n a : Nat} (G : FinGroup n) (S : Fin a → Fin n) :
    ∀ w : PositiveWord a, evalWord G S (positiveToSigned w) = evalPositive G S w
  | [] => rfl
  | i :: w => by
      change G.mul (S i) (evalWord G S (positiveToSigned w)) =
        G.mul (S i) (evalPositive G S w)
      rw [evalPositive_asSigned G S w]

end SWP
