import Std

/-! Binary words act on the right, reading the head first. -/
namespace SWP

inductive Letter where
  | x | y
  deriving DecidableEq, Repr

abbrev Word := List Letter
abbrev Table (Q : Type) := Q → Letter → Q

def run {Q : Type} (t : Table Q) : Q → Word → Q
  | p, [] => p
  | p, a :: u => run t (t p a) u

@[simp] theorem run_append {Q : Type} (t : Table Q) (p : Q) (u v : Word) :
    run t p (u ++ v) = run t (run t p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => exact ih (t p a)

def occurrences (a : Letter) : Word → Nat
  | [] => 0
  | b :: w => occurrences a w + (if b == a then 1 else 0)

def Balanced (u v : Word) : Prop := ∀ a : Letter, occurrences a u = occurrences a v

/-- Pointwise equality avoids requiring function extensionality. -/
def Agrees (k : Nat) (u v : Word) : Prop :=
  ∀ (t : Table (Fin k)) (p : Fin k), run t p u = run t p v

def TIdentity (k : Nat) (u v : Word) : Prop := u ≠ v ∧ Agrees k u v

set_option genInjectivity false in
structure DFA (k : Nat) where
  step : Table (Fin k)
  start : Fin k
  final : Fin k → Prop

def DFA.accepts {k : Nat} (M : DFA k) (w : Word) : Prop :=
  M.final (run M.step M.start w)

/-- The comparison sep(u,v) > k, without taking a minimum. A start
    state already excludes DFAs with an empty state set. -/
def Hard (k : Nat) (u v : Word) : Prop :=
  ∀ (j : Nat), j ≤ k → ∀ M : DFA j, M.accepts u ↔ M.accepts v

end SWP
