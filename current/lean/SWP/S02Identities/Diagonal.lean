import SWP.Foundations.Iteration
import SWP.S02Identities.Transfer
namespace SWP

/-- A self-map of a finite invariant subset that is injective on the subset
    is surjective there. Use the orbit of the requested target itself. -/
theorem onto_image {k : Nat} (P : Fin k → Prop) (f : Fin k → Fin k)
    (closed : ∀ p, P p → P (f p))
    (inj : ∀ p q, P p → P q → f p = f q → p = q) :
    ∀ q, P q → ∃ p, P p ∧ f p = q := by
  intro q hq
  have stay (n : Nat) : P (walk f q n) := by
    induction n with
    | zero => exact hq
    | succ n ih => exact closed _ ih
  have retract (i j : Nat) (lt : i < j) (e : walk f q i = walk f q j) :
      ∃ p, P p ∧ f p = q := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact (Nat.lt_irrefl _ lt).elim
      | succ j => exact ⟨walk f q j, stay j, e.symm⟩
    | succ i ih =>
      cases j with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ lt) (inj _ _ (stay i) (stay j) e)
  obtain ⟨i,j,lt,_,e⟩ := repetition k (fun i => (walk f q i).val) (fun i _ => (walk f q i).isLt)
  exact retract i j lt (Fin.ext e)

/-- A diagonal pair action. A word must act on both coordinates at once. -/
def pairRun {Q : Type} (t : Table Q) (pq : Q × Q) (w : Word) : Q × Q :=
  (run t pq.1 w, run t pq.2 w)

def ClosedPair {Q : Type} (t : Table Q) (moves : Word → Prop) (pq : Q × Q) : Prop :=
  ∀ w, moves w → ∃ z : Word, pairRun t (pairRun t pq w) z = pq

/-- A pair that returns after a move cannot have collapsed under it. -/
theorem no_collapse {Q : Type} {t : Table Q} {p q : Q} {moves : Word → Prop}
    (closed : ClosedPair t moves (p,q)) {w : Word} (hw : moves w)
    (e : run t p w = run t q w) : p = q := by
  obtain ⟨z,hz⟩ := closed w hw
  have hp : run t (run t p w) z = p := congrArg Prod.fst hz
  have hq : run t (run t q w) z = q := congrArg Prod.snd hz
  rw [e] at hp
  exact hp.symm.trans hq

end SWP
