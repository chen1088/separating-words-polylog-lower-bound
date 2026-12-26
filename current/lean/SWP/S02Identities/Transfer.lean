import SWP.S02Identities.Interleave
import SWP.S01Separation.Threshold

namespace SWP
variable {k : Nat} {u v W : Word}

def PermTable (s : Table (Fin k)) : Prop := ∀ a : Letter,
  (∀ p q, s p a = s q a → p = q) ∧ (∀ q, ∃ p, s p a = q)

def SIdentity (k : Nat) (u v : Word) : Prop :=
  u ≠ v ∧ ∀ s : Table (Fin k), PermTable s → ∀ p, run s p u = run s p v

def InImage (t : Table (Fin k)) (W : Word) (p : Fin k) : Prop :=
  ∃ q, run t q W = p

/-- The letter cases of the return property required by the binary code. -/
def Returns (k : Nat) (W : Word) : Prop :=
  ∀ (t : Table (Fin k)) (a : Letter),
    (∀ p q, InImage t W p → InImage t W q →
       run t (t p a) W = run t (t q a) W → p = q) ∧
    (∀ q, InImage t W q → ∃ p, InImage t W p ∧ run t (t p a) W = q)

private def finiteSearch : (n : Nat) → (P : Fin n → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∃ i, P i)
  | 0, _, _ => isFalse fun ⟨i, _⟩ => Nat.not_lt_zero _ i.isLt
  | n+1, P, test =>
    let last : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
    let up : Fin n → Fin (n+1) := fun i => ⟨i.val, Nat.le_succ_of_le i.isLt⟩
    match test last with
    | isTrue h => isTrue ⟨last, h⟩
    | isFalse h =>
      match finiteSearch n (fun i => P (up i)) (fun i => test (up i)) with
      | isTrue he => isTrue (he.elim fun i hi => ⟨up i, hi⟩)
      | isFalse hn => isFalse fun ⟨i, hi⟩ =>
        (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt)).elim
          (fun e => h ((show i = last from Fin.ext e) ▸ hi))
          (fun lt => hn ⟨⟨i.val, lt⟩, hi⟩)

private instance imageDecision (t : Table (Fin k)) (w : Word) (q : Fin k) :
    Decidable (InImage t w q) := finiteSearch k (fun p => run t p w = q) fun _ => inferInstance

/-- Extend the permutation of EW by fixed points on its complement. -/
theorem Returns.extend (h : Returns k W) (t : Table (Fin k)) :
    ∃ s : Table (Fin k), PermTable s ∧
      ∀ p a, s (run t p W) a = run t (t (run t p W) a) W := by
  let s : Table (Fin k) := fun p a =>
    if InImage t W p then run t (t p a) W else p
  have inside (p : Fin k) (a : Letter) (hp : InImage t W p) : s p a = run t (t p a) W :=
    ite_eq_left hp
  have outside (p : Fin k) (a : Letter) (hp : ¬ InImage t W p) : s p a = p := ite_eq_right hp
  refine ⟨s, ?_, fun p a => inside _ a ⟨p, rfl⟩⟩
  intro a
  constructor
  · intro p q e
    by_cases hp : InImage t W p
    · rw [inside p a hp] at e
      by_cases hq : InImage t W q
      · rw [inside q a hq] at e
        exact (h t a).1 p q hp hq e
      · rw [outside q a hq] at e
        exact (hq ⟨t p a, e⟩).elim
    · rw [outside p a hp] at e
      by_cases hq : InImage t W q
      · rw [inside q a hq] at e
        exact (hp ⟨t q a, e.symm⟩).elim
      · rw [outside q a hq] at e
        exact e
  · intro q
    by_cases hq : InImage t W q
    · obtain ⟨p, hp, he⟩ := (h t a).2 q hq
      exact ⟨p, (inside p a hp).trans he⟩
    · exact ⟨q, outside q a hq⟩

/-- Algebraic part of `lem:transfer`. Construction and cost of W are separate. -/
theorem transfer (hw : Returns k W) (h : SIdentity k u v) :
    TIdentity k (code W u) (code W v) := by
  refine ⟨fun e => h.1 (code_injective W e), ?_⟩
  intro t p
  obtain ⟨s, hs, sim⟩ := hw.extend t
  rw [run_code sim, run_code sim, h.2 s hs]

end SWP
