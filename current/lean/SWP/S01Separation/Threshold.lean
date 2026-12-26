import SWP.S02Identities.Evaluation
import SWP.S01Separation.Balance

namespace SWP
variable {n k : Nat}

/-- Existential formulation of h_T(k) ≤ n. -/
def IdentityBudget (k n : Nat) : Prop :=
  ∃ u v : Word, TIdentity k u v ∧ u.length = v.length ∧ u.length ≤ n

theorem balanced_threshold {m : Nat} (h : IdentityBudget k m) (hn : 2 * m ≤ n) :
    ∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ Balanced u v ∧ Hard k u v := by
  obtain ⟨u, v, hid, he, hm⟩ := h
  rw [Nat.two_mul] at hn
  obtain ⟨z, hz⟩ := suffix_length (Nat.le_trans (Nat.add_le_add hm hm) hn)
  obtain ⟨hp, hb⟩ := exchange hid he z
  refine ⟨u ++ v ++ z, v ++ u ++ z, ?_, ?_, hp.1, hb, (evaluation_test hp.1).mp hp⟩ <;>
    rw [len_append, len_append, ← he, hz]
end SWP
