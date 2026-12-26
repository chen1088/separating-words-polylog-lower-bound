import DFA.Automata
import DFA.LogEstimates

/-!
# Balanced identities on all finite state spaces
-/

/-! Identities at every sufficiently large degree in natural logarithms. -/
namespace DFA
noncomputable section
open Real LogEstimates
universe u

lemma length_bound {C k l : ℕ} (big : 256 ≤ k)
    (h : l ≤ 2^(C*(Nat.clog 2 k+1)^3)) :
    (l:ℝ) ≤ exp ((3^3*((C:ℝ)+1)) * log k ^ 3) := by
  let q := C*(Nat.clog 2 k+1)^3
  have b : (l:ℝ) ≤ 2^q := by exact_mod_cast h
  apply b.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  apply ((mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg q)).trans_eq (mul_one _)).trans
  unfold q
  push_cast
  obtain ⟨lo,_⟩ := ceil_le big
  have left := mul_le_mul (show (C:ℝ) ≤ (C:ℝ)+1 by linarith)
    (pow_le_pow_left₀ (by positivity) lo 3) (by positivity) (by positivity)
  apply left.trans
  exact le_of_eq (by ring)

theorem SharpInput.real_identities (h : SharpInput 3) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      (x.length:ℝ) ≤ exp (C * log k ^ 3) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y := by
  obtain ⟨C,N,all⟩ := SharpInput.all_degrees.{u} h
  refine ⟨3^3*((C:ℝ)+1),by positivity,N+256,?_⟩
  intro k hk
  obtain ⟨x,y,d,l,b,len,e⟩ := all k (by omega)
  exact ⟨x,y,d,l,b,length_bound (by omega) len,e⟩

end
end DFA
