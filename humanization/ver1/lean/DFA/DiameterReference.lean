import DFA.LogEstimates
import DFA.DiameterRecursion

/-!
# The undirected diameter estimate and its dyadic form
-/

/-! The undirected alternating-group part of the main theorem of
Helfgott and Seress. The constants precede the generating set.
Allowing inverse letters realizes the undirected Cayley graph. -/
namespace DFA.Reference
noncomputable section
open Real LogEstimates DiameterProof
variable {n j c : ℕ}

def HelfgottSeress : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ X : Set (alternatingGroup (Fin n)),
    Subgroup.closure X = ⊤ → ∀ g, ∃ w : List (alternatingGroup (Fin n)),
      w.prod = g ∧ (w.length:ℝ) ≤ exp (C * log n ^ 4 * log (log n)) ∧
      ∀ x ∈ w, x ∈ X ∨ x⁻¹ ∈ X

lemma dyadic_length {C : ℝ} (bound : C ≤ c) (hn : 256 ≤ n)
    (le : n ≤ 2^j) :
    exp (C * log n ^ 4 * log (log n)) ≤
    ((2^(c*(j+1)^4*(Nat.log 2 (j+1)+1)):ℕ):ℝ) := by
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [Nat.cast_pow,log_pow]
  push_cast
  obtain ⟨l,ll⟩ := large hn
  have low : log n ≤ (j:ℝ)+1 := by
    have h := real_le (by omega) le
    have h' := mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (α:=ℝ) j)
    linarith
  have hi : log (log n) ≤ ((Nat.log 2 (j+1):ℝ)+1)*log 2 := by
    have up := upper (Nat.succ_pos j)
    rw [Nat.cast_succ] at up
    exact (log_le_log (by linarith) low).trans up
  rw [mul_assoc ((c:ℝ) * _ ^ 4)]
  exact mul_le_mul (mul_le_mul bound (pow_le_pow_left₀ (by linarith) low _) (by positivity)
    (by positivity)) hi (by linarith) (by positivity)

theorem diameter_of_helfgott_seress (h : HelfgottSeress) :
    ∃ c, Assembly.DiameterBound c := by
  obtain ⟨C,_,N,h⟩ := h
  obtain ⟨b,hb⟩ := exists_nat_gt C
  let M := N+256
  let c := b+M^M
  refine ⟨c,?_⟩
  intro j n _ le X gen
  by_cases big : M ≤ n
  · have cap : C ≤ (c:ℝ) := hb.le.trans (by exact_mod_cast Nat.le_add_right b (M^M))
    intro g
    obtain ⟨w,eq,len,letters⟩ := h n (by unfold M at big; omega) X gen g
    refine ⟨w,eq,?_,letters⟩
    exact_mod_cast len.trans (dyadic_length cap (by unfold M at big; omega) le)
  apply (realise n X gen).weaken
  have sm : worst n ≤ M^M := initial (by omega) (by unfold M; omega)
  apply (le_trans sm (Nat.le_add_left _ b)).trans
  apply Nat.lt_two_pow_self.le.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_mul_of_pos_right c (Nat.pow_pos (Nat.succ_pos j))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end
end DFA.Reference
