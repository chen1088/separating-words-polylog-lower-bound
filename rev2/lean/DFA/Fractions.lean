import DFA.CubicPaper

/-!
# The logarithmic range, with a real coefficient
-/
namespace DFA.Cubic
noncomputable section
open Real
universe u

lemma choose_margin {α : ℝ} (hi : α<1) :
    ∃ a : ℕ, 1≤a ∧ α*(a+2)≤a-1 := by
  obtain ⟨a,s⟩ := exists_nat_gt (3/(1-α))
  have fit := (div_lt_iff₀ (by linarith : 0<1-α)).mp s
  have non : (0:ℝ)<a := lt_trans (by exact div_pos (by norm_num) (by linarith)) s
  exact ⟨a,by exact_mod_cast non,by linarith⟩

lemma fraction_room {a n : ℕ} {α : ℝ} (lo : 0≤α) (fit : α*(a+2)≤a-1)
    (pos : 0<n) (big : a≤ShortWords.scale a n) :
    α*(log n/log 2) ≤ (a*(Nat.log 2 n/(a+2)):ℕ) := by
  let m := ShortWords.scale a n
  have p : 0<log 2 := by linarith [LogEstimates.half]
  have t : Nat.log 2 n+1 ≤ (a+2)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have u : log n/log 2 ≤ ((a:ℝ)+2)*((m:ℝ)+1) := by
    apply ((div_le_iff₀ p).mpr (LogEstimates.upper pos)).trans
    exact_mod_cast t
  have v : (a:ℝ)≤m := by exact_mod_cast big
  change _ ≤ ((a*m:ℕ):ℝ)
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left u lo).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right fit (by positivity : (0:ℝ)≤m+1)).trans
  linarith

/-- The asymptotic formulation in the abstract. The upper limit
on the read length has no floor or asymptotic error term. -/
theorem rank_fraction (h : Inputs) (α : ℝ) (lo : 0≤α) (hi : α<1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, (z.length:ℝ) ≤ α*(log n/log 2) →
        exp (c * (log n)^(1/3:ℝ)) ≤ (wordRank A z : ℝ) := by
  obtain ⟨a,ha,fit⟩ := choose_margin hi
  obtain ⟨M,high⟩ := ShortWords.scale_large a a
  obtain ⟨c,pc,N,ok⟩ := short_word_ranks.{u} h a ha
  refine ⟨c,pc,M+N+1,?_⟩
  intro n hn
  obtain ⟨x,y,d,l,r,b,all⟩ := ok n (by omega)
  refine ⟨x,y,d,l,r,b,?_⟩
  intro σ _ A ne z len
  apply all σ A ne z
  have := len.trans (fraction_room lo fit (by omega : 0<n) (high n (by omega)))
  exact_mod_cast this

end
end DFA.Cubic
