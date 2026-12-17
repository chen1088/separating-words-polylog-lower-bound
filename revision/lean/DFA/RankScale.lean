import DFA.RankComparison
import DFA.LogGain

/-!
# The rank bound at scale n divided by 2 to the d

The threshold on this real quotient and the constant in the
exponential are independent of both parameters. No choice of a
fixed fraction of the logarithm is required.
-/
namespace DFA.Revision.Rank
noncomputable section
open Real Tour
universe u
variable {n d m : ℕ}

def scale (n d : ℕ) : ℝ := n / (2:ℝ)^d

lemma round (n d : ℕ) : scale n d ≤ 2*((shrink n d:ℝ)+2) := by
  let b := blockLength d
  let m := shrink n d
  have loss : b+1≤2*2^d := by
    have : d<2^d := Nat.lt_two_pow_self
    unfold b blockLength
    omega
  have le : n ≤ (b+1)*(m+2) := by
    have h : n-b<(b+1)*(m+1) := Nat.lt_mul_div_succ (n-b) (by omega)
    nlinarith [show n≤n-b+b by omega]
  have cap := le.trans (Nat.mul_le_mul_right (m+2) loss)
  rw [mul_right_comm] at cap
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^d)).mpr
  exact_mod_cast cap

lemma log_cost {w : ℝ} (large : 256≤m) (lo : 256≤w) (hi : w≤2*((m:ℝ)+2)) :
    log w * log (log w) ≤ 4*(log m * log (log m)) := by
  have hm : 256≤(m:ℝ) := by exact_mod_cast large
  have h := LogEstimates.large large
  have l : 4≤log w := by
    have e := (LogEstimates.large (le_refl 256)).1
    exact e.trans (log_le_log (by norm_num) (by norm_num; exact lo))
  have u : log w≤2*log m := by
    have a := log_le_log (by linarith : 0<w) (hi.trans (by nlinarith : 2*((m:ℝ)+2)≤(m:ℝ)^2))
    rwa [log_pow,Nat.cast_ofNat] at a
  have v : log (log w)≤2*log (log m) := by
    have a := log_le_log (by linarith : 0<log w)
      (u.trans (by nlinarith [h.1] : 2*log m≤(log m)^2))
    rwa [log_pow,Nat.cast_ofNat] at a
  exact (mul_le_mul u v (log_nonneg (by linarith)) (by linarith [h.1])).trans_eq (by ring)

lemma rescale {c w : ℝ} (hc : 0<c) (large : 256≤m) (lo : 256≤w)
    (hi : w≤2*((m:ℝ)+2)) :
    exp (c/4^(1/3:ℝ)*(log w * log (log w))^(1/3:ℝ)) ≤
      exp (c*(log m * log (log m))^(1/3:ℝ)) := by
  have hm := LogEstimates.large large
  have pos : 1 ≤ log w := by
    have a := (LogEstimates.large (le_refl 256)).1
    have b : log (256:ℕ) ≤ log w := log_le_log (by norm_num) (by norm_num; exact lo)
    linarith
  have p := rpow_le_rpow (mul_nonneg (by linarith) (log_nonneg pos))
    (log_cost large lo hi) (by norm_num : 0≤(1/3:ℝ))
  rw [mul_rpow (by norm_num : (0:ℝ)≤4) (mul_nonneg (by linarith [hm.1]) (by linarith [hm.2]))] at p
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left p (by positivity : 0≤c/4^(1/3:ℝ))).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma all_lengths (big : 2≤shrink n d) :
    ∃ X Y : Word, Pair true n X Y ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (X ∈ A.accepts ↔ Y ∈ A.accepts) →
        ∀ z : Word, z.length≤d → Search.states (shrink n d)≤wordRank A z := by
  by_cases pos : 1≤d
  · exact balanced pos big
  have h : d=0 := by omega
  subst d
  have e : shrink n 0=n := by simp [shrink,blockLength]
  rw [e] at big ⊢
  obtain ⟨ne,hx,hy,same⟩ := Search.pair_valid big
  refine ⟨_,_,⟨ne,hx,hy,fun _ => same⟩,?_⟩
  intro σ _ A sep z hz
  rw [List.length_eq_zero_iff.mp (by omega : z.length=0),wordRank]
  have id : Set.range (fun s => A.evalFrom s [])=Set.univ :=
    Set.range_eq_univ.mpr (fun s => ⟨s,rfl⟩)
  rw [id,Set.ncard_univ,Nat.card_eq_fintype_card]
  exact Search.le_card A big sep

theorem uniform (h : Inverted Search.states) :
    ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, ∀ n d : ℕ, (B:ℝ)≤scale n d →
      ∃ x y : Word, Pair true n x y ∧
        ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
          ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
          ∀ z : Word, z.length≤d →
            exp (c*(log (scale n d)*log (log (scale n d)))^(1/3:ℝ)) ≤ (wordRank A z:ℝ) := by
  obtain ⟨c,pos,N,H⟩ := h.real_bound
  refine ⟨c/4^(1/3:ℝ),by positivity,2*(N+256+2),?_⟩
  intro n d large
  push_cast at large
  have up := round n d
  have le : N+256≤shrink n d := by
    have e : (N:ℝ)+256≤shrink n d := by linarith
    exact_mod_cast e
  obtain ⟨x,y,p,need⟩ := all_lengths.{u} (n:=n) (d:=d) (by omega)
  refine ⟨x,y,p,?_⟩
  intro σ _ A sep z hz
  refine (rescale pos (by omega) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]) up).trans ?_
  exact (H (shrink n d) (by omega)).trans (by exact_mod_cast need σ A sep z hz)

end
end DFA.Revision.Rank
