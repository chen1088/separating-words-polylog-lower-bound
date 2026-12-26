import DFA.LogPaper
import DFA.RankScale

/-!
# Both length conventions, the uniform rank estimate and tips

The rank statement is uniform even when the permitted length
approaches the base-two logarithm. For the application to 0-pan
automata we use only the condition on the targets of the letter 1.
-/
namespace DFA.Revision.Paper
noncomputable section
open Real
universe u

lemma tip_bound {σ : Type u} [Fintype σ] (A : DFA Bool σ) (tips : Finset σ)
    (lands : ∀ s, A.step s true∈tips) :
    wordRank A [true]≤tips.card := by
  have incl : Set.range (fun s => A.evalFrom s [true]) ⊆ (↑tips : Set σ) := by
    rintro _ ⟨s,rfl⟩
    exact lands s
  exact (Set.ncard_le_ncard incl).trans_eq (Set.ncard_coe_Finset tips)

variable (h : Verification.Tables)
include h

theorem extrema :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N,
      exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (separationNumber n:ℝ) ∧
      separationNumber n ≤ Rank.atMost n := by
  obtain ⟨c,pos,N,H⟩ := family_bound h
  refine ⟨c,pos,N,?_⟩
  intro n hn
  obtain ⟨l,r⟩ := H n hn
  exact ⟨l.trans (by exact_mod_cast r),Rank.exact_le n⟩

/-- The full rank corollary with w = n/2^d in the reals. -/
theorem rank_uniform :
    ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, ∀ n d : ℕ, (B:ℝ)≤Rank.scale n d →
      ∃ x y : Word, x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b=y.count b) ∧
        ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
          ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
          ∀ z : Word, z.length≤d →
            exp (c*(log (Rank.scale n d)*log (log (Rank.scale n d)))^(1/3:ℝ)) ≤
              (wordRank A z:ℝ) := by
  obtain ⟨c,pos,B,H⟩ := Rank.uniform.{u} (integer_separation h)
  refine ⟨c,pos,B,?_⟩
  intro n d large
  obtain ⟨x,y,⟨ne,hx,hy,same⟩,need⟩ := H n d large
  exact ⟨x,y,ne,hx,hy,same rfl,need⟩

theorem tips :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length=n ∧ y.length=n ∧ (∀ b : Bool, x.count b=y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ) (D : Finset σ),
        (∀ s, A.step s true ∈ D) → ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        exp (c * (log n * log (log n))^(1/3:ℝ)) ≤ (D.card:ℝ) := by
  obtain ⟨c,pos,N,H⟩ := rank_fraction.{u} h (1/2) (by norm_num) (by norm_num)
  refine ⟨c,pos,N+256,?_⟩
  intro n hn
  obtain ⟨x,y,ne,hx,hy,same,need⟩ := H n (by omega)
  refine ⟨x,y,ne,hx,hy,same,?_⟩
  intro σ _ A D lands sep
  have room : (([true].length:ℕ):ℝ) ≤ 1/2*(log n/log 2) := by
    rw [List.length_singleton,Nat.cast_one,← mul_div_assoc]
    apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [(LogEstimates.large (show 256≤n by omega)).1,LogEstimates.unit]
  exact (need σ A sep [true] room).trans (by exact_mod_cast tip_bound A D lands)

end
end DFA.Revision.Paper
