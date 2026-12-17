import DFA.Frequent

/-!
# Choosing the primes excluded by a single quadratic

Sample only the scalar 1 + z. Count all periods hit by at least one
excluded prime. Cutting the list of primes back greedily avoids any
need for independence or estimates on intersections of prime events.
-/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r p h : ℕ} {H B : Finset ℕ}

def blocksAt (r z : ℕ) := (range (2^r+1)).filter (fun p => p.Prime ∧ failAt 1 p z)

def hit (H B : Finset ℕ) (h : ℕ) : Prop := ∃ p∈B, p ∣ residual (core H) h

def marked (H B : Finset ℕ) := H.filter (hit H B)

lemma ordinary (env : Periods r H) (hh : h∈H \ heavy H) :
    1/4 ≤ (die (2^r) (Nat.two_pow_pos _)).avg (fun z => bit (hit H (blocksAt r z) h)) := by
  obtain ⟨p,hp,d⟩ := surviving_prime env hh
  obtain ⟨large,small⟩ := env.large_prime (mem_sdiff.mp hh).1 hp d
  have l : (4:ℚ) ≤ p := by exact_mod_cast (by omega : 4≤p)
  have q : (2:ℚ)/p ≤ 1/2 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have lo : (1:ℚ)/4 ≤ (1-2/p)/2 := by linarith
  apply (lo.trans (single_fail (Nat.two_pow_pos r) hp (by omega) (Nat.coprime_one_right p) small)).trans
  apply Law.mono
  intro z _
  by_cases a : failAt 1 p z
  · have good : hit H (blocksAt r z) h :=
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small),hp,a⟩,d⟩
    rw [bit_true good]
    exact bit_le _
  rw [bit_false a]
  exact bit_nonneg _

theorem many_marked (env : Periods r H) (few : 2*(heavy H).card < H.card) :
    ∃ z < (2^r)^4, H.card ≤ 8*(marked H (blocksAt r z)).card := by
  let S := H \ heavy H
  let μ := die (2^r) (Nat.two_pow_pos _)
  let f (h z) := bit (hit H (blocksAt r z) h)
  obtain ⟨z,hz,high⟩ := μ.pick (fun z => ∑ h∈S, f h z)
  have low : (∑ _h∈S, (1:ℚ)/4) ≤ ∑ h∈S, μ.avg (f h) :=
    sum_le_sum fun _ e => ordinary env e
  rw [← μ.sum] at low
  have l := low.trans high
  unfold f at l
  rw [sum_const,nsmul_eq_mul,sum_bits] at l
  have n : S.card ≤ 4*(S.filter (hit H (blocksAt r z))).card := by
    have : (S.card:ℚ) ≤ 4*(S.filter (hit H (blocksAt r z))).card := by linarith
    exact_mod_cast this
  have sub : S.filter (hit H (blocksAt r z)) ⊆ marked H (blocksAt r z) := by
    intro h eh
    obtain ⟨e,k⟩ := mem_filter.mp eh
    exact mem_filter.mpr ⟨(mem_sdiff.mp e).1,k⟩
  have a : S.card+(heavy H).card = H.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨z,die_ok _ hz,by have := card_le_card sub; omega⟩

lemma one_more (H B : Finset ℕ) (p : ℕ) :
    (marked H (insert p B)).card ≤ (marked H B).card+(support (core H) H p).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro h e
  obtain ⟨mem,v,hv,d⟩ := mem_filter.mp e
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_union_right _ (mem_filter.mpr ⟨mem,d⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem,v,hv,d⟩)

lemma thin (env : Periods r H) (prime : ∀ p∈B, p.Prime)
    (enough : H.card ≤ 8*(marked H B).card) :
    ∃ C ⊆ B, H.card ≤ 8*(marked H C).card ∧ 4*(marked H C).card ≤ H.card := by
  induction B using Finset.induction_on with
  | empty =>
    have e : marked H ∅ = ∅ := by ext; simp [marked,hit]
    rw [e,card_empty] at enough
    have := env.nonempty.card_pos
    omega
  | @insert p B hp ih =>
    by_cases big : H.card ≤ 8*(marked H B).card
    · obtain ⟨C,s,b⟩ := ih (fun x h => prime x (mem_insert_of_mem h)) big
      exact ⟨C,s.trans (subset_insert _ _),b⟩
    have a := support_small env (prime p (mem_insert_self _ _))
    have b := one_more H B p
    exact ⟨_,Subset.rfl,enough,by omega⟩

theorem single_cut (env : Periods r H) (few : 2*(heavy H).card < H.card) :
    ∃ z < (2^r)^4, ∃ B ⊆ blocksAt r z,
      H.card ≤ 8*(marked H B).card ∧ 4*(marked H B).card ≤ H.card := by
  obtain ⟨z,hz,k⟩ := many_marked env few
  exact ⟨z,hz,thin env (fun _ h => (mem_filter.mp h).2.1) k⟩

end
end DFA.Splitting
