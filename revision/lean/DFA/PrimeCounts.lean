import DFA.SimpleRounds
import Mathlib.NumberTheory.Primorial

/-!
# Saving the logarithm in alphabet preparation

For 2^(2t) ≤ B, there are at most 3B/t primes through B. Split at
2^t and use the primorial bound on the upper interval. Each prime
contributes at most one factor of the ambient degree.
-/
namespace DFA.Revision
noncomputable section
open Classical Finset NormalWords Assembly

variable {t r g B : ℕ}

lemma prime_count (large : 2^(2*t)≤B) : t*(smallPrimes B).card≤3*B := by
  let V := (smallPrimes B).filter fun p => 2^t≤p
  have sub : V ⊆ (range (B+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨prime,le⟩ := small_prime.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),prime⟩
  have prod : (2^t)^V.card ≤ primorial B := by
    rw [← prod_const]
    apply le_trans (b:=∏ p ∈ V, p)
    · exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ a => (mem_filter.mp a).2
    exact prod_le_prod_of_subset_of_one_le' sub fun _ a _ => (mem_filter.mp a).2.pos
  have big : t*V.card ≤ 2*B := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul,pow_mul]
    exact prod.trans (primorial_le_4_pow B)
  have small : t*2^t≤B := by
    apply le_trans _ large
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have incl : smallPrimes B ⊆ range (2^t) ∪ V := by
    intro p hp
    rcases lt_or_ge p (2^t) with a|b
    · exact mem_union_left _ (mem_range.mpr a)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,b⟩)
  have cap := (card_le_card incl).trans (card_union_le _ _)
  rw [card_range] at cap
  apply (Nat.mul_le_mul_left _ cap).trans
  rw [Nat.left_distrib]
  omega

def prep (r g : ℕ) := periodLog r+r*(smallPrimes (Assembly.cut r g)).card

lemma strip_cost (r g : ℕ) :
    Assembly.window r * strip (points r) (Assembly.cut r g) ≤ 2^prep r g := by
  rw [prep,pow_add,pow_mul]
  apply Nat.mul_le_mul_left
  rw [strip,← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    Nat.pow_log_le_self i (Nat.two_pow_pos r).ne'

lemma prep_bound (large : 2^(2*t)≤r+1) :
    t*prep r g ≤ 400*(r+1)*(r+1+g^2) := by
  have low : t≤r+1 :=
    (Nat.lt_two_pow_self (n:=t)).le.trans
      ((Nat.pow_le_pow_right (by decide) (show t≤2*t by omega)).trans large)
  have h := prime_count (B:=Assembly.cut r g) (t:=t) (large.trans (by unfold Assembly.cut; omega))
  unfold prep periodLog
  rw [Nat.left_distrib,mul_left_comm t r]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ low) (Nat.mul_le_mul_left r h)).trans
  unfold Assembly.cut
  nlinarith only [Nat.zero_le r,Nat.zero_le (g^2),Nat.zero_le (r^2),Nat.zero_le (r*g^2)]

end
end DFA.Revision
