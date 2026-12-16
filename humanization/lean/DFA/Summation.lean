import DFA.Comparisons
import DFA.PrimitiveInput
import DFA.Inversion

/-!
# Summation over the dyadic scales
-/

/-! Separate the cost linear in the scale from the diameter
term. Only the latter carries an iterated logarithm. -/
namespace DFA.Assembly
open Descent
variable {g c a r : ℕ}

def levels (r : ℕ) := Nat.log 2 (r+1)+1

def fixedAll := 2000+5000000000*33^3
def diameterCost (a : ℕ) := 1320*a*6^4*4

lemma log_model (pg : 0<g) :
    modelLog r g + 1 ≤ 33*(r+1)*g := by
  have m : 1≤(r+1)*g := Nat.mul_pos (Nat.succ_pos r) pg
  unfold modelLog
  rw [Nat.mul_assoc,show (33:ℕ)=32+1 by omega,Nat.succ_mul 32]
  exact Nat.add_le_add_left m _

lemma levels_pos (r : ℕ) : 0<levels r := Nat.succ_pos _

lemma log_degree (cap : g≤2*(r+1)) :
    Nat.log 2 (g+4+1)+1 ≤ 4*levels r := by
  have h : g+4+1 ≤ 2^3*(r+1) := by omega
  have p := Nat.lt_pow_succ_log_self (by decide : 1<2) (r+1)
  have q : g+4+1 < 2^(3+levels r) := by
    rw [pow_add]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left p (by decide))
  have low := Nat.log_lt_of_lt_pow (by omega : g+4+1≠0) q
  have := levels_pos r
  omega

lemma diameter_term (pg : 0<g) (cap : g≤2*(r+1)) :
    1320*startLog a g ≤ diameterCost a * levels r * g^4 := by
  have h : g+4+1≤6*g := by omega
  apply (Nat.mul_le_mul_left 1320 (Nat.mul_le_mul
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 4)) (log_degree cap))).trans
  exact le_of_eq (by unfold diameterCost; ring)

end DFA.Assembly

/-! Divide the logarithmic cost of one level by its spacing. -/
namespace DFA.Assembly
open Descent Finset
variable {g c a r y v : ℕ}

def unitFee (a r g : ℕ) :=
  fixedAll * (r+1)^3 + diameterCost a * levels r * g^3

lemma constant_term (pg : 0<g) :
    2000*(r+1)^3+5000000000*(wide r+1)^3 ≤
      (2000+5000000000*33^3)*((r+1)^3*g) := by
  have bd : wide r+1 ≤ 33*(r+1) := by unfold wide; omega
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 5000000000 (Nat.pow_le_pow_left bd 3)) _).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pg))
  exact le_of_eq (by ring)

theorem level_cost (pg : 0<g) (cap : g≤2*(r+1)) :

    levelFee a r g ≤ g * unitFee a r g := by
  calc
    _ = (2000*(r+1)^3 + 5000000000*(wide r+1)^3) + 1320*startLog a g := by
      unfold levelFee naturalFee fee Stream.altCost
      ring
    _ ≤ (2000+5000000000*33^3)*((r+1)^3*g) + diameterCost a * levels r * g^4 :=
      Nat.add_le_add (constant_term pg) (diameter_term pg cap)
    _ = _ := by unfold unitFee fixedAll; ring

end DFA.Assembly

/-! Recover vanishing for the original map from its range restriction. -/
namespace DFA.Descent
noncomputable section
open Classical
variable {P : Type} [Group P] {H : ℕ → Subgroup P} {n t a r : ℕ}

lemma from_range {G : Type} [Group G] (f : H t →* G)
    (done : Gone H t a f.rangeRestrict) : Gone H t a f :=
  fun x hx => congrArg Subtype.val (done x hx)

end
end DFA.Descent

/-! A single history of literal binary codes. Only the initial
2^r points and external constants enter the cost. -/
namespace DFA.Assembly
noncomputable section
open Classical NormalWords Descent Finset
variable {c a r : ℕ}

def history (r : ℕ) (next : ℕ → State r → State r) : ℕ → State r
  | 0 => Code.start (by unfold limit; omega)
  | t+1 => next t (history r next t)

end
end DFA.Assembly

/-! Count how often a level is used, including a possibly
incomplete final period. -/
namespace DFA.Assembly
open Descent Finset
variable {g c a r t u v : ℕ}

lemma weighted (hg : 0<g) (t v : ℕ) :
    (∑ i ∈ range t, if g ∣ (i+1) then g*v else 0)+(t%g)*v=t*v := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.mod_lt t hg
    rw [sum_range_succ,Nat.succ_mul,← ih,← Nat.mod_add_mod t g 1]
    have div : g ∣ (t+1) ↔ (t%g+1)%g=0 := by rw [Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
    by_cases e : t%g+1=g
    · rw [if_pos (div.mpr (by rw [e,Nat.mod_self])),e,Nat.mod_self,zero_mul,add_zero]
      have eq : (t%g+1)*v=g*v := congrArg (· * v) e
      rw [Nat.succ_mul] at eq
      omega
    have small : t%g+1 < g := by omega
    rw [if_neg (mt div.mp (by rw [Nat.mod_eq_of_lt small]; omega)),Nat.mod_eq_of_lt small,
      add_zero,Nat.succ_mul,add_assoc]

end DFA.Assembly

/-! Summing the diameter contribution costs only a constant
multiple of the last scale cubed. -/
namespace DFA.Assembly
open Descent Finset
variable {r a c : ℕ}

lemma powers_three (n : ℕ) :
    (∑ i ∈ range (n+1), ((2:ℕ)^i)^3) ≤ 2*(2^n)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ (2:ℕ) n,mul_pow]
    apply (Nat.add_le_add_right ih _).trans
    omega

lemma cubes (r : ℕ) :
    (∑ i ∈ range (height r+1), ((2:ℕ)^i)^3) ≤ 16*(r+1)^3 := by
  apply (powers_three _).trans
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (eligible (le_refl (height r))) 3)).trans
  exact le_of_eq (by ring)

lemma count_levels (r : ℕ) : height r+1 ≤ 2*levels r := by
  have := height_le r
  unfold levels
  omega

def perStage (a : ℕ) := 1000+2*fixedAll+16*diameterCost a

theorem avg_cost (a r : ℕ) :
    fee r 0 + (∑ i ∈ range (height r+1), unitFee a r (2^i)) ≤
      perStage a * (r+1)^3 * levels r := by
  unfold unitFee fee
  rw [add_zero,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  apply (Nat.add_le_add (Nat.le_mul_of_pos_right _ (levels_pos r)) (Nat.add_le_add
    (Nat.mul_le_mul_right _ (count_levels r)) (Nat.mul_le_mul_left _ (cubes r)))).trans
  exact le_of_eq (by unfold perStage; ring)

end DFA.Assembly

/-! The iterated logarithm in the cost of positive inversion
is attached to the square of the order bit length. -/
namespace DFA.Assembly
open Descent Finset
variable {r g : ℕ}

lemma list_log (cap : g≤2*(r+1)) :
    Nat.log 2 (modelLog r g+1)+1 ≤ 9*levels r := by
  have fit : modelLog r g+1 ≤ 2^7*(r+1)^2 := by
    unfold modelLog
    nlinarith [Nat.mul_le_mul_left (r+1) cap]
  have small : r+1 < 2^levels r := Nat.lt_pow_succ_log_self (by decide) _
  have lt : modelLog r g+1 < 2^(7+levels r*2) := by
    rw [pow_add,pow_mul]
    exact fit.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left small (by decide : (2:ℕ)≠0)) (by decide))
  have h : Nat.log 2 (modelLog r g+1)<7+levels r*2 := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) lt
  have := levels_pos r
  omega

def listUnit (r g : ℕ) :=
  Uniform.maskFee * (132*(r+1)^3 + 9801*(r+1)^2*levels r*g)

theorem list_cost (pg : 0<g) (cap : g≤2*(r+1)) :
    listPrice r g ≤ g*listUnit r g := by
  have a : periodLog r+1 ≤ 2*(r+1) := by unfold periodLog; omega
  have b : modelLog r g+1 ≤ 33*(r+1)*g := log_model pg
  unfold listPrice Uniform.maskPrice Uniform.basicSize
  rw [Uniform.scale_eq]
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) b)
    (Nat.mul_le_mul b (Nat.mul_le_mul b (list_log cap))))).trans
  exact le_of_eq (by unfold listUnit; ring)

lemma powers_one (n : ℕ) : (∑ i ∈ range (n+1), (2:ℕ)^i) ≤ 2*(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ (2:ℕ) n]
    omega

lemma sum_lists (r : ℕ) :
    (∑ i ∈ range (height r+1), listUnit r (2^i)) ≤
      (Uniform.maskFee*39468)*(r+1)^3 * levels r := by
  have k := (powers_one (height r)).trans (Nat.mul_le_mul_left _ (eligible (le_refl (height r))))
  unfold listUnit
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (count_levels r))
    (Nat.mul_le_mul_left _ k))).trans
  exact le_of_eq (by ring)

end DFA.Assembly
