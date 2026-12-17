import DFA.Comparisons
import DFA.PrimitiveInput
import DFA.Inversion

/-!
# Summation over the dyadic scales
-/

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

/-! Collect the price of a visit. The constant depends on the diameter
constant but is independent of the degree and the scale. -/
namespace DFA.Assembly
open Descent Finset
variable {g a r : ℕ}

def stepPrice (a r g : ℕ) := levelFee a r g + listPrice r g

def units (a : ℕ) := 6000000000000+600000*a+130*Uniform.maskFee+200

lemma natural_cost (pg : 0<g) (cap : g≤2*(r+1)) :
    levelFee a r g ≤ (6000000000000+600000*a)*((r+1)*(r+1+g^2)) := by
  have lit : 2000*(r+1)^2+5000000000*(wide r+1)^2 ≤
      6000000000000*((r+1)*(r+1+g^2)) := by
    unfold wide
    nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (g^2),Nat.zero_le (r*g^2)]
  have k : (g+4+1)^3≤(6*g)^3 := Nat.pow_le_pow_left (by omega) _
  have e : 1320*(g+4+1)^3≤600000*((r+1)*(r+1+g^2)) := by
    nlinarith only [k,Nat.mul_le_mul_right (g^2) cap,Nat.zero_le (g^2),
      Nat.zero_le (r*g^2),Nat.zero_le r,Nat.zero_le (r^2)]
  unfold levelFee naturalFee Stream.altCost fee startLog
  nlinarith only [lit,Nat.mul_le_mul_left a e]

lemma model_cost (r g : ℕ) :
    listPrice r g ≤ (130*Uniform.maskFee+200)*((r+1)*(r+1+g^2)) := by
  have m : Uniform.basicSize (periodLog r) (modelLog r g)≤130*((r+1)*(r+1+g^2)) := by
    unfold Uniform.basicSize periodLog modelLog orderLimit
    nlinarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (g^2),Nat.zero_le (r*g^2)]
  unfold listPrice Uniform.maskPrice surcharge
  nlinarith only [Nat.mul_le_mul_left Uniform.maskFee m,Nat.zero_le r,Nat.zero_le (r^2)]

lemma visit (pg : 0<g) (cap : g≤2*(r+1)) :
    stepPrice a r g ≤ units a*((r+1)*(r+1+g^2)) := by
  apply (Nat.add_le_add (natural_cost pg cap) (model_cost r g)).trans
  exact le_of_eq (by unfold units; ring)

def average (a r g : ℕ) := units a*(r+1)*((r+1)/g+2*g)

lemma by_frequency (pg : 0<g) (cap : g≤2*(r+1)) :
    stepPrice a r g ≤ g*average a r g := by
  have e : r+1+g^2 ≤ g*((r+1)/g+2*g) := by
    have := Nat.mod_add_div (r+1) g
    nlinarith [Nat.mod_lt (r+1) pg]
  apply (visit pg cap).trans
  apply (Nat.mul_le_mul_left (units a) (Nat.mul_le_mul_left (r+1) e)).trans
  exact le_of_eq (by unfold average; ring)

lemma powers_one (n : ℕ) : (∑ i ∈ range (n+1), (2:ℕ)^i) ≤ 2*(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ (2:ℕ) n]
    omega


lemma reverse_powers (m n : ℕ) :
    (∑ i ∈ range n, m/2^i) ≤ 2*m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero,Nat.div_one]
    simp_rw [pow_succ',← Nat.div_div_eq_div_mul]
    have := ih (m/2)
    omega

lemma average_sum (a r : ℕ) :
    (∑ i ∈ range (height r+1), average a r (2^i)) ≤ 10*units a*(r+1)^2 := by
  have p := (powers_one (height r)).trans (Nat.mul_le_mul_left 2 (eligible le_rfl))
  have bound : (∑ i ∈ range (height r+1), ((r+1)/2^i + 2*2^i)) ≤ 10*(r+1) := by
    rw [sum_add_distrib,← mul_sum]
    have := reverse_powers (r+1) (height r+1)
    omega
  unfold average
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ bound).trans
  exact le_of_eq (by ring)

end DFA.Assembly
