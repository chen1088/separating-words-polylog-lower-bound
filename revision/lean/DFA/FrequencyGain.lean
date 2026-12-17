import DFA.ActionDays

/-!
# Frequency accounting for the new calendar

At index i the scale g is t times 2^i and the period is 2^i.
The two parts of the average charge form opposite geometric sums.
-/
namespace DFA.Revision
noncomputable section
open Finset Assembly
variable {r t i n c : ℕ}

def lastLevel (r t : ℕ) := Nat.log 2 (2*(r+1)/t)
def rate (c r t i : ℕ) := c*(r+1)*((r+1)/2^i+2*level t i)
def segment (c r t j n : ℕ) :=
  foundation*(r+1)^2 + ∑ i ∈ range n, if 2^i ∣ j+1 then c*price r (level t i) t else 0
def tick (c r t j : ℕ) := segment c r t j (lastLevel r t+1)
def run (c r t n : ℕ) := ∑ j ∈ range n, tick c r t j

structure Settings (r t : ℕ) : Prop where
  large : 128≤t
  space : 2^(512*t)≤r+1

lemma Settings.pos (h : Settings r t) : 0<t := by have := h.large; omega
lemma Settings.room (h : Settings r t) : t≤r+1 :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
    (show t≤512*t by omega)).trans h.space)

lemma Settings.scales (h : Settings r t) (i : ℕ) :
    i≤lastLevel r t ↔ level t i≤2*(r+1) := by
  have b : 0<2*(r+1)/t := Nat.div_pos (by have := h.room; omega) h.pos
  rw [lastLevel,← Nat.pow_le_iff_le_log (by decide : 1<2) b.ne',
    Nat.le_div_iff_mul_le h.pos,mul_comm,level]

lemma Settings.range (h : Settings r t) (le : i≤lastLevel r t) :
    Range r (level t i) t :=
  ⟨h.pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _),(h.scales _).mp le,h.space⟩

lemma at_rate (c r i : ℕ) (p : 0<t) :
    c*price r (level t i) t≤2^i*rate c r t i := by
  have sq : level t i ^ 2/t = 2^i*level t i := by
    rw [pow_two,level,Nat.mul_assoc,Nat.mul_div_cancel_left _ p]
  have l : r+1+level t i ^2/t ≤ 2^i*((r+1)/2^i+2*level t i) := by
    rw [sq,Nat.left_distrib]
    have a := Nat.lt_mul_div_succ (r+1) (Nat.two_pow_pos i)
    rw [Nat.mul_succ] at a
    have b := Nat.le_mul_of_pos_right (2^i) (Nat.mul_pos p (Nat.two_pow_pos i))
    unfold level
    linarith only [a,b]
  apply (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (r+1) l)).trans
  unfold rate
  exact le_of_eq (by ring)

lemma frequency (p : 0<t) (c r i n : ℕ) :
    (∑ j ∈ range n, if 2^i ∣ j+1 then c*price r (level t i) t else 0) ≤ n*rate c r t i := by
  rw [← weighted (Nat.two_pow_pos i) n (rate c r t i)]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro j _
  split
  · exact at_rate c r i p
  exact le_rfl

lemma rates (h : Settings r t) (c : ℕ) :
    (∑ i ∈ range (lastLevel r t+1), rate c r t i)≤10*c*(r+1)^2 := by
  let N := lastLevel r t
  have up : level t N≤2*(r+1) := (h.scales N).mp le_rfl
  have a : (∑ i ∈ range (N+1), level t i) ≤ 4*(r+1) := by
    unfold level at *
    rw [← mul_sum]
    apply (Nat.mul_le_mul_left _ (powers_one N)).trans
    linarith
  have b : (∑ i ∈ range (N+1), ((r+1)/2^i+2*level t i)) ≤ 10*(r+1) := by
    rw [sum_add_distrib,← mul_sum]
    have := reverse_powers (r+1) (N+1)
    omega
  unfold rate
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ b).trans
  exact le_of_eq (by ring)

lemma run_price (h : Settings r t) (c n : ℕ) :
    run c r t n ≤ n*((foundation+10*c)*(r+1)^2) := by
  unfold run tick segment
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_comm,add_mul foundation,mul_add n]
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left n (rates h c))
  rw [mul_sum]
  exact sum_le_sum fun i _ => frequency h.pos _ _ _ _

def total (c r t : ℕ) := run c r t (1+128*r/t)

theorem total_price (h : Settings r t) (c : ℕ) :
    total c r t*t ≤ 129*(foundation+10*c)*(r+1)^3 := by
  have u : (1+128*r/t)*t≤129*(r+1) := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (128*r) t
    have := h.room
    omega
  apply (Nat.mul_le_mul_right _ (run_price h c _)).trans
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ u).trans
  exact le_of_eq (by ring)

end
end DFA.Revision
