import DFA.FullRows

/-!
# Assembling the period tree

The r+1 extra sweeps at a binary node cost O(r+1) bits of length.
The tree has depth O(r+1) when the square of the section order
budget is at most r+1. The leaf cost is quadratic under the same
hypothesis.
-/
namespace DFA.Deep
noncomputable section
open Classical Splitting Resilient

variable {D r E M d : ℕ} {P : Finset Key} {w : List Bool}

lemma dbl (s : ℕ) : 2^s+1 ≤ 2^(s+1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n:=s)
  omega

theorem middle_cost (c : Config D r E) :
    Delta.middle D.factorial (2^r) ≤ 2^(17*r+5) := by
  have cap := c.cap.trans (Nat.pow_le_pow_right (by decide) c.exponent)
  have h : (2^r)^5+1 ≤ 2^(r*5+1) := by rw [← pow_mul]; exact dbl _
  have u : D.factorial*(2^r)^5+1 ≤ 2^(r+r*5+1) := by
    apply le_trans _ (dbl _)
    rw [pow_add,pow_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
  apply (Delta.middle_bound _ _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 u) (Nat.mul_le_mul h cap)) h).trans
  rw [show (4:ℕ)=2^2 from rfl,← pow_add,← pow_add,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; ring)

def unaryBits (r : ℕ) := 19*r+10

lemma unary_cost (M : ℕ) (le : w.length ≤ 2^(17*r+5)) :
    duration M w*2^r*(r+1) ≤ M*2^unaryBits r := by
  have a : duration M w ≤ M*2^(17*r+5+4) := by
    rw [pow_add]
    calc
      _ = M*(5+4*w.length) := by unfold duration delay lag; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := Nat.one_le_two_pow (n:=17*r+5); omega)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right (2^r) a)
    (show r+1≤2^r from Nat.lt_two_pow_self)).trans
  rw [Nat.mul_assoc M,← pow_add, Nat.mul_assoc M,← pow_add,unaryBits]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

def joinBits (r : ℕ) := binaryBits r + unaryBits r

theorem solve_tree (c : Config D r E)
    (tree' : Resilient.Tree r P d) (cl : Closed P) :
    Solves D r P (2^(leafBits r E+joinBits r*d)) := by
  induction tree' with
  | leaf h => exact (leaf c h).weaken (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | @fork P H S T F d sub f _ _ left right =>
    obtain ⟨w,len,zero⟩ := Delta.zero_mask (Nat.factorial_pos D) (2^r)
    have cap := c.cap.trans (Nat.pow_le_pow_right (by decide) c.exponent)
    have step := full_rows (w:=w) cap zero cl
      (binary c cl sub f (Nat.two_pow_pos _) (left cl.go) (right cl.go))
    apply step.weaken
    rw [Nat.mul_succ (joinBits r) d,← Nat.add_assoc,pow_add 2 _ (joinBits r),joinBits,
      pow_add 2 (binaryBits r),← Nat.mul_assoc]
    exact unary_cost _ (len.le.trans (middle_cost c))

def periodicBits (r E : ℕ) := leafBits r E + joinBits r*Resilient.depth r E

lemma periodic_cost (c : Config D r E) (fit : E*E≤r+1) :
    periodicBits r E ≤ 1000000000*(r+1)^2 := by
  have e := c.exponent
  have h : Resilient.depth r E ≤ 400*(r+1) := by
    unfold Resilient.depth allowance
    nlinarith
  have j : joinBits r ≤ 200000*(r+1) := by
    unfold joinBits binaryBits Physical.charge width Physical.rowBits Physical.gapBits unaryBits
    omega
  have l : leafBits r E ≤ 1000*(r+1)^2 := by
    unfold leafBits signedBits choiceCount choiceBits tupleBits choiceDepth candidateDepth labelDepth
    nlinarith [Nat.mul_le_mul_left r e]
  unfold periodicBits
  apply (Nat.add_le_add l (Nat.mul_le_mul j h)).trans
  nlinarith

theorem root_tape (c : Config D r E) :
    ∃ w : Tape, w.length=2^periodicBits r E ∧ Live w ∧
      ∀ t : Case D r, ∀ a : ℕ → t.G, Exact a t.h → Stream.Full a → play a w=1 := by
  obtain ⟨w,len,v,ok⟩ := solve_tree c (Resilient.tree (root_valid r E)) (root_closed r E)
    1 (fun _ _ => rfl)
  exact ⟨w,len,v,fun t _ h f => ok.trivial (all_keys c t) rfl h f⟩

end
end DFA.Deep
