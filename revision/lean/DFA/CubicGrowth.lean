import DFA.CubicMerge

/-!
# Appending a batch of points at one radius

Fix the original list and use only its original witnesses to obtain
each new alternating quotient. In particular the exponent 10 in the
growth radius is paid once for the entire batch.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {n m b t z Z : ℕ}

def minimum (n : ℕ) := 1000*bits n

def floorSize (n b : ℕ) := 2^(12*b)*minimum n

lemma min_pos (n : ℕ) : 1000 ≤ minimum n :=
  Nat.le_mul_of_pos_right _ (bits_pos _)

lemma floor_size (n b : ℕ) : minimum n ≤ floorSize n b :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

lemma phase_limit (n b : ℕ) : 2^b ≤ floorSize n b := by
  apply (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ 12*b)).trans
  exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (min_pos _))

lemma degree_bits (big : 2 ≤ n) : 2 ≤ bits n := by
  have le : 1 ≤ Nat.log 2 n := (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp big
  exact Nat.succ_le_succ le

lemma pay_power (n r : ℕ) : n^r ≤ 2^(r*bits n) := by
  apply (Nat.pow_le_pow_left (bits_up n).le r).trans
  rw [←pow_mul,mul_comm]

lemma exit_cost (t z n : ℕ) :
    n^653 * (4^bits n * (2^z*3+3) * layerCost n (2^t)) ≤ 2^(t+670*bits n+z) := by
  have e : 2^z*3+3 ≤ 2^(z+3) := by rw [pow_add]; have := Nat.two_pow_pos z; omega
  have f : 4^bits n ≤ 2^(2*bits n) := by rw [pow_mul]; exact le_rfl
  unfold layerCost
  apply (Nat.mul_le_mul (pay_power _ _) (Nat.mul_le_mul (Nat.mul_le_mul f e)
    (Nat.mul_le_mul_right _ (pay_power n 8)))).trans
  rw [←pow_add,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := bits_pos n
  omega

lemma growth_cost (big : 3 ≤ n) (t : ℕ) :
    n*3*layerCost n (2^t) ≤ 2^(t+10*bits n) := by
  calc
    _ ≤ n*n*layerCost n (2^t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
    _ = n^10*2^t := by unfold layerCost; ring
    _ ≤ _ := by
      rw [add_comm,pow_add]
      exact Nat.mul_le_mul_right _ (pay_power n 10)

variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)} {A X : Finset E}

def Complete (S : Set (Perm E)) (Z : ℕ) :=
  ∀ v ∈ alternatingGroup E, Sampling.Cost S (2^Z) v

/-- At a fixed large list, every still affordable set of extra points
either permits descent or has another point after it. -/
theorem Chain.next (h : Chain S b (2^t) A)
    (babai : AlternatingQuotients) (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (p : 1 ≤ b) (large : floorSize (Fintype.card E) b < A.card)
    (limit : X.card*bits (Fintype.card E) ≤ A.card)
    (price : LocalBound (Fintype.card E) b (2^z))
    (funds : t+670*bits (Fintype.card E)+z ≤ Z)
    (ongoing : ¬Complete S Z) :
    ∃ x, nextPoint S b (2^(t+10*bits (Fintype.card E))) (A ∪ X) x := by
  have enough := ((phase_limit _ _).trans large.le).trans (card_le_univ _)
  have pos := min_pos (Fintype.card E)
  obtain ⟨D,H,Y,π,num,chart,fix⟩ := h.chart (le_trans (by decide) pos) p large limit
  by_cases all : ∀ x, 2^b*(orbit π x).card ≤ Fintype.card E
  · have width : 1000*bits (Fintype.card E) ≤ Fintype.card (↥D) := by
      rw [Fintype.card_coe]
      exact num.le
    have w := chart.descend babai width (degree_bits (by omega)) (by omega) price all
    obtain ⟨g,c,ne,small⟩ := w
    exfalso
    apply ongoing
    intro v hv
    have paid := small_support rich big (by unfold layerCost; positivity) c ne small v hv
    exact paid.weaken ((exit_cost _ _ _).trans (Nat.pow_le_pow_right (by decide) funds))
  push_neg at all
  obtain ⟨x,long⟩ := all
  exact ⟨x,(chart.next_of_long fix enough long).weaken le_rfl (growth_cost (by omega) t)⟩

theorem Chain.batch (h : Chain S b (2^t) A)
    (babai : AlternatingQuotients) (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (p : 1 ≤ b) (large : floorSize (Fintype.card E) b < A.card)
    (price : LocalBound (Fintype.card E) b (2^z))
    (funds : t+670*bits (Fintype.card E)+z ≤ Z)
    (ongoing : ¬Complete S Z) (i : ℕ) (limit : i*bits (Fintype.card E) ≤ A.card) :
    ∃ X : Finset E, X.card=i ∧ (A ∪ X).card=A.card+i ∧
      Chain S b (2^(t+10*bits (Fintype.card E))) (A ∪ X) := by
  induction i with
  | zero =>
    refine ⟨∅,rfl,by simp,?_⟩
    rw [union_empty]
    exact h.weaken le_rfl (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | succ i ih =>
    rw [Nat.succ_mul] at limit
    obtain ⟨X,c,d,w⟩ := ih (by omega)
    obtain ⟨x,e⟩ := h.next (X:=X) babai rich big p large (by rw [c]; omega) price funds ongoing
    refine ⟨insert x X,?_,?_,?_⟩
    · rw [card_insert_of_not_mem (fun hx => e.1 (mem_union.mpr (.inr hx))),c]
    · rw [union_insert,card_insert_of_not_mem e.1,d,Nat.add_assoc]
    rw [union_insert]
    exact w.step e

/-- One batch increases the size by at least a 1/(2L) fraction. -/
theorem Chain.advance (h : Chain S b (2^t) A)
    (babai : AlternatingQuotients) (rich : Rich S) (big : 2000000 ≤ Fintype.card E)
    (p : 1 ≤ b) (large : floorSize (Fintype.card E) b < A.card)
    (price : LocalBound (Fintype.card E) b (2^z))
    (funds : t+670*bits (Fintype.card E)+z ≤ Z) (ongoing : ¬Complete S Z) :
    ∃ B, Chain S b (2^(t+10*bits (Fintype.card E))) B ∧
      A.card ≤ B.card ∧ A.card ≤ (B.card-A.card)*(2*bits (Fintype.card E)) := by
  let L := bits (Fintype.card E)
  obtain ⟨X,_,e,c⟩ := h.batch babai rich big p large price funds ongoing (A.card / L)
    (Nat.div_mul_le_self _ _)
  have a := (floor_size _ _).trans large.le
  have low : 2*L ≤ A.card := by unfold minimum at a; unfold L; omega
  have q := Nat.mod_lt A.card (show 0 < L from bits_pos _)
  have k := Nat.mod_add_div A.card L
  refine ⟨_,c,e.ge.trans' (Nat.le_add_right _ _),?_⟩
  rw [e,Nat.add_sub_cancel_left,mul_left_comm,mul_comm (A.card/L)]
  change A.card ≤ 2*(L*(A.card/L))
  omega

end
end DFA.DiameterProof.Cubic
