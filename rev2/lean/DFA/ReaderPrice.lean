import DFA.ReaderDepth

/-!
# Signed length charged to the reader

This includes the initial table, expansion through the gates,
selection of a single output at each position and concatenation.
The final exponent is a constant times (z+1) times the square
of its binary logarithm, with the integer rounding in gain.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Circuit Bounds
variable {q d z c l u m : ℕ}

def amplitude (c u m : ℕ) := 6*m+4*c+2*depthRate c u+160

lemma enlarge {a n : ℕ} (h : Upper z a n) : Upper (window z) a n :=
  ⟨h.out.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ ((window_low z).trans (Nat.le_succ _))))⟩

lemma class_upper (z c : ℕ) : Upper (window z) (c+6) (classCost c z) := by
  exact enlarge ((show Upper z c (classCost c z) from ⟨le_rfl⟩).mono (by omega))

lemma entry_price (q d m c : ℕ) :
    Upper (window (weight q d)) (6*m+2*c+26) (feeBase q m d (classCost c (weight q d))) := by
  have a := enlarge (lists q d (2*m))
  have b := upper_product a (class_upper (weight q d) c)
  exact ((b.right 1).plus).mono (by omega)

lemma labels_upper (q d : ℕ) :
    Upper (window (weight q d)) 76 (2^(quotientBits q+4*weight q d+quotientBits q)) := by
  apply Upper.mk
  apply Nat.pow_le_pow_right (by decide)
  unfold quotientBits
  have h := field_low q d
  have k := window_low (weight q d)
  omega

def price (I F : Type) [Fintype I] [Fintype F] (l u m c : ℕ) :=
  let z := weight (Fintype.card F) (Fintype.card I)
  readPrice I F l (u*pace I F) (quotientBits (Fintype.card F))
    (classBits c z) m (classCost c z)

variable {I F : Type} [Fintype I] [Fintype F]

lemma price_bound (le : l≤Fintype.card I) :
    Upper (window (weight (Fintype.card F) (Fintype.card I)))
      (amplitude c u m) (price I F l u m c) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have slots : Upper (window z) 1 (l+1) := by
    apply enlarge
    apply Upper.initial
    exact ((Nat.succ_le_succ le).trans (degree_low _ _)).trans Nat.lt_two_pow_self.le
  have depth := four_depth ((full_depth (u:=u) (c:=c) (F:=F) le).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ (window z))))
  have fee := entry_price (Fintype.card F) (Fintype.card I) m c
  have cost := (Upper.const 2).add (depth.mul fee)
  have total := slots.mul ((labels_upper _ _).mul ((class_upper z c).mul cost))
  exact total.mono (by unfold amplitude; omega)

theorem signed_bound (le : l≤Fintype.card I) :
    price I F l u m c ≤ 2^rowAmount (2*amplitude c u m) 2
      (weight (Fintype.card F) (Fintype.card I)) := by
  let z := weight (Fintype.card F) (Fintype.card I)
  have h := (price_bound (c:=c) (u:=u) (m:=m) (F:=F) le).out
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (show window z+1≤2*window z by
    have := window_low z
    omega)).trans ?_
  exact le_of_eq (by unfold window rowAmount z; ring)

end
end DFA.Revision.MatrixGroup
