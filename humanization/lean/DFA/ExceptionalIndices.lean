import DFA.FiniteRows

/-!
# The exceptional columns of the minimum-degree comparison

The exponents below are those in §3 of the group note. In type E₈
the point factor uses 30, as verified by cancellation in Appendix B.
-/

namespace DFA.Verification.Indices
open Catalogue

variable {q : ℕ}

def level : Exceptional → ℕ
  | .G2 => 4
  | .triality | .largeRee => 6
  | .F4 => 8
  | .E6 | .twistedE6 => 10
  | .E7 => 12
  | .E8 => 16

def ceiling : Exceptional → ℕ
  | .G2 => 15
  | .triality => 29
  | .largeRee => 27
  | .F4 => 53
  | .E6 | .twistedE6 => 79
  | .E7 => 134
  | .E8 => 249

lemma column (e : Exceptional) (q : ℕ) : exceptional q (level e) (ceiling e) := by
  cases e <;> simp [level,ceiling,exceptional]

lemma based (q2 : 2≤q) {a b : ℕ} (h : a≤b) : q^a ≤ points q (b+1) :=
  (Nat.pow_le_pow_right (by omega : 0<q) h).trans (points_lower (d:=b+1) q2 (by omega))

lemma lie_lower (q2 : 2≤q) (e : Exceptional) : q^(level e) ≤ lie q e := by
  cases e <;> simp only [level,lie]
  · split
    · subst q; decide
    split
    · subst q; decide
    exact based q2 (by decide : 4≤5)
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    have := Nat.pow_le_pow_right (show 0<q by omega) (by decide : 6≤8)
    omega
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · exact (based q2 (by decide : 8≤11)).trans (Nat.le_mul_of_pos_right _ (by omega))
  · rw [show (10:ℕ)=8+2 by decide,pow_add]
    apply Nat.mul_le_mul (based q2 (le_refl 8))
    have := Nat.pow_le_pow_right (show 0<q by omega) (by decide : 2≤8)
    omega
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    exact (based q2 (by decide : 10≤11)).trans (Nat.le_mul_of_pos_right _ (by omega))
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    exact (based q2 (by decide : 12≤13)).trans (Nat.le_mul_of_pos_right _ (by omega))
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    exact (based q2 (by decide : 16≤29)).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma two_plus (q2 : 2≤q) {a b : ℕ} (ha : 2≤a) (hb : 2≤b) :
    (q^a+1)*(q^b+1) ≤ q^(a+b+1) := by
  have four (j : ℕ) (h : 2≤j) : 4 ≤ q^j := (Nat.pow_le_pow_left q2 2).trans
    (Nat.pow_le_pow_right (by omega) h)
  rw [pow_succ,pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ q2)
  nlinarith [Nat.mul_le_mul (four a ha) (four b hb),
    Nat.mul_le_mul_right (q^b) (four a ha), Nat.mul_le_mul_left (q^a) (four b hb)]

private lemma ree_product (q2 : 2≤q) : value q Exceptional.largeRee.factors ≤ q^15 := by
  simp only [value,Exceptional.factors,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Factor.eval,mul_one]
  calc
    _ = (q^1-1)*(q^4-1)*((q^3+1)*(q^6+1)) := by ac_rfl
    _ ≤ q^1*q^4*q^(3+6+1) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      (two_plus q2 (by decide) (by decide))
    _ = _ := by simp only [← pow_add]

private lemma twisted_product (q2 : 2≤q) : value q Exceptional.twistedE6.factors ≤ q^43 := by
  simp only [value,Exceptional.factors,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Factor.eval,mul_one]
  calc
    _ = (q^2-1)*(q^6-1)*(q^8-1)*(q^12-1)*((q^5+1)*(q^9+1)) := by ac_rfl
    _ ≤ q^2*q^6*q^8*q^12*q^(5+9+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _))
        (two_plus q2 (by decide) (by decide))
    _ = _ := by simp only [← pow_add]

lemma lie_order (q2 : 2≤q) (e : Exceptional) {o : ℕ}
    (size : e.center q*o=q^e.characteristic*value q e.factors) :
    o ≤ q^(ceiling e) := by
  have pos := (e.constants q).1
  by_cases fit : e.characteristic+total e.factors ≤ ceiling e
  · exact order_upper q2 size pos (factor_bounds q2 e.factors).2 fit
  have extra : e=.largeRee ∨ e=.twistedE6 := by
    cases e <;> first | exact .inl rfl | exact .inr rfl | exact (fit (by decide)).elim
  rcases extra with rfl|rfl
  · exact order_upper q2 size pos (ree_product q2) (by decide)
  exact order_upper q2 size pos (twisted_product q2) (by decide)

end DFA.Verification.Indices
