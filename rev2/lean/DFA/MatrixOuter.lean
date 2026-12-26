import DFA.TrialityCount

/-!
# Comparing matrix counts and outer orders

The ordinary orthogonal rows need at most 8f. For plus type in
dimension eight and odd characteristic, 3^16 exceeds 2^24.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical Catalogue

variable {T K : Type} [Group T] [Fintype T] [IsSimpleGroup T] [Field K] [Fintype K]
  {q f t n b : ℕ}

lemma outer_count (pp : primePower q f) (ne : ∃ x y : T, x*y ≠ y*x)
    (upper : b ≤ n*f) (lower : q^n ≤ Fintype.card T) : 2^b < Fintype.card T := by
  apply lt_of_le_of_lt _ (strict_power pp ne lower)
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) upper)
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left pp.field.2 _

lemma symplectic_outer (pp : primePower q f) (ne : ∃ x y : T, x*y ≠ y*x) (rank : 2≤t)
    (block : LinearBlock T q (t-1)) : 2^(sympOuter q f t) < Fintype.card T := by
  apply outer_count pp ne (symp_outer_le pp.field.two t f)
  have := pp.field.two
  exact (Nat.pow_le_pow_right (by omega : 0<q) (by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2+u-1=1+u by omega]
    nlinarith)).trans (block_count block)

lemma even_field_center (q2 : 2≤q) (two : 2∣q) (minus : Bool) :
    orthCenter q 4 minus ≤ 1 := by
  have even : 2∣q^4 := dvd_pow two (by decide)
  have pos : 2 ≤ q^4 := power_two q2 (by decide)
  have odd : ¬2∣orthFactor q 4 minus := by
    unfold orthFactor
    cases minus <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have small : orthCenter q 4 minus ≤ 4 := Nat.gcd_le_left _ (by decide)
  have d : orthCenter q 4 minus ∣ 4 := Nat.gcd_dvd_left _ _
  have n : ¬2∣orthCenter q 4 minus := fun h => odd (dvd_trans h (Nat.gcd_dvd_right _ _))
  by_contra! big
  have eq : orthCenter q 4 minus=3 := by omega
  rw [eq] at d
  exact (by decide : ¬3∣4) d

lemma triality_outer (pp : primePower q f) (ne : ∃ x y : T, x*y ≠ y*x)
    (lower : q^16 ≤ Fintype.card T) (odd : ¬2∣q) (bound : b≤24*f) :
    2^b < Fintype.card T := by
  apply lt_of_le_of_lt _ (strict_power pp ne lower)
  obtain ⟨pos,p,hp,rfl⟩ := pp
  have pn : p ≠ 2 := by
    rintro rfl
    exact odd (dvd_pow (dvd_refl 2) pos.ne')
  have three : 3≤p := by have := hp.two_le; omega
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) bound)
  rw [pow_mul,←pow_mul p, Nat.mul_comm f,pow_mul p]
  exact Nat.pow_le_pow_left
    (le_trans (by decide : 2^24≤3^16) (Nat.pow_le_pow_left three 16)) _

omit [Fintype T] [IsSimpleGroup T] [Fintype K] in
lemma Omega.realization {k r : ℕ} (h : Omega T K k r) :
    ∃ D : Matrix (Fin r) (Fin r) K, ScalarImage (omegaInclusion (Coord k) D) T := by
  obtain ⟨D,proj⟩ := h
  refine ⟨D,?_⟩
  rw [omegaInclusion,omegaGroup,orthForm,blocks_diag]
  exact proj

theorem orthogonal_outer (pp : primePower q f) (ne : ∃ x y : T, x*y ≠ y*x)
    (rank : 4≤t) (minus : Bool) (h : Omega T K (t-2) 2) (card : Fintype.card K=q) :
    2^(orthOuter q f t minus) < Fintype.card T := by
  have low := block_count (Omega.block h card (by omega))
  have q2 := pp.field.two
  have z : orthCenter q t minus≤4 := Nat.gcd_le_left _ (by decide)
  rcases rank.eq_or_lt with rfl|gt
  · have coef : (if 4=4 ∧ minus=false then 6 else 2) ≤ 6 := by split <;> decide
    by_cases two : 2∣q
    · have one := even_field_center q2 two minus
      apply outer_count pp ne (n:=6) _ low
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul coef one).trans (by decide))
    · apply triality_outer pp ne _ two
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul coef z))
      rw [show 4-2=2 by decide] at h
      obtain ⟨D,ok⟩ := Omega.realization h
      rw [←card]
      exact triality_count (T:=T) (D:=D) (odd_field card two) ok
  · apply outer_count pp ne (n:=8)
    · unfold orthOuter
      rw [if_neg (by omega : ¬(t=4 ∧ minus=false))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)
    apply le_trans _ low
    apply Nat.pow_le_pow_right (by omega)
    have bigger : 3≤t-2 := by omega
    nlinarith

end
end DFA.Verification.Models
