import SWP.Foundations.Mathlib.PolynomialMathlib

/-! # The common integer recurrence for Corollary 4.5 -/

namespace SWP.Abelian

open Polynomial

/-- The common difference operator of Corollary 4.5, before taking the kth power. -/
noncomputable def differences (k : Nat) : ℤ[X] :=
  ∏ i ∈ Finset.range (k * k), (X ^ (i + 1) - 1)

noncomputable def recurrence (k : Nat) := (differences k) ^ k

def sumI (n : Nat) := ∑ i ∈ Finset.range n, (i + 1)
def polyRecOrder (k : Nat) := k * sumI (k * k)

theorem polyRecOrder_pos {k : Nat} (hk : 2 ≤ k) : 0 < polyRecOrder k := by
  apply Nat.mul_pos (by omega)
  exact Finset.sum_pos (fun i _ => Nat.succ_pos i)
    ⟨0, Finset.mem_range.mpr (Nat.mul_pos (by omega) (by omega))⟩

theorem recurrence_monic (k : Nat) : (recurrence k).Monic := by
  apply Monic.pow
  apply monic_prod_of_monic
  intro i _
  simpa using monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero i)

theorem recurrence_degree (k : Nat) : (recurrence k).natDegree = polyRecOrder k := by
  have h (i : ℕ) : Monic (X ^ (i + 1) - 1 : ℤ[X]) := by
    simpa using monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero i)
  rw [recurrence, natDegree_pow, differences, natDegree_prod_of_monic _ _ (fun i _ => h i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa using natDegree_X_pow_sub_C (n := i+1) (1 : ℤ)

theorem factor_dvd {i k : Nat} (hi : 1 ≤ i) (le : i ≤ k * k) :
    (X ^ i - 1 : ℤ[X]) ∣ differences k := by
  cases i with
  | zero => omega
  | succ j =>
    exact Finset.dvd_prod_of_mem (fun i => (X ^ (i+1) - 1 : ℤ[X]))
      (Finset.mem_range.mpr le)

/-- Remainders of monomials in the same monic polynomial give all columns of the recurrence. -/
noncomputable def coefficient (k i t : Nat) : ℤ :=
  (X ^ t %ₘ recurrence k).coeff i

section Shift
variable {A : Type} [AddCommGroup A]

variable (A) in
def shift : Module.End ℤ (ℕ → A) where
  toFun u t := u (t + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (i : ℕ) (u : ℕ → A) (t : ℕ) : (shift A ^ i) u t = u (t + i) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    rfl

theorem difference (i : Nat) (u : ℕ → A) (t : Nat) :
    aeval (shift A) (X ^ i - 1 : ℤ[X]) u t = -u t + u (t+i) := by
  simp [shift_pow, sub_eq_neg_add]

/-- Divide the monomial by the annihilator. Only the remainder acts on the sequence. -/
theorem recover {k : Nat} (hk : 2 ≤ k) (u : ℕ → A)
    (kill : aeval (shift A) (recurrence k) u = 0) (t : Nat) :
    u t = ∑ i : Fin (polyRecOrder k), coefficient k i t • u i := by
  let p := recurrence k
  let r := X ^ t %ₘ p
  have pos : 0 < p.natDegree := by
    rw [show p = recurrence k from rfl, recurrence_degree]
    exact polyRecOrder_pos hk
  have hr : r.natDegree < polyRecOrder k := by
    rw [← recurrence_degree]
    exact natDegree_modByMonic_lt _ (recurrence_monic k) (fun h => by simp [p, h] at pos)
  have red : aeval (shift A) (X ^ t : ℤ[X]) u = aeval (shift A) r u := by
    have h : (X ^ t : ℤ[X]) = r + (X ^ t /ₘ p) * p := by
      rw [mul_comm]; exact (modByMonic_add_div _ p).symm
    conv => lhs; rw [h]
    rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, kill, map_zero, add_zero]
  calc
    u t = aeval (shift A) (X ^ t : ℤ[X]) u 0 := by simp [shift_pow]
    _ = aeval (shift A) r u 0 := congrFun red 0
    _ = _ := by
      conv => lhs; rw [r.as_sum_range_C_mul_X_pow' hr]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp]
      change coefficient k i t • ((shift A ^ (i : ℕ)) u 0) = _
      rw [shift_pow, zero_add]

end Shift

end SWP.Abelian
