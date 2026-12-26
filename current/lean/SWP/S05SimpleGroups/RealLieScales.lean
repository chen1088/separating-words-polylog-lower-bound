import SWP.S02Identities.RealDiameterInput

/-! # Passing between the real Lie estimates and integer powers -/
namespace SWP.Degree

open SWP.PositiveWalk SWP.SimpleQuotients
variable {n r q k g : Nat} {T : FinGroup n}

/-- A.7 on a Lie family. The parameter q is the size of a finite field,
and so is at least two. -/
def OrderEstimate (F : Family) :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n r q} {T : FinGroup n}, F T r q →
    2 ≤ q ∧ Real.log n ≤ C * (r:ℝ)^2 * Real.log q

/-- A.8 on the same parameter set as A.7. -/
def DegreeEstimate (F : Family) :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n r q} {T : FinGroup n}, F T r q →
    ∀ k, FaithfulMinimum T k → (q:ℝ) ^ (c * (r:ℝ)) ≤ k

variable {F : Family}

theorem OrderEstimate.field_size (h : OrderEstimate F) (lie : F T r q) : 2 ≤ q := by
  obtain ⟨_,_,p⟩ := h
  exact (p lie).1

theorem OrderEstimate.integer (h : OrderEstimate F) : ∃ C, OrderInput F C := by
  obtain ⟨C,_,bound⟩ := h
  refine ⟨⌈C⌉₊,?_⟩
  intro n r q T lie
  obtain ⟨big,le⟩ := bound lie
  have pn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt
  have pq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) big)
  have log : Real.log n ≤ Real.log ((q:ℝ)^(⌈C⌉₊*r^2)) := by
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_pow]
    exact le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sq_nonneg _)) (Real.log_nonneg pq))
  have pos : 0 < (q:ℝ) := lt_of_lt_of_le zero_lt_one pq
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp log

theorem DegreeEstimate.integer (h : DegreeEstimate F)
    (parameters : ∀ {n r q} {T : FinGroup n}, F T r q → 2 ≤ q) :
    ∃ K, DegreeInput F K := by
  obtain ⟨c,pos,bound⟩ := h
  let K := ⌈1 / c⌉₊
  have le : 1 ≤ (K:ℝ) * c := (div_le_iff₀ pos).mp (Nat.le_ceil (1/c))
  refine ⟨K,Nat.ceil_pos.mpr (by positivity),?_⟩
  intro n r q T lie k minimum
  have pq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (parameters lie))
  have e : (r:ℝ) ≤ c * r * K := calc
    (r:ℝ) ≤ (K:ℝ)*c*r := le_mul_of_one_le_left (by positivity) le
    _ = c*r*K := by ring
  have est : (q:ℝ)^r ≤ (k:ℝ)^K := by
    rw [← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le pq e).trans
    rw [Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (bound lie k minimum) _
  exact_mod_cast est

/-- Lemma 5.12. The positive constant is fixed before the scale and group. -/
theorem rank_real (orders : OrderEstimate F) (degrees : DegreeEstimate F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r q g} {T : FinGroup n}, F T r q → AtScale T g →
      (r:ℝ) * Real.log q ≤ C * g := by
  obtain ⟨K,h⟩ := degrees.integer orders.field_size
  have hk := h.1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K * Real.log 2,by positivity,?_⟩
  intro n r q g T lie sc
  have hp := orders.field_size lie
  have le : (q:ℝ)^r ≤ (2:ℝ)^(K*g) := by exact_mod_cast rank h lie sc
  have pos : 0 < q := by omega
  have z := Real.log_le_log (by positivity) le
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul] at z
  exact z.trans_eq (by ring)

/-- Corollary 5.13 with the real logarithm of the actual order. -/
theorem order_real (orders : OrderEstimate F) (degrees : DegreeEstimate F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r q g} {T : FinGroup n}, F T r q → AtScale T g →
      Real.log n ≤ C * r * g := by
  obtain ⟨K,pos,h⟩ := rank_real orders degrees
  obtain ⟨C,good,bound⟩ := orders
  refine ⟨C*K,by positivity,?_⟩
  intro n r q g T lie sc
  apply (bound lie).2.trans
  calc
    C * (r:ℝ)^2 * Real.log q = C*r*(r*Real.log q) := by ring
    _ ≤ C*r*(K*g) := mul_le_mul_of_nonneg_left (h lie sc) (by positivity)
    _ = _ := by ring

end SWP.Degree
