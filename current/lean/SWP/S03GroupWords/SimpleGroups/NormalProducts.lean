import SWP.S02Identities.RealDiameterInput

/-! # The real normal-set estimate and the width of a conjugacy class -/
namespace SWP.RootCitations.Appendix

open SWP.PositiveWalk SWP.SimpleQuotients
open SWP.DyadicCalendar (ceilLog)
variable {n : Nat}

/-- A.3 with its full range of positive powers and natural logarithms. -/
def NormalProducts :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n} (T : FinGroup n), NonabelianSimple T →
    ∀ S : Fin n → Prop, NormalSubset T S →
      2 ≤ Nat.card {x // S x} → ∀ m : Nat,
        c * Real.log n / Real.log (Nat.card {x // S x}) ≤ m → PowerEquals T S m

private theorem two_members {S : Fin n → Prop} (h : ∃ x y, S x ∧ S y ∧ x ≠ y) :
    2 ≤ Nat.card {x // S x} := by
  classical
  obtain ⟨x,y,hx,hy,ne⟩ := h
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨x,hx⟩,⟨y,hy⟩,fun e => ne (congrArg Subtype.val e)⟩

private theorem sizes {S : Fin n → Prop} (hs : 2 ≤ Nat.card {x // S x}) : 2 ≤ n := by
  have h := Nat.card_le_card_of_injective (fun x : {x // S x} => x.val) Subtype.val_injective
  rw [Nat.card_fin] at h
  exact hs.trans h

private theorem log_lower {j : Nat} (h : 2 ≤ j) : Real.log 2 ≤ Real.log j :=
  Real.log_le_log (by norm_num) (by exact_mod_cast h)

private theorem log_upper {j : Nat} (h : 2 ≤ j) :
    Real.log j ≤ ceilLog j * Real.log 2 := by
  have p : 0 < j := by omega
  have le : (j:ℝ) ≤ 2^(ceilLog j) := by exact_mod_cast (DyadicCalendar.ceilLog_spec j).1
  exact (Real.log_le_log (by positivity) le).trans_eq (Real.log_pow _ _)

/-- Fix the integer coefficient once for every group and normal subset. -/
theorem NormalProducts.integer (w : NormalProducts) :
    ∃ C, ∀ {n} (T : FinGroup n), NonabelianSimple T → NormalSubsetWidth T C := by
  obtain ⟨c,pos,bound⟩ := w
  refine ⟨⌈c⌉₊,?_⟩
  intro n T simple S inv two
  have hs := two_members two
  have hn := sizes hs
  have log : 0 < Real.log (Nat.card {x // S x}) :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (log_lower hs)
  refine ⟨⌈c⌉₊ * ceilLog n,Nat.mul_pos (Nat.ceil_pos.mpr pos) (DyadicCalendar.ceilLog_positive hn),
    le_rfl,bound T simple S inv hs _ ?_⟩
  rw [div_le_iff₀ log,Nat.cast_mul]
  calc
    c * Real.log n ≤ c * (ceilLog n * Real.log 2) :=
      mul_le_mul_of_nonneg_left (log_upper hn) pos.le
    _ = (c * ceilLog n) * Real.log 2 := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity))
      (log_lower hs) (Real.log_nonneg (by norm_num)) (by positivity)

/-- Lemma 3.4 with an absolute coefficient for the natural logarithm. -/
theorem NormalProducts.class_width (w : NormalProducts) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n} (T : FinGroup n), NonabelianSimple T →
      ∀ x, x ≠ T.one → ∃ m : Nat, 1 ≤ m ∧ (m:ℝ) ≤ C * Real.log n ∧
        PowerEquals T (ConjClass T x) m := by
  obtain ⟨c,pos,bound⟩ := w
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(c+1) / Real.log 2,by positivity,?_⟩
  intro n T simple x ne
  obtain ⟨y,hy,diff⟩ := ConjClass_two simple ne
  have hs : 2 ≤ Nat.card {z // ConjClass T x z} :=
    two_members ⟨y,x,hy,⟨T.one,conjugate_one T x⟩,diff⟩
  have size := log_lower (sizes hs)
  have ln : 0 < Real.log n := log2.trans_le size
  let t := c * Real.log n / Real.log 2
  have pt : 0 < t := by unfold t; positivity
  refine ⟨⌈t⌉₊,Nat.ceil_pos.mpr pt,?_,bound T simple _ (ConjClass_normal T x) hs _ ?_⟩
  · apply (Nat.ceil_lt_add_one pt.le).le.trans
    unfold t
    rw [div_mul_eq_mul_div,← le_sub_iff_add_le]
    field_simp
    linarith
  exact (div_le_div_of_nonneg_left (by positivity) log2 (log_lower hs)).trans (Nat.le_ceil t)

end SWP.RootCitations.Appendix
