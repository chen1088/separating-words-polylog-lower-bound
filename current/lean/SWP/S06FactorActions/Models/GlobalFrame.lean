import SWP.S06FactorActions.Reduction.BinaryExpansion

/-! # Uniform class-width input from the ordinary width theorem

This proves the finite product convention used by
`SimultaneousLinear.ClassWidth`, retaining exactly the group-by-group
normal-subset-width input from `ClassWidth.lean` (manuscript A.3 and
Lemma 3.4).  It supplies a root-frame parameter, not a uniform root program.
-/

namespace SWP.GlobalInputs

open SWP.PositiveWalk SWP.Counting
open SWP.SimultaneousLinear (ClassWidth)
open SWP.DyadicCalendar (ceilLog)

variable {k m n : Nat}

/-- Spelling each member of a conjugacy set with a selected conjugator
preserves the exact product chosen by `PowerEquals`. -/
theorem spell_product {G : FinGroup n} (z : Fin n) :
    ∀ (xs : List (Fin n)), (∀ x, x ∈ xs → ConjClass G z x) →
      ∃ l : List (Fin n), l.length = xs.length ∧
        SimultaneousLinear.conjugates G z l = listProd G xs := by
  intro xs
  induction xs with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
      intro mem
      obtain ⟨g, hg⟩ := mem x (.head xs)
      obtain ⟨l, len, hl⟩ := ih (fun y hy => mem y (.tail x hy))
      refine ⟨g :: l, congrArg Nat.succ len, ?_⟩
      rw [SimultaneousLinear.conjugates, listProd, hg, hl]

/-- The proved class-width construction after taking any list of one
conjugacy class. -/
theorem class_width {G : FinGroup n} (hG : SWP.SimpleQuotients.NonabelianSimple G)
    {x : Fin n} (hx : x ≠ G.one) {y : Fin n} {C : Nat}
    (hW : SWP.NormalSubsetWidth G C) :
    ∃ l : List (Fin n), l.length ≤ C * ceilLog n ∧
      SimultaneousLinear.conjugates G x l = y := by
  obtain ⟨m,posm,shortm,prod⟩ :=
    SWP.class_width_from_normal_subset_width hG hx hW
  obtain ⟨work, len, mem, prod⟩ := prod y
  obtain ⟨l, lenl, hl⟩ := spell_product (G := G) x work (fun _ p => mem _ p)
  have lenBound : l.length = m := by rw [lenl, len]
  exact ⟨l,Nat.le_trans (Nat.le_of_eq lenBound) shortm,hl.trans prod⟩

/-- A common coefficient works for every nonabelian simple group when the
allowed external normal-subset-width premise has one global coefficient. -/
theorem uniform_class_width {C : Nat}
    (width : ∀ {n : Nat} (G : FinGroup n),
      SWP.SimpleQuotients.NonabelianSimple G → SWP.NormalSubsetWidth G C) :
    ClassWidth C := by
  intro m T T_simple k size x ne y
  obtain ⟨l, short, product⟩ := class_width T_simple ne (width T T_simple)
  exact ⟨l,Nat.le_trans short (Nat.mul_le_mul_left C (SWP.DyadicCalendar.ceilLog_le.mpr size)), product⟩

end SWP.GlobalInputs
