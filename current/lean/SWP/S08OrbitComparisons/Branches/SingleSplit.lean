import SWP.S08OrbitComparisons.Branches.SingleSplitDepth

/-! # Deciding which child is empty without any classical choice -/

namespace SWP.OneSplit
open SWP.PositiveWalk SWP.Counting
open SWP.TempLabels (World)
open SWP.AltInvert (Dictionary)
variable {a b c d e f h l m n p q s u v B K H L M N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {z₀ x y : Fin a} {Ω : Type} {V : World b c T Y z₀} {i j : Fin V.d}
variable {F : Ω → Fin b} {Z : Ω → Fin a}
variable {idx : Fin a → Fin q}
open SWP.Earlier (Orbit Catalogue)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
open SWP.ExtraCalls (Keys Selection)
open SWP.TwoLeaves (Ordinary Active Rest)
open SWP.LastTree (Solution)
variable {steps : List Step} {O : Fin s → Orbit G steps} {Z₀ : Keys O u} {fam : Fin u → Prop}
  {tag : Fin u → Nat} {cut : Periods.Test} {req : Fin N → ∀ x, Fin (O x).m} {W : Fin l → Fin n}
  {U₀ : Dictionary 2 l} {P V₀ : PositiveWord l}
open SWP.AtRows (answer)
variable {w : PositiveWord c}
open SWP.LastTree (Family)
open SWP.Earlier (Prior)
open SWP.AltInvert (Small)
variable {I₀ : Dictionary 2 l}

def Both (Z : Keys O u) (fam : Fin u → Prop) (tag : Fin u → Nat) (cut : Periods.Test) :=
  (∃ x, branch Z fam tag cut false x) ∧ ∃ x, branch Z fam tag cut true x

theorem dichotomy (sel : Selection Z₀ (Rest Z₀ fam) (Active Z₀ fam)) (tag cut) :
    Both Z₀ fam tag cut ∨ ∃ dir, ∀ i, Active Z₀ fam i → cut.answer (tag i) = dir := by
  have test (d) := ExtraCalls.either (side_choice sel tag cut d).cases
  have get (d) (p : ∃ i, side Z₀ fam tag cut d i) : ∃ x, branch Z₀ fam tag cut d x := by
    obtain ⟨i,a⟩ := p
    obtain ⟨x,rfl⟩ := sel.simple _ a.1
    exact ⟨x,a⟩
  rcases test false with no | no
  · rcases test true with yes | yes
    · exact .inl ⟨get false no,get true yes⟩
    refine .inr ⟨false,fun i h => ?_⟩
    cases e : cut.answer (tag i) with
    | false => rfl
    | true => exact (yes ⟨i,h,e⟩).elim
  refine .inr ⟨true,fun i h => ?_⟩
  cases e : cut.answer (tag i) with
  | false => exact (no ⟨i,h,e⟩).elim
  | true => rfl

theorem Paid.mono (a : Paid U₀ I₀ M V₀) (le : M ≤ N) : Paid U₀ I₀ N V₀ :=
  ⟨Nat.le_trans a.length le,Nat.le_trans a.inverse le,a.works⟩

theorem Solved.mono (a : Solved W U₀ I₀ Z₀ fam req V₀ M) (le : M ≤ L) :
    Solved W U₀ I₀ Z₀ fam req V₀ L := by
  refine ⟨a.reference.mono le,?_⟩
  intro j
  obtain ⟨P,v,u,e⟩ := a.words j
  exact ⟨P,v,u.mono le,e⟩

/-! ## 8.1 · One split with explicit header, probe and covering-row hypotheses -/

/-- Given controls of the ordinary child and the prepared rows, produce the
reduced solution with its own common reference. Each row can use a different
simple group. The dictionary entries and their stored inverses cost at most
B. The remaining length factor is a fixed power of K. -/
theorem reduced {i j D₀ F : Nat} {given : Fin F → ∀ x, Fin (O x).m}
    (cat : Catalogue O) (family : Family Z₀ fam)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (whole : ∀ dir, (∀ u, Active Z₀ fam u → cut.answer (tag u) = dir) →
      ∃ V, Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut dir) req V ∧ V.length ≤ K^e)
    (sol : Both Z₀ fam tag cut → Solution W U₀ Z₀ (Ordinary Z₀ tag fam cut false) given V₀)
    (unit : Both Z₀ fam tag cut → Prepare.Identity Z₀ (Ordinary Z₀ tag fam cut false) given)
    (control : Both Z₀ fam tag cut → ∀ j, Prepare.Control Z₀ (Ordinary Z₀ tag fam cut false)
      (side Z₀ fam tag cut false) given (evalPositive G W V₀) H L (req j))
    (rows : Both Z₀ fam tag cut → ∀ P,
      Headers W U₀ Z₀ fam tag cut req P (copies V₀ (Prepare.copiesFor H L)) →
      ∃ R, Rows W Z₀ fam req P (copies V₀ (Prepare.copiesFor H L)) D₀
        (branch Z₀ fam tag cut true) G.one R M)
    (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (width : V₀.length ≤ K^e) (count : M ≤ K^i) (row : D₀ ≤ K^j)
    (blocks : Small U₀ B) (inverses : Small I₀ B) :
    ∃ V, Solved W U₀ I₀ Z₀ (Rest Z₀ fam) req V (K^exponent c d e i j*B) := by
  have f := family.rest pr
  rcases dichotomy (LastTree.top f.closed f.idx f.cases pr) tag cut with b|⟨dir,h⟩
  · exact split cat family pr (sol b) (unit b) (control b) (rows b) big span length width
      count row blocks inverses
  obtain ⟨V,a,w⟩ := whole dir h
  have le : e ≤ exponent c d e i j := Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  exact ⟨V,(degenerate h a w blocks inverses).mono (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) le))⟩

end SWP.OneSplit
