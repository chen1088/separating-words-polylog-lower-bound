import SWP.S08OrbitComparisons.Classical.RootAutoReadings
import SWP.S03GroupWords.SimpleGroups.NormalProducts

/-! # Lookup on the set of distinct input tuples -/

namespace SWP.LookupTemplate

section
open SWP.PositiveWalk SWP SWP.DirectProducts
open SWP.ClassicalGeometry (Carrier transportGroup)
variable {a b c n q t u : Nat} {T : FinGroup t}

/-- Take the full product on the distinct rows. Every group element is
a diagonal constant of length one. No product table or generation
witness is required as input. -/
theorem row_word (simple : SimpleQuotients.NonabelianSimple T) (width : NormalSubsetWidth T c)
    (rows : Fin b → Fin q → Fin t) (inj : Function.Injective rows) (target : Fin b → Fin t) :
    ∃ w : SignedWord (q+t), w.length ≤ b * (6 * (10 * b^2 * 4) * (c * DyadicCalendar.ceilLog t)) ∧
      ∀ i, evalWord T (Fin.append (rows i) id) w = target i := by
  classical
  by_cases pos : 0 < b
  · let e := Fintype.equivFin (Fin b → Carrier T)
    let G := transportGroup e
    let π := fun (i : Fin b) x => (e.symm x i).val
    let S := fun k => e (fun i => ⟨Fin.append (rows i) id k⟩)
    have epi (i) : SimpleQuotients.Epi G T (π i) := by
      constructor
      · intro x y
        unfold π G transportGroup
        dsimp only
        rw [e.symm_apply_apply]
        rfl
      intro z
      refine ⟨e (fun _ => ⟨z⟩),?_⟩
      simp only [π,e.symm_apply_apply]
    have atRow (i k) : π i (S k) = Fin.append (rows i) id k := by
      simp only [π,S,e.symm_apply_apply]
    have diag (i z) : π i (S (Fin.natAdd q z)) = z := by
      rw [atRow,Fin.append_right]
      rfl
    have one (i z) :
        evalWord T (fun k => π i (S k)) [(Fin.natAdd q z,true)] = z := by
      rw [CosetWords.eval_single]
      exact diag i z
    have short : ShortFactors (T:=fun _ : Fin b => T) π S 1 :=
      fun i => ⟨fun z => ⟨_,one i z⟩,fun z => ⟨_,Nat.le_refl _,one i z⟩⟩
    have independent : IndependentLists (T:=fun _ : Fin b => T) π S := by
      rintro i j ne ⟨θ,_,_,letters⟩
      have fixed (z) : θ z = z := by
        simpa only [diag] using letters (Fin.natAdd q z)
      apply ne
      apply inj
      funext k
      simpa only [fixed,atRow,Fin.append_left] using letters (Fin.castAdd t k)
    let goal := e (fun i => ⟨target i⟩)
    obtain ⟨w,len,word⟩ := direct_product_coordinates (fun _ : Fin b => simple) epi
      pos short independent c (DyadicCalendar.ceilLog t) (fun _ => width) (fun _ => le_rfl) goal
    refine ⟨w,len,?_⟩
    intro i
    rw [← CosetWords.map_eval G T (π i) (epi i).map_mul S _ (atRow i),word]
    simp only [π,goal,e.symm_apply_apply]
  exact ⟨[],Nat.zero_le _,fun i => (pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim⟩

end

section
open SWP.PositiveWalk SWP SWP.DirectProducts
open SWP.ClassicalGeometry (Carrier transportGroup)
variable {a b c n q t u : Nat} {T : FinGroup t}
variable {Ω : Type}

/-! ## Corollary 3.7 for arbitrary signed inputs with one-letter constants -/

/-- The input alphabet may have any size. The number q of lookup words
is independent of it. Allowed assignments need not be listed. -/
def tuple (T : FinGroup t) (S : Ω → Fin n → Fin t) (W : Fin q → SignedWord n) (x : Ω) :=
  fun i => evalWord T (S x) (W i)

/-- A constant costs one letter. Substitute the input words and these
letters in a spelling over the row alphabet. -/
theorem substitute (S : Ω → Fin n → Fin t) (lit : Fin t → Fin n)
    (const : ∀ x z, S x (lit z) = z)
    (W : Fin q → SignedWord n) (small : ∀ i, (W i).length ≤ u)
    (w : SignedWord (q+t)) :
    ∃ v : SignedWord n, v.length ≤ w.length * (u+1) ∧
      ∀ x, evalWord T (S x) v = evalWord T (Fin.append (tuple T S W x) id) w := by
  let D := Fin.append W (fun z => [(lit z,true)])
  have cost (i) : (D i).length ≤ u+1 := by
    induction i using Fin.addCases with
    | left j => rw [show D _ = W j from Fin.append_left _ _ _]; exact (small j).trans (Nat.le_succ _)
    | right j =>
      unfold D
      rw [Fin.append_right]
      exact Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨_,CosetWords.lift_length D cost w,?_⟩
  intro x
  have names : (fun k => evalWord T (S x) (D k)) = Fin.append (tuple T S W x) id := by
    funext k
    unfold D
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right,Fin.append_right,CosetWords.eval_single]
      exact const x i
  rw [CosetWords.lift_eval,names]

/-- Corollary 3.7. Enumerate the actual joint range, allowing the empty
range, and spell every prescribed function using at most a cubic cost
in the number of distinct tuples. -/
theorem lookup_inputs (simple : SimpleQuotients.NonabelianSimple T) (width : NormalSubsetWidth T c)
    (S : Ω → Fin n → Fin t) (lit : Fin t → Fin n) (const : ∀ x z, S x (lit z) = z)
    (W : Fin q → SignedWord n) (small : ∀ i, (W i).length ≤ u)
    (few : Nat.card (Set.range (tuple T S W)) ≤ a) (f : (Fin q → Fin t) → Fin t) :
    ∃ v : SignedWord n, v.length ≤ 240*c*a^3*(1+DyadicCalendar.ceilLog t)*(u+1) ∧
      ∀ x, evalWord T (S x) v = f (tuple T S W x) := by
  classical
  let I := Set.range (tuple T S W)
  let e := Fintype.equivFin I
  let rows := fun i => (e.symm i).val
  have inj : Function.Injective rows := fun _ _ h => e.symm.injective (Subtype.ext h)
  have b : Fintype.card I ≤ a := by rwa [Nat.card_eq_fintype_card] at few
  obtain ⟨w,len,read⟩ := row_word simple width rows inj (fun i => f (rows i))
  obtain ⟨v,cost,val⟩ := substitute (T:=T) S lit const W small w
  refine ⟨v,cost.trans (Nat.mul_le_mul_right _ (len.trans ?_)),?_⟩
  · have step : Fintype.card I * (6 * (10 * Fintype.card I ^ 2 * 4) * (c * DyadicCalendar.ceilLog t)) =
        240*c*Fintype.card I^3*DyadicCalendar.ceilLog t := by ring
    rw [step]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)) (Nat.le_add_left _ _)
  intro x
  let i : I := ⟨tuple T S W x,x,rfl⟩
  have eq : rows (e i) = tuple T S W x := congrArg Subtype.val (e.symm_apply_apply i)
  rw [val,← eq,read]

end

section
open SWP.PositiveWalk SWP.DyadicCalendar
open SWP.RootCitations.Appendix (NormalProducts)

/-! ## An absolute cubic lookup bound in natural logarithms -/

private theorem rounding {t : Nat} (h : 2 ≤ t) :
    1 + (ceilLog t : ℝ) ≤ (1 + 2 / Real.log 2) * (1 + Real.log t) := by
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have nonneg := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega) : (1:ℝ) ≤ t)
  have le : (ceilLog t : ℝ) ≤ 2 / Real.log 2 * Real.log t := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ log).mpr (log_mul_ceilLog_le_two h)
  linarith [show 0 < 2 / Real.log 2 by positivity]

/-- A single real coefficient works for every alphabet, group, tuple of
input words, family of allowed assignments and prescribed function. -/
theorem lookup_real (width : NormalProducts) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a n q t u : Nat} {T : FinGroup t}, SimpleQuotients.NonabelianSimple T →
      ∀ {Ω : Type} (S : Ω → Fin n → Fin t) (lit : Fin t → Fin n), (∀ x z, S x (lit z) = z) →
      ∀ W : Fin q → SignedWord n, (∀ i, (W i).length ≤ u) →
      Nat.card (Set.range (tuple T S W)) ≤ a → ∀ f : (Fin q → Fin t) → Fin t,
        ∃ v : SignedWord n, (v.length:ℝ) ≤ C * (a:ℝ)^3 * (1+Real.log t) * ((u:ℝ)+1) ∧
          ∀ x, evalWord T (S x) v = f (tuple T S W x) := by
  obtain ⟨c,bound⟩ := width.integer
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨240 * ((c:ℝ)+1) * (1 + 2 / Real.log 2),by positivity,?_⟩
  intro a n q t u T simple Ω S lit const W len few f
  obtain ⟨v,hv,val⟩ := lookup_inputs simple (bound T simple) S lit const W len few f
  obtain ⟨x,y,ne⟩ := simple.1
  have two : 2 ≤ t := by
    have neq : (T.mul x y).val ≠ (T.mul y x).val := fun e => ne (Fin.ext e)
    omega
  refine ⟨v,?_,val⟩
  have h : (v.length:ℝ) ≤ 240*c*(a:ℝ)^3*(1+(ceilLog t:ℝ))*((u:ℝ)+1) := by exact_mod_cast hv
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 240*((c:ℝ)+1)*(a:ℝ)^3*((1+2/Real.log 2) * (1+Real.log t)) := by
      exact mul_le_mul (by gcongr; linarith) (rounding two) (by positivity) (by positivity)
    _ = _ := by ring

end

end SWP.LookupTemplate
