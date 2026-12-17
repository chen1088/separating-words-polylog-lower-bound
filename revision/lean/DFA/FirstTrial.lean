import DFA.VisibleValues

/-!
# Selecting the first successful trial

Trial indices are ordered once, independently of the input.
The circuit checks all earlier trials in parallel.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Selector Finset

variable {Y I : Type} [Fintype I] {A : Input Y} {d n : ℕ} {P : I → Y → Prop}

lemma first (size : Fintype.card I≤2^n) (test : ∀ i, Depth A d (P i))
    (ex : ∀ y, ∃ i, P i y) :
    ∃ f : Y → I, (∀ y, P (f y) y) ∧ Seen A (d+2*n+5) f := by
  let num := Fintype.equivFin I
  have choose (y : Y) : ∃ i, P i y ∧ ∀ j, P j y → num i≤num j := by
    obtain ⟨i,hi⟩ := ex y
    let s := univ.filter (fun j => P j y)
    obtain ⟨k,hk,b⟩ := exists_min_image s num
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨k,(mem_filter.mp hk).2,fun j hj => b j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  choose f good low using choose
  refine ⟨f,good,?_⟩
  have past (i j : I) : Depth A (d+1) (fun y => P j y → num i≤num j) := by
    by_cases h : num i≤num j
    · exact (Depth.truth.weaken (Nat.zero_le (d+1))).iff_at (by simp [h])
    exact (test j).neg.iff_at (by simp [h])
  have eq (i : I) : Depth A (d+1+n+1) (fun y => f y=i) := by
    have h := (test i).weaken (show d≤d+1+n by omega)
    apply (h.both (Depth.every size (past i))).iff_at
    intro y
    constructor
    · rintro rfl
      exact ⟨good y,low y⟩
    rintro ⟨hi,least⟩
    exact num.injective (le_antisymm (low y i hi) (least _ (good y)))
  exact (Seen.of_labels size (Nat.succ_pos _) eq).more (by omega)

lemma choice (size : Fintype.card I≤2^n) (test : ∀ i, Depth A d (P i)) (i₀ : I) :
    ∃ f : Y → I, (∀ y, (∃ i, P i y) → P (f y) y) ∧ Seen A (d+3*n+10) f := by
  let R := fun i y => P i y ∨ ¬∃ j, P j y
  have check (i : I) : Depth A (d+n+4) (R i) := by
    have no := Depth.every size (fun j => (test j).neg)
    have h := (test i).weaken (show d≤d+1+n by omega)
    exact (h.either no).weaken (show d+1+n+3≤d+n+4 by omega) |>.iff_at (by simp [R])
  have ex (y : Y) : ∃ i, R i y := by
    by_cases h : ∃ i, P i y
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,.inl hi⟩
    exact ⟨i₀,.inr h⟩
  obtain ⟨f,h,sel⟩ := first size check ex
  exact ⟨f,fun y hy => (h y).resolve_right (not_not_intro hy),sel.more (by omega)⟩

end
end DFA.Revision.Circuit
