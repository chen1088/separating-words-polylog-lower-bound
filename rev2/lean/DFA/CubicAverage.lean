import DFA.CubicLift

/-!
# One eight-point set for the corrections

Double counting makes the averaging argument independent of any
probability library. We charge the exceptional set once for each of
the eight chosen points. The resulting support is at most 4n/25.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {H : Subgroup (Perm E)} {π : H →* alternatingGroup F}

def miss (A : E → Finset F) (y : F) : Finset E :=
  univ.filter fun x => y ∉ A x

omit [DecidableEq E] in
lemma count_misses (A : E → Finset F) :
    (∑ y : F, (miss A y).card) = ∑ x : E, ((A x)ᶜ).card := by
  simp only [miss,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have e : (univ.filter fun y => y ∉ A x) = (A x)ᶜ := by ext; simp
  rw [←card_filter,e]

omit [DecidableEq E] in
lemma total_misses (A : E → Finset F) (h : ∀ x, 99*Fintype.card F ≤ 100*(A x).card) :
    100*(∑ y : F, (miss A y).card) ≤ Fintype.card E * Fintype.card F := by
  rw [count_misses,mul_sum]
  apply le_trans (b:=∑ _ : E, Fintype.card F)
  · apply sum_le_sum
    intro x _
    rw [card_compl]
    have := h x
    omega
  simp

lemma choose_eight (A : E → Finset F)
    (h : ∀ x, 99*Fintype.card F ≤ 100*(A x).card)
    (p : 0 < Fintype.card E) (wide : 16 ≤ Fintype.card F) :
    ∃ D : Finset F, D.card=8 ∧ 50*(D.biUnion (miss A)).card ≤ 8*Fintype.card E := by
  let B := univ.filter fun y => 50*(miss A y).card ≤ Fintype.card E
  have small : 2*Bᶜ.card ≤ Fintype.card F := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = ∑ _ ∈ Bᶜ, 2*Fintype.card E := by simp; ring
      _ ≤ ∑ y ∈ Bᶜ, 100*(miss A y).card := by
        apply sum_le_sum
        intro y hy
        have n := mem_compl.mp hy
        simp only [B,mem_filter,mem_univ,true_and,not_le] at n
        omega
      _ ≤ ∑ y : F, 100*(miss A y).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [←mul_sum]; exact total_misses A h
  rw [card_compl] at small
  obtain ⟨D,s,c⟩ := exists_subset_card_eq (by omega : 8 ≤ B.card)
  refine ⟨D,c,(Nat.mul_le_mul_left _ card_biUnion_le).trans ?_⟩
  rw [mul_sum]
  apply le_trans (b:=∑ _ ∈ D, Fintype.card E)
  · exact sum_le_sum fun _ hy => (mem_filter.mp (s hy)).2
  simp [c]

theorem common_set (babai : AlternatingQuotients)
    (width : 1000*bits (Fintype.card E) ≤ Fintype.card F)
    (pos : 0 < Fintype.card E) (p : 2 ≤ bits (Fintype.card E))
    (surj : Function.Surjective π) :
    ∃ (D : Finset F) (U : Finset E), D.card=8 ∧ 50*Uᶜ.card ≤ 8*Fintype.card E ∧
      ∀ x ∈ U, Correctable π D x := by
  choose A m c using large_correctable babai width p surj
  obtain ⟨D,t,s⟩ := choose_eight A m pos (by omega)
  refine ⟨D,(D.biUnion (miss A))ᶜ,t,by rwa [compl_compl],?_⟩
  intro x hx
  apply (c x).mono
  intro y hy
  by_contra n
  apply mem_compl.mp hx
  exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,n⟩⟩

end
end DFA.DiameterProof.Cubic
