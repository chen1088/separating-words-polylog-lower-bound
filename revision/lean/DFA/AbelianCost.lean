import DFA.SmallBrackets

/-!
# Short words in the visible part of an abelian layer

Only the changes made by single generators need to have bounded
order. An arbitrary central remainder will be handled separately.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Sampling DiameterProof

variable {G : Type} [CommGroup G] [Fintype G] {U : Set G} {E r : ℕ}

lemma cyclic_word {x y : G} (hx : x∈U) (bound : orderOf x≤E)
    (hy : y∈Subgroup.zpowers x) : Sampling.Cost U E y := by
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  let m := n%(orderOf x:ℤ)
  have p : 0 < (orderOf x : ℤ) := by exact_mod_cast orderOf_pos x
  have lo : 0≤m := Int.emod_nonneg _ p.ne'
  have hi : m<(orderOf x:ℤ) := Int.emod_lt_of_pos _ p
  have eq : x^m.toNat=x^n := by rw [← zpow_natCast,Int.toNat_of_nonneg lo,zpow_mod_orderOf]
  rw [←eq]
  exact ((Sampling.Cost.letter hx).pow _).weaken (by omega)

lemma abelian_cost (size : Fintype.card G≤2^r) (ex : ∀ x∈U, orderOf x≤E)
    {y : G} (hy : y∈Subgroup.closure U) : Sampling.Cost U (r*E) y := by
  let n (A : Subgroup G) := Nat.log 2 (Fintype.card A)
  let good := {A : Subgroup G | ∀ x∈A, Sampling.Cost U (n A*E) x}
  have base : (⊥ : Subgroup G)∈good := by
    intro x hx
    rw [Subgroup.mem_bot.mp hx]
    exact Sampling.Cost.one _ _
  obtain ⟨A,ok,maxi⟩ := Set.Finite.exists_maximal_wrt n good (Set.toFinite _) ⟨_,base⟩
  have sub : U⊆A := by
    intro x hx
    by_contra no
    let B := A ⊔ Subgroup.zpowers x
    have b : A≤B := le_sup_left
    have u : x∈B := (show Subgroup.zpowers x≤B from le_sup_right) (Subgroup.mem_zpowers x)
    have big := Socle.twice b (fun le => no (le u))
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at big
    have lt : n A+1 ≤ n B := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ Fintype.card_pos.ne')).trans big
    have next : B∈good := by
      intro z hz
      obtain ⟨a,ha,v,hv,rfl⟩ := Subgroup.mem_sup.mp hz
      apply ((ok a ha).mul (cyclic_word hx (ex x hx) hv)).weaken
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lt
    exact (Nat.ne_of_lt lt) (maxi B next (Nat.le_of_succ_le lt))
  have far := (Subgroup.closure_le _).mpr sub hy
  have le : n A≤r := Descent.log_cap
    ((Fintype.card_le_of_injective _ A.subtype_injective).trans size)
  exact (ok _ far).weaken (Nat.mul_le_mul_right _ le)

end
end DFA.Revision.Series
