import DFA.Fractions

/-!
# Identities on exactly k points

The finite statements in Theorem 1.2 use only elementary word
operations and the transfer construction. The symmetric group
acts on the left in Lean. Taking inverses reconciles its product
with reading the positive words from left to right.
-/
namespace DFA.Revision
noncomputable section
open Classical NormalWords Equiv Real LogEstimates
variable {k : ℕ} {u v : Word}

theorem permutation_iff :
    PermutationLaw k u v ↔ ∀ z : Bool → Perm (Fin k), (u.map z).prod=(v.map z).prod := by
  refine ⟨?_,fun h => Assembly.from_fixed _ _ h⟩
  intro h z
  let t : Table (Fin k) := fun i x => (z i)⁻¹ x
  have step (w : Word) (x : Fin k) : run t x w=(val z w)⁻¹ x := by
    induction w generalizing x with
    | nil => simp [val]
    | cons i w ih =>
      rw [run_cons,ih,val_cons,mul_inv_rev,Perm.mul_apply]
  change val z u=val z v
  apply inv_injective
  apply Perm.ext
  intro x
  rw [← step,← step]
  exact h _ (Fintype.card_fin _).le t (fun i => (z i)⁻¹.bijective) x

theorem transformation_iff :
    TransformationLaw k u v ↔ ∀ (t : Bool → Fin k → Fin k) (x : Fin k),
      u.foldl (fun s b => t b s) x = v.foldl (fun s b => t b s) x := by
  rw [← Search.agrees_iff,Search.agrees,decide_eq_true_eq]
  simp only [run_fold]

theorem permutation_minimum (k : ℕ) :
    IsLeast {n : ℕ | ∃ u v : Word, u≠v ∧ u.length=n ∧ v.length=n ∧
      ∀ z : Bool → Perm (Fin k), (u.map z).prod=(v.map z).prod} (hS k) := by
  simp only [← permutation_iff]
  exact ⟨shortest_permutation k,fun _ h => Nat.find_min' (permutation_exists k) h⟩

theorem transformation_minimum (k : ℕ) :
    IsLeast {n : ℕ | ∃ u v : Word, u≠v ∧ u.length=n ∧ v.length=n ∧
      ∀ (t : Bool → Fin k → Fin k) (x : Fin k),
        u.foldl (fun s b => t b s) x = v.foldl (fun s b => t b s) x} (hT k) := by
  simp only [← transformation_iff]
  exact ⟨shortest_transformation k,fun _ h => Nat.find_min' (transformation_exists k) h⟩

/-- Doubling preserves positivity and gives balance for permutation
identities. The corresponding statement for all maps is DFA.balanced. -/
theorem balanced_permutation (k : ℕ) :
    ∃ u v : Word, u≠v ∧ u.length=2*hS k ∧ v.length=2*hS k ∧
      (∀ a : Bool, u.count a=v.count a) ∧ PermutationLaw k u v := by
  obtain ⟨u,v,d,a,b,p⟩ := shortest_permutation k
  refine ⟨u++v,v++u,?_,by simp [a,b,two_mul],by simp [a,b,two_mul],?_,?_⟩
  · exact fun eq => d (List.append_inj_left eq (a.trans b.symm))
  · intro x
    simp only [List.count_append,Nat.add_comm]
  · intro E fe he t bij x
    rw [run_append,run_append,p E he t bij x,p E he t bij]

/-- A real constant for the comparison at every degree k ≥ 2. -/
theorem length_comparison (hk : 2≤k) :
    hS k≤hT k ∧ (hT k:ℝ)≤exp (2100*log k^2)*(hS k:ℝ) := by
  obtain ⟨l,r⟩ := pair_shortest_transfer hk
  refine ⟨l,(Nat.cast_le.mpr r).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have k2 : (2:ℝ)≤k := by exact_mod_cast hk
  have p := half.trans (log_le_log (by norm_num) k2)
  have ceil := Nat.clog_mono_right 2 (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
  rw [Nat.clog_pow _ _ (by decide)] at ceil
  have c : (Nat.clog 2 k:ℝ) ≤ (Nat.log 2 k:ℝ)+1 := by exact_mod_cast ceil
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  push_cast
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [lower k]) (log_natCast_nonneg k)

end
end DFA.Revision
