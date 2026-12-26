import SWP.S06FactorActions.Reduction.ReduceDiameter
import SWP.S02Identities.RealDiameterInput
import SWP.S08OrbitComparisons.Root.Trials.Build

/-! # Lemma 8.24, a uniform bound for the three trees

The slot and length exponents are fixed before the degree and every
finite action. The conclusion retains the solution in the positive root
alphabet, before expanding the binary dictionary. -/

namespace SWP.RootCitations

section
open SWP.PositiveWalk
open SWP.OrbitBudget (Fee)
open SWP.RootCompact (firstPower)

namespace Parameters

variable (p : Parameters)

def trial := RootMix.degree p.C (p.h+1) p.slots (RootCycle.degree p.h p.e+2) p.e p.width
def splitCost := max p.slots
  (RootBatch.budget p.C (RootBatch.testDegree p.trial (p.h+1)) (p.h+1) p.slots p.e p.width)

theorem trials : Trials p p.trial := RootMix.build _ _ _ _ _ _

theorem rows (u : Nat) : StoredRows p p.splitCost u := by
  intro K n G gen ys zs big joint ls x raw l t b g ind
  exact g.mixed raw ind p.trials (le_max_right _ _) (le_max_left _ _)

end Parameters

variable {p : Parameters}

def Uniform (p : Parameters) (D : Nat) :=
  ∀ K, 2 ≤ K → ∀ {n} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee},
    Reduce.Separating G gen K → ModelList.Lists G ys zs → Solved p K D G gen ys zs

/-- The root solution for every separating family of degree-K projections.
There is no row, table, terminal reader or tree hypothesis. -/
theorem Inputs.root (inp : Inputs p) : ∃ D, Uniform p D := by
  obtain ⟨R,read⟩ := RootLevel.readingBound inp
  refine ⟨RootWords.exponent p.splitCost p.slots p.width p.h p.w (p.terminal R)
    30 (firstPower p.C),?_⟩
  intro K big n G gen ys zs joint ls
  exact inp.solved read (le_max_left _ _) (Nat.le_refl _) (p.rows _) big joint ls

theorem Uniform.tables {D : Nat} (h : Uniform p D) : AllTables.Uniform (D+p.cost) := by
  intro K big
  apply ModelList.Seeds.prepared
  intro n G gen joint
  obtain ⟨ys,zs,ls⟩ := ModelList.Lists.exists_lists G
  exact ⟨ys,zs,ls,(h K big joint.separating ls).passes⟩

theorem Inputs.tables (inp : Inputs p) : ∃ D, AllTables.Uniform D := by
  obtain ⟨D,root⟩ := inp.root
  exact ⟨_,root.tables⟩

end

section
variable {p : Parameters}

/-! ## The logarithmic length of the positive root solution -/

/-- Lemma 8.24 in the root alphabet. The one bound covers the reference
and all requested variants in every instance of the three trees. -/
theorem Inputs.root_length (inp : Inputs p) :
    ∃ D, Uniform p D ∧ ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k →
      Real.log (RootWords.limit k D) ≤ M * (Real.logb 2 k)^2 := by
  obtain ⟨D,root⟩ := inp.root
  refine ⟨D,root,5 * (D : ℝ) + 1,by positivity,?_⟩
  intro k big
  have h : 0 < RootWords.limit k D := Nat.pow_pos (by decide : 0 < 2)
  have le := AllTables.price_real (C:=D) (p:=1) big h
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  rw [Nat.cast_one,Real.log_one,add_zero] at le
  exact le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _))

end

section
open SWP.DyadicCalendar SWP.External
variable {p : Parameters}

/-! ## Theorem 6.1 for a collection of permutation assignments -/

/-- Padding does not enlarge the diameter term. The exponent is fixed
before the degree, collection, and joint realization are chosen. -/
theorem Uniform.collection {D : Nat} (root : Uniform p D) {k : Nat} (big : 2 ≤ k)
    {C : ∀ d, Table (Fin d) → Prop} (small : Reduce.Small k C)
    (perm : ∀ d t, C d t → PermTable t) :
    ∃ Δ, Reduce.Diameter C Δ ∧ Reduce.Result C (Reduce.bound (90+(D+p.cost)) (ceilLog k) Δ) := by
  obtain ⟨n,G,S,j⟩ := Reduce.padded_joint k perm
  have sep := j.of_degree (fun _ _ h => h.1)
  have joint := j.compress small
  obtain ⟨ys,zs,ls⟩ := ModelList.Lists.exists_lists G
  have sol := root k big sep ls
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) (ModelList.within_delta ys).1
  exact ⟨_,joint.diameter ls,Reduce.reduced big (ceilLog_spec _).1 pos generalized_palfy_wolf
    small joint (ls.supply C sol.passes)⟩

/-- The actual maximum ranges over the original transition groups.
In particular the collection may be empty or omit all large alternating factors. -/
theorem Inputs.reduction (inp : Inputs p) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : Nat, 2 ≤ k → ∀ C : ∀ d, Table (Fin d) → Prop,
      Reduce.Small k C → (∀ d t, C d t → PermTable t) →
      ∃ Δ, Reduce.Diameter C Δ ∧ ∃ u v : Word,
        u ≠ v ∧ Balanced u v ∧ u.length = v.length ∧ 0 < u.length ∧
        (∀ d t, C d t → ∀ x, run t x u = run t x v) ∧
        Real.log u.length ≤ M * ((Real.logb 2 k)^2 + Real.log Δ) := by
  obtain ⟨D,root⟩ := inp.root
  refine ⟨5 * ((90+(D+p.cost) : Nat) : ℝ), by positivity, ?_⟩
  intro k big C small perm
  obtain ⟨Δ,dia,u,v,ne,bal,len,le,same⟩ := root.collection big small perm
  have pos : 0 < u.length := by
    cases u <;> cases v <;> simp_all
  refine ⟨Δ,dia,u,v,ne,bal,len,pos,same,AllTables.price_real big pos ?_⟩
  rw [max_eq_right dia.1.1]
  exact le

end

end SWP.RootCitations
