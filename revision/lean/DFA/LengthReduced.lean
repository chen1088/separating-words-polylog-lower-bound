import DFA.LengthOrbit

/-!
# Primitive actions with trivial solvable radical
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent Verification Socle Sampling Equiv Subgroup Finset

variable {n m : ℕ} {U : Subgroup (Perm (Fin n))} {G X : Type} [Group G]

/-- Induction hypothesis for smaller permutation degrees. -/
def Smaller (n : ℕ) : Prop :=
  ∀ m<n, ∀ H : Subgroup (Sym m), len H ≤ 12*(m-1)

lemma Smaller.action [Finite G] [Fintype X] (ih : Smaller n) (p : G →* Perm X)
    (less : Fintype.card X<n) : price p ≤ 12*(Fintype.card X-1) := by
  have h : (number p).ker ≤ p.ker :=
    fun x hx => MonoidHom.mem_ker.mpr ((number_one p x).mp hx)
  exact (through h).trans (ih _ less _)

lemma double_small (hn : 8≤n) : 2*Nat.log 2 n<n := by
  have le : 3≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 (by omega : n≠0))
  generalize Nat.log 2 n=j at *
  induction j, le using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

lemma trivial_cost [Finite G] [Fintype X] (p : G →* Perm X) (inj : Injective p)
    (sz : Fintype.card X≤2^m) : len G ≤ m*Fintype.card X := by
  apply by_size
  rw [pow_mul]
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_perm,Nat.card_eq_fintype_card]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left sz _)

lemma tiny (U : Subgroup (Sym n)) (sm : n<8) : len U ≤ 128*Nat.log 2 n := by
  have h := trivial_cost U.subtype U.subtype_injective
    (show Fintype.card (Fin n)≤2^(Nat.log 2 n+1) by
      rw [Fintype.card_fin]
      exact (Nat.lt_pow_succ_log_self (by decide) n).le)
  rw [Fintype.card_fin] at h
  by_cases l : 2≤n
  · have a := DiameterProof.log_pos l
    nlinarith
  apply by_size
  apply (Nat.card_le_card_of_injective _ U.subtype_injective).trans
  rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact (Nat.factorial_le (show n≤1 by omega)).trans (Nat.two_pow_pos _)

lemma rigid [Fintype G] (red : Reduced G) :
    len (arrange G).ker ≤ ∑ a : Pieces G, weight a.val := by
  apply (subdirect univ onPiece (fun x hx =>
    jointly_faithful red x (fun a => hx a (mem_univ a)))).trans
  apply sum_le_sum
  intro a _
  haveI := a.property.simple
  exact automorphism _ (covers_inners a)

theorem reduced_cost (k : Reference.Kohl) (ih : Smaller n)
    (red : Reduced U) (hn : 8≤n) (prim : Primitive U.subtype) :
    len U ≤ 31*Nat.log 2 n := by
  let x : Fin n := ⟨0,by omega⟩
  have tr := full_socle (Reference.standard_primitive prim) x
    ⟨⟨1,by omega⟩,fun e => by have : (0:ℕ)=1 := congrArg Fin.val e; contradiction⟩
  have cnt := component_count red tr x
  have topCost := ih _ (cnt.trans_lt (double_small hn)) (arrange U).range
  have bottom := (rigid red).trans (orbit_bill k red tr x)
  apply (split (arrange U)).trans
  exact (Nat.add_le_add topCost bottom).trans (by omega)

end
end DFA.Revision.Composition
