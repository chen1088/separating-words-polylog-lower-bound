import DFA.LengthReduced

/-!
# Degree induction

The linear bound in smaller degrees suffices both for blocks and
for the permutation actions that arise in the linear argument.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent Equiv Finset
variable {n : ℕ} {U : Subgroup (Sym n)}

lemma unconnected (lo : 2≤n) (ih : Smaller n) (no : ¬Transitive U.subtype) :
    len U ≤ 12*(n-1) := by
  let x : Fin n := ⟨0,by omega⟩
  let P := reached U.subtype x
  have self : P x := ⟨1,by rw [map_one]; rfl⟩
  obtain ⟨y,miss⟩ := not_reached no x
  have sp : Fintype.card {x // P x}<n := by
    simpa using Fintype.card_subtype_lt (p:=P) miss
  have pos : 0<Fintype.card {x // P x} := Fintype.card_pos_iff.mpr ⟨⟨x,self⟩⟩
  have sc := Fintype.card_subtype_compl P
  rw [Fintype.card_fin] at sc
  let p := onPart U.subtype P (reached_stable _ x)
  let q := onPart U.subtype (fun y => ¬P y) (fun g y => not_congr (reached_stable _ x g y))
  have inj : Injective (q.comp p.ker.subtype) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro z
    by_cases h : P z
    · exact congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp g.property) ⟨z,h⟩)
    exact congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp hg) ⟨z,h⟩)
  apply (split p).trans
  rw [←full_price _ inj]
  exact (Nat.add_le_add (ih.action p sp) (ih.action (X:={z // ¬P z}) (q.comp p.ker.subtype) (by omega))).trans
    (by omega)

lemma blocks (ih : Smaller n) (tr : Transitive U.subtype) (b : HasBlocks U.subtype) :
    len U ≤ 12*(n-1) := by
  obtain ⟨d,lo,hi,p,z,onto,eq⟩ := b
  let i : Fin d := ⟨0,by omega⟩
  have cap := pieces tr onto eq i
  have pos : 0<piece z i := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at cap; omega
  have lt : piece z i<n := by nlinarith
  let a := DiameterProof.Cubic.Factors.restrict eq
  have hit := subdirect univ a (fun g h => DiameterProof.Cubic.Factors.detects eq
    U.subtype_injective g (fun j => MonoidHom.mem_ker.mpr (h j (mem_univ j))))
  have cost (j : Fin d) : price (a j) ≤ 12*(piece z i-1) := by
    rw [←same_size tr onto eq j i]
    exact ih.action _ ((same_size tr onto eq j i).trans_lt lt)
  have m := hit.trans (sum_le_sum (fun j _ => cost j))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at m
  apply (split p).trans
  apply (Nat.add_le_add (ih d hi p.range) m).trans
  rw [← Nat.mul_assoc d,mul_comm d 12,mul_assoc,Nat.mul_sub d,cap,mul_one]
  omega

lemma enough (large : 256≤n) : 128*Nat.log 2 n ≤ 12*(n-1) := by
  have l : 8≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) large
  have p : 16*Nat.log 2 n≤n := by
    apply le_trans _ (Nat.pow_log_le_self 2 (by omega : n≠0))
    generalize Nat.log 2 n=j at *
    induction j, l using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  omega

lemma small_degree (sm : n<256) (U : Subgroup (Sym n)) : len U ≤ 12*(n-1) := by
  by_cases few : n≤2
  · apply by_size
    apply (Nat.card_le_card_of_injective _ U.subtype_injective).trans
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
    interval_cases n <;> decide
  have h := trivial_cost U.subtype U.subtype_injective
    (show Fintype.card (Fin n) ≤ 2^8 by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  omega

def ForPrimitive (n : ℕ) :=
  ∀ U : Subgroup (Sym n), 2≤n → Primitive U.subtype → len U ≤ 128*Nat.log 2 n

lemma induction_step (ih : Smaller n) (p : ForPrimitive n) (U : Subgroup (Sym n)) :
    len U ≤ 12*(n-1) := by
  by_cases sm : n<256
  · exact small_degree sm U
  by_cases tr : Transitive U.subtype
  · by_cases b : HasBlocks U.subtype
    · exact blocks ih tr b
    exact (p U (by omega) ⟨tr,b⟩).trans (enough (by omega))
  exact unconnected (by omega) ih tr

theorem by_degree (step : ∀ n, Smaller n → ForPrimitive n) (n : ℕ) : ForPrimitive n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have all (d) (l : d≤n) : Smaller d := by
      induction d with
      | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
      | succ d prev =>
        have sm := prev (by omega)
        intro m hm
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with less|rfl
        · exact sm _ less
        exact induction_step sm (ih _ (by omega))
    exact step _ (all n le_rfl)

end
end DFA.Revision.Composition
