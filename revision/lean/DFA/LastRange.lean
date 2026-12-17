import DFA.EpochAssembly

/-!
# Isolating the last range of simple groups

The outstanding visits are specified by order, index and exclusion
of the natural alternating models. This file proves the exact
reduction from the dyadic identity bound to those visits.
-/
namespace DFA.Revision
noncomputable section
open Classical Assembly Descent Verification Sampling

variable {r g t a b c d J N : ℕ} {P S : Type} [Group P] [Group S] [Fintype S]
    {A B : Subgroup P}

structure Hard (r g t : ℕ) (S : Type) [Group S] [Fintype S] : Prop where
  index : ∃ K : Subgroup S, K≠⊤ ∧ K.index ≤ 2^g
  big : 2^light r g t < Fintype.card S
  other : ¬∃ m, 9≤m ∧ Nonempty (S ≃* alternatingGroup (Fin m))

def Last (r g t : ℕ) (A B : Subgroup P) :=
  ∀ S : Type, ∀ [Group S] [Fintype S] [IsSimpleGroup S],
    Nonabelian S → Hard r g t S → Peels A B S

def LastVisits (c r t : ℕ) :=
  ∀ g, Range r g t → ∀ C : State r, Achieve C (c*price r g t) (Last r g t)

lemma pass (nat : Natural A B g) (small : Bounded A B (light r g t)) (rest : Last r g t A B) :
    Pass r g A B := by
  intro T _ _ _ na listed
  by_cases s : Fintype.card T ≤ 2^light r g t
  · exact small T na s
  obtain ⟨K,ne,fit⟩ := listed.resolve_left (fun h => s
    (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))
  by_cases al : ∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))
  · obtain ⟨m,le,⟨e⟩⟩ := al
    have big : 10≤m := by
      by_contra! low
      apply s
      apply le_trans _ (Nat.pow_le_pow_right (by decide) (show 64≤light r g t from
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans (Nat.le_add_right _ _)))
      rw [Fintype.card_congr e.toEquiv]
      apply (Fintype.card_le_of_injective _ (alternatingGroup (Fin m)).subtype_injective).trans
      rw [Fintype.card_perm,Fintype.card_fin]
      exact (Nat.factorial_le (show m≤9 by omega)).trans (by decide)
    exact (nat m big ((alternating_index le e ne).trans fit)).copy e.symm
  exact rest _ na ⟨⟨K,ne,fit⟩,lt_of_not_ge s,al⟩

def combined (a c : ℕ) := 950+natUnit a+(950+lightUnit)+c

theorem visits [Fact OrderList] (out : OuterBound)
    (est : AltEstimate a) (rest : LastVisits c r t) :
    Visits (combined a c) r t := by
  intro g ok C
  have two : Achieve C ((950+natUnit a+(950+lightUnit))*price r g t)
      (fun A B => Natural A B g ∧ Bounded A B (light r g t)) := by
    rw [add_mul]
    apply (natural est ok C).next (small_order out ok)
    intro A B V old last nat small
    exact ⟨fun i l h => (nat i l h).later last.le,
      fun T _ _ _ na fit => (small T na fit).earlier old last.le⟩
  rw [combined,add_mul]
  apply two.next (rest g ok)
  intro A B V old last first final
  exact pass (fun i l h => (first.1 i l h).later last.le)
    (fun T _ _ _ na fit => (first.2 T na fit).later last.le)
    (fun T _ _ _ na h => (final T na h).earlier old last.le)

def HighComparison :=
  ∃ c J N : ℕ, 512≤J ∧ 128≤N ∧
    ∀ r t, N≤t → 2^(J*t)≤r+1 → LastVisits c r t

lemma select (threshold : 128≤N) (size : 512≤J) (large : 2^(J*N)≤r) :
    ∃ t, Settings r t ∧ N≤t ∧ 2^(J*t)≤r+1 ∧ gain r≤t*(2*J) := by
  let t := Nat.log 2 (r+1)/J
  have pos : 0<J := by omega
  have lo : N≤t := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm,← Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : r+1≠0)]
    omega
  have space : 2^(J*t)≤r+1 := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self _ (by omega))
  refine ⟨t,⟨threshold.trans lo,(Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ size)).trans space⟩,lo,space,?_⟩
  have h : gain r≤J*(t+1) := Nat.lt_mul_div_succ _ pos
  exact h.trans ((Nat.mul_le_mul_left J (show t+1≤2*t by omega)).trans_eq (by ring))

theorem from_high (tables : Tables) (length : CoarseLength) (high : HighComparison) : Short hS := by
  obtain ⟨a,d⟩ := estimate tables.blocks length
  obtain ⟨c,J,N,size,threshold,rest⟩ := high
  letI : Fact OrderList := ⟨tables.numbers.orders⟩
  have out := Reference.outer_of_kohl (Cubic.kohl tables.blocks)
  let b := combined a c
  refine ⟨129*(foundation+10*b)*(2*J),2^(J*N),?_⟩
  intro r big
  obtain ⟨t,ok,lo,space,gain_le⟩ := select threshold size big
  refine ⟨total b r t,law length out ok (visits out d (rest _ _ lo space)),?_⟩
  apply (Nat.mul_le_mul_left _ gain_le).trans
  rw [← mul_assoc,mul_right_comm (129*(foundation+10*b))]
  exact Nat.mul_le_mul_right _ (total_price ok b)

end
end DFA.Revision
