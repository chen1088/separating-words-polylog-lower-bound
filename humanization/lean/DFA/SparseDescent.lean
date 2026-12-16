import DFA.Splitting
import DFA.Frames
import DFA.Sampling

/-!
# A sparse power in the alternating group diameter argument
-/

/-! An arithmetic version of the small-support power step in the
alternating group diameter argument.  No squarefreeness assumption
on cycle lengths outside the distinguished set is needed. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Function Equiv
variable {α : Type} {Q n p k : ℕ} {S : Finset α}

lemma limited_lcm (f : α → ℕ) (pos : ∀ x, 0<f x)
    (hk : 0<k) (low : ∀ x ∈ S, (f x).factorization p < k) :
    ∃ t : ℕ, 0<t ∧ t.factorization p < k ∧ ∀ x ∈ S, f x ∣ t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simpa using hk,by simp⟩
  | @insert x s fresh ih =>
    have a := low x (mem_insert_self _ _)
    obtain ⟨d,pd,v,h⟩ := ih (fun y hy => low y (mem_insert_of_mem hy))
    refine ⟨(f x).lcm d,Nat.lcm_pos (pos x) pd,?_,?_⟩
    · rw [Nat.factorization_lcm (pos x).ne' pd.ne']
      exact max_lt a v
    intro y hy
    rcases mem_insert.mp hy with rfl|hs
    · exact Nat.dvd_lcm_left _ _
    exact dvd_trans (h y hs) (Nat.dvd_lcm_right _ _)

lemma underrepresented (f : α → ℕ) (pos : ∀ x, 0<f x)
    (small : ∀ x ∈ S, f x ≤ n) (many : 0<S.card) (large : n^4<Q) :
    ∃ p, 0<Q.factorization p ∧
      4*(S.filter fun x => Q.factorization p ≤ (f x).factorization p).card < S.card := by
  have pp : 0<S.prod f := prod_pos (fun x _ => pos x)
  have pq : 0<Q := Nat.zero_lt_of_lt large
  have lt : (S.prod f)^4 < Q^S.card := by
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left large many.ne')
    have ub : S.prod f ≤ n^S.card := by
      rw [←prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) small
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ub _
  by_contra! no
  apply (not_le.mpr lt)
  apply Nat.le_of_dvd (Nat.pow_pos pp)
  apply (Nat.factorization_le_iff_dvd (Nat.pow_pos pq).ne' (Nat.pow_pos pp).ne').mp
  rw [Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_prod
    (show ∀ x ∈ S, f x ≠ 0 from fun x _ => (pos x).ne')]
  intro p
  rw [Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul,smul_eq_mul]
  by_cases h : 0<Q.factorization p
  · let R := S.filter fun x => Q.factorization p ≤ (f x).factorization p
    have a : R.card * Q.factorization p ≤ ∑ x ∈ S, (f x).factorization p := by
      rw [←smul_eq_mul,←sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show R⊆S from filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _))
      exact sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    exact (Nat.mul_le_mul_right _ (no p h)).trans (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 a)
  rw [show Q.factorization p=0 by omega,mul_zero]
  exact Nat.zero_le _

theorem sparse_multiple (f : α → ℕ) (pos : ∀ x, 0<f x)
    (small : ∀ x ∈ S, f x ≤ n) (many : 0<S.card) (large : n^4<Q) :
    ∃ t : ℕ, 0<t ∧ ¬ Q∣t ∧ 4*(S.filter fun x => ¬ f x ∣ t).card < S.card := by
  obtain ⟨p,k,thin⟩ := underrepresented f pos small many large
  let T := S.filter fun x => (f x).factorization p < Q.factorization p
  obtain ⟨t,pt,low,all⟩ := limited_lcm (S:=T) f pos k (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨t,pt,?_,lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_card ?_)) thin⟩
  · intro dvd
    exact (not_le.mpr low) (((Nat.factorization_le_iff_dvd (Nat.zero_lt_of_lt large).ne'
      pt.ne').mpr dvd) p)
  intro x hx
  obtain ⟨xs,no⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xs,le_of_not_gt (fun h => no (all x (mem_filter.mpr ⟨xs,h⟩)))⟩

end
end DFA.DiameterProof

/-! A power is nontrivial on the distinguished set but moves
fewer than one quarter of the points in the other set. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Function Equiv
variable {E : Type} [Fintype E] {Q : ℕ}

theorem sparse_power (g : Perm E) (Δ : Set E) (Γ : Finset E)
    (nonempty : 0 < Γ.card) (high : Fintype.card E ^ 4 < Q)
    (witness : ∀ t : ℕ, (∀ x ∈ Δ, (g^t) x = x) → Q ∣ t) :
    ∃ t : ℕ, (∃ x ∈ Δ, (g^t) x ≠ x) ∧
      4 * (Γ.filter fun x => (g^t) x ≠ x).card < Γ.card := by
  obtain ⟨t,_,miss,small⟩ := sparse_multiple (minimalPeriod g) (Frame.min_pos g)
    (fun _ _ => minimalPeriod_le_card) nonempty high
  refine ⟨t,?_,lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_card ?_)) small⟩
  · by_contra! h
    exact miss (witness t h)
  intro x hx
  obtain ⟨inG,moved⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inG,fun dvd => moved (isPeriodicPt_iff_minimalPeriod_dvd.mpr dvd)⟩

end
end DFA.DiameterProof

/-! A large order in an alternating group using two copies of each cycle
length through a short threshold. The central binomial coefficient
divides the order, so a prime distribution estimate is unnecessary. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv Perm
variable {E : Type} [Fintype E] [DecidableEq E] {t n : ℕ}

lemma big_binomial (h : 4≤t) : 2^t < t.centralBinom := by
  have l := Nat.four_pow_lt_mul_centralBinom t h
  rw [show 4=2*2 from rfl,mul_pow] at l
  by_contra! bad
  exact (not_le.mpr l) (Nat.mul_le_mul Nat.lt_two_pow_self.le bad)

theorem large_order (ht : 4≤t) (space : 2*((2*t+1)*(2*t)) ≤ Fintype.card E) :
    ∃ g : alternatingGroup E, 2^t < orderOf g.val := by
  let S := (range (2*t+1)).filter (fun i => 2 ≤ i)
  have bound : S.val.sum ≤ (2*t+1)*(2*t) := by
    rw [sum_val]
    change (∑ i ∈ S, i) ≤ _
    have size : S.card ≤ 2*t+1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    apply le_trans _ (Nat.mul_le_mul_right (2*t) size)
    rw [← smul_eq_mul,←sum_const]
    exact sum_le_sum (fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))
  obtain ⟨g,eq⟩ := (exists_with_cycleType_iff E (m:=S.val+S.val)).mpr
    (show _ ∧ _ by
      constructor
      · rw [Multiset.sum_add]; omega
      intro a ha
      have hm : a ∈ S := (Multiset.mem_add.mp ha).elim id id
      exact (mem_filter.mp hm).2)
  have even : g ∈ alternatingGroup E := by
    rw [mem_alternatingGroup,sign_of_cycleType,eq,Multiset.sum_add,Multiset.card_add,
      show S.val.sum+S.val.sum+(S.val.card+S.val.card) =
        2*(S.val.sum+S.val.card) by omega,pow_mul]
    norm_num
  refine ⟨⟨g,even⟩,(big_binomial ht).trans_le (Nat.le_of_dvd (orderOf_pos g) ?_)⟩
  rw [←lcm_cycleType,eq,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k prime dvd
  by_cases z : k=0
  · rw [z,pow_zero]; exact one_dvd _
  have up : p^k ≤ 2*t := by
    have ex := (prime.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp dvd
    apply (Nat.pow_le_pow_right prime.pos ex).trans
    exact Nat.pow_factorization_choose_le (by omega)
  have lo : 2≤p^k := prime.two_le.trans (Nat.le_self_pow z _)
  have mem : p^k ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le up),lo⟩
  exact Multiset.dvd_lcm (Multiset.mem_add.mpr (.inl mem))

theorem order_for_descent (n : ℕ)
    (enough : 144*(Nat.log 2 n+1)^2 ≤ Fintype.card E) :
    ∃ g : alternatingGroup E, n^4 < orderOf g.val := by
  let L := Nat.log 2 n+1
  have hl : 1≤L := Nat.succ_pos _
  have space : 2*((2*(4*L)+1)*(2*(4*L))) ≤ Fintype.card E := by
    apply le_trans _ enough
    change 2*((2*(4*L)+1)*(2*(4*L))) ≤ 144*L^2
    nlinarith
  obtain ⟨g,h⟩ := large_order (by omega : 4≤4*L) space
  have high : n<2^L := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.mul_comm 4 L,pow_mul] at h
  exact ⟨g,(Nat.pow_le_pow_left high.le _).trans_lt h⟩

end
end DFA.DiameterProof

/-! The small-support power used for descent. This is a variant of the
step in Helfgott and Seress, Lemma 3.19. The degrees outside the
alternating orbit may have arbitrary prime power divisors. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv
variable {E : Type} [Fintype E] {Δ : Set E} [Fintype Δ]

theorem sparse_descent (B : Set (Perm E)) (Γ : Finset E)
    (nonempty : 0 < Γ.card)
    (enough : 144*(Nat.log 2 (Fintype.card E)+1)^2 ≤ Fintype.card Δ)
    (lift : ∀ f : alternatingGroup Δ, ∃ g ∈ B, ∀ x : Δ, g x = (f.val x).val) :
    ∃ g ∈ Subgroup.closure B, (∃ x ∈ Δ, g x ≠ x) ∧
      4 * (Γ.filter fun x => g x ≠ x).card < Γ.card := by
  obtain ⟨f,ord⟩ := order_for_descent _ enough
  obtain ⟨g,hg,ag⟩ := lift f
  have power (k : ℕ) (x : Δ) : (g^k) x = ((f.val^k) x).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,ag]
  have witness (t : ℕ) (fix : ∀ x ∈ Δ, (g^t) x = x) : orderOf f.val ∣ t := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    ext x
    exact (power t x).symm.trans (fix x x.property)
  obtain ⟨t,moves,sparse⟩ := sparse_power g Δ Γ nonempty ord witness
  exact ⟨g^t,(Subgroup.closure B).pow_mem (Subgroup.subset_closure hg) t,moves,sparse⟩

end
end DFA.DiameterProof
