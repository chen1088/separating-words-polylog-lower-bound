import DFA.IndexRows
import DFA.PrimitiveOrders

/-!
# Costs of small and large components in a primitive group
-/

/-! The number of simple components with explicit constants. One
component expanding an orbit multiplies its size by at least five.
After reaching a transitive subgroup, all remaining components
together have order at most the degree. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Equiv Function Socle Finset Subgroup MulAction
open scoped Pointwise
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {s : Finset (Pieces U)}
  {a : Pieces U} {x : Fin n}

lemma component_size (data : ActionData) (red : Reduced U) (a : Pieces U) :
    32 ≤ Nat.card a.val := by
  haveI : IsSimpleGroup a.val := a.property.simple
  obtain ⟨g,h,ne⟩ := a.property.nonabelian red
  exact (data a.val ⟨g,h,fun eq => ne eq⟩).1

lemma five (data : ActionData) (red : Reduced U) {a : Pieces U} {K : Subgroup a.val}
    (proper : K ≠ ⊤) : 5 ≤ K.index := by
  haveI : IsSimpleGroup a.val := a.property.simple
  by_contra! bad
  exact (by decide : ¬ (32:ℕ) ≤ (4:ℕ).factorial) ((component_size data red a).trans
    ((simple_index proper).trans (Nat.factorial_le (by omega))))

lemma direct_size (red : Reduced U) (fresh : a∉s) :
    Nat.card a.val * Nat.card (generated s) ≤ Nat.card (generated (insert a s)) := by
  rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert,←Nat.card_prod]
  let f : a.val × generated s → ↥(a.val ⊔ generated s) :=
    fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem_sup p.1.property p.2.property⟩
  apply Nat.card_le_card_of_injective f
  rintro ⟨g,h⟩ ⟨k,l⟩ eq
  have e : g.val*h.val=k.val*l.val := congrArg Subtype.val eq
  haveI : IsSimpleGroup a.val := a.property.simple
  have same : g=k := by
    apply Phases.faithful_conjugation (a.property.nonabelian red)
    apply MulEquiv.ext
    intro t
    have aux (u : a.val) (v : generated s) :
        MulAut.conj (u.val*v.val) t.val = (MulAut.conj u t).val := by
      have c := mem_centralizer_iff.mp (factors_commute fresh t.property) _ v.property
      rw [map_mul,MulAut.mul_apply,MulAut.conj_apply v.val, c,mul_inv_cancel_right]
      rfl
    exact Subtype.ext ((aux g h).symm.trans ((congrArg (fun z => MulAut.conj z t.val) e).trans (aux k l)))
  subst k
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))

lemma many_components (data : ActionData) (red : Reduced U) (s : Finset (Pieces U)) :
    32^s.card ≤ Nat.card (generated s) := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty,pow_zero]; exact Nat.card_pos
  | @insert a s h ih =>
    rw [card_insert_of_not_mem h,pow_succ']
    exact (Nat.mul_le_mul (component_size data red a) ih).trans (direct_size red h)

lemma enlarges (fresh : a∉s)
    (gain : 2*volume (generated s) x ≤ volume (generated (insert a s)) x) :
    returning (factors_commute fresh) x ≠ ⊤ := by
  intro eq
  have keep : generated (insert a s) ≤ stabilizer U (orbit (generated s) x) := by
    rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert]
    exact sup_le (stays _ x eq) (home _ x)
  have incl : orbit (generated (insert a s)) x ⊆ orbit (generated s) x := by
    rintro z ⟨g,rfl⟩
    exact (mem_stabilizer_set.mp (keep g.property) x).mpr (mem_orbit_self x)
  have le : volume (generated (insert a s)) x ≤ volume (generated s) x :=
    Nat.card_le_card_of_injective (Set.inclusion incl) (Set.inclusion_injective incl)
  have pos := volume_pos (generated s) x
  omega

lemma selected (data : ActionData) (red : Reduced U)
    (tr : transitive (generated (univ : Finset (Pieces U)))) (x : Fin n) :
    ∃ s : Finset (Pieces U), 5^s.card ≤ n ∧ transitive (generated s) := by
  let S := univ.filter fun s : Finset (Pieces U) => 5^s.card ≤ volume (generated s) x
  have init : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [card_empty,pow_zero];exact volume_pos _ _⟩
  obtain ⟨s,hs,maximal⟩ := S.exists_max_image Finset.card ⟨_,init⟩
  have cost := (mem_filter.mp hs).2
  refine ⟨s,cost.trans (volume_bound _ _),?_⟩
  rcases expand_or_stop tr x s with ok|⟨a,fresh,gain⟩
  · exact ok
  have ext : insert a s ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [card_insert_of_not_mem fresh,pow_succ',
      show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert]
    exact (Nat.mul_le_mul (five data red (enlarges fresh gain)) cost).trans (volume_growth _ _)
  have := maximal (insert a s) ext
  rw [card_insert_of_not_mem fresh] at this
  omega

theorem count_pieces (data : ActionData) (red : Reduced U)
    (tr : transitive (generated (univ : Finset (Pieces U)))) (x : Fin n) :
    Fintype.card (Pieces U) ≤ (4*Nat.log 2 n+3)/9 + Nat.log 2 n/5 := by
  obtain ⟨s,p,tr'⟩ := selected data red tr x
  have q := (many_components data red sᶜ).trans (centralizer_bound tr' x (outside_commutes s))
  have u : 2^(9*s.card) ≤ n^4 := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^9≤5^4) _).trans
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left p 4
  have z := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have v := u.trans_lt (Nat.pow_lt_pow_left z (by decide : (4:ℕ)≠0))
  rw [←pow_mul] at v
  change (2^5)^_ ≤ n at q
  rw [←pow_mul] at q
  have k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (q.trans_lt z)
  have h := s.card_le_univ
  rw [card_compl] at l
  omega

end
end DFA.Verification.Primitive

/-! Arithmetic when all simple components have order at most
the permutation degree. -/
namespace DFA.Verification.Primitive
noncomputable section
variable {n s l : ℕ}

lemma quartic_bound (lo : 16≤l) : (l^2)^2 ≤ 2^l := by
  induction l,lo using Nat.le_induction with
  | base => decide
  | succ l ge ih =>
    have small : 3*(l+1)^2≤4*l^2 := by nlinarith
    have sq := Nat.pow_le_pow_left small 2
    rw [mul_pow,mul_pow] at sq
    rw [pow_succ 2 l]
    omega

def lim (l : ℕ) := (4*l+3)/9 + l/5

lemma low_degrees (lo : 6≤l) (hi : l<16) :
    (lim l).factorial*l^(lim l) < (2^l)^(l+1-lim l) := by
  interval_cases l <;> decide

theorem small_total (big : 64<n) (qty : s ≤ lim (Nat.log 2 n)) :
    s.factorial*(Nat.log 2 n*n)^s < n^(1+Nat.log 2 n) := by
  let l := Nat.log 2 n
  have le : 2^l ≤ n := Nat.pow_log_le_self 2 (by omega)
  have lo : 6 ≤ l := (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp
    (show 2^6 ≤ n by omega)
  have sz : s ≤ lim l := qty
  have few : 3*lim l < 2*(l+1) := by unfold lim; omega
  have fewer : 3*s < 2*(l+1) := by omega
  have p : 0<n := by omega
  have last : s.factorial*l^s < n^(l+1-s) := by
    by_cases small : l<16
    · exact ((Nat.mul_le_mul (Nat.factorial_le sz)
        (Nat.pow_le_pow_right (by omega) sz)).trans_lt (low_degrees lo small)).trans_le
        ((Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right p (by omega)))
    have sub : s.factorial*l^s ≤ (l^2)^s := by
      have f : s.factorial≤l^s := (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left (by omega) s)
      rw [pow_two,mul_pow]
      exact Nat.mul_le_mul_right _ f
    have u : (s.factorial*l^s)^2 ≤ n^s := by
      apply (Nat.pow_le_pow_left sub 2).trans
      rw [←pow_mul,Nat.mul_comm s 2,pow_mul]
      exact Nat.pow_le_pow_left ((quartic_bound (by omega)).trans le) _
    have lt : (s.factorial*l^s)^2 < (n^(l+1-s))^2 := by
      rw [←pow_mul n]
      exact u.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    exact lt_of_not_ge (fun h => not_le_of_gt lt (Nat.pow_le_pow_left h 2))
  change s.factorial*(l*n)^s < n^(1+l)
  rw [mul_pow,←Nat.mul_assoc]
  apply (Nat.mul_lt_mul_of_pos_right last (Nat.pow_pos p)).trans_eq
  rw [←pow_add,show l+1-s+s=1+l by omega]

end
end DFA.Verification.Primitive

/-! Bound the order of the whole group when each component
has order at most the degree. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Equiv Socle Finset
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}

lemma group_size (red : Reduced U) : Nat.card U ≤
    (Fintype.card (Pieces U)).factorial * ∏ a : Pieces U, Nat.card (MulAut a.val) :=
  (top_and_kernel (arrange U)).trans (Nat.mul_le_mul_left _ (DiameterProof.kernel_size U red))

theorem tiny_case (data : ActionData) (big : 64<n) (red : Reduced U)
    (tr : transitive (generated (univ : Finset (Pieces U)))) (x : Fin n)
    (tiny : ∀ a : Pieces U, Nat.card a.val ≤ n) :
    Fintype.card U < n^(1+Nat.log 2 n) := by
  rw [←Nat.card_eq_fintype_card]
  apply (group_size red).trans_lt
  apply lt_of_le_of_lt _ (small_total big (count_pieces data red tr x))
  apply Nat.mul_le_mul_left
  rw [←card_univ,←prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro a _
  haveI : IsSimpleGroup a.val := a.property.simple
  obtain ⟨g,h,ne⟩ := a.property.nonabelian red
  have b := data.tables.kohl a.val ⟨g,h,fun eq => ne eq⟩
  rw [←Nat.card_eq_fintype_card] at b
  have le : (Reference.inner a.val).index ≤ Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp (b.le.trans (tiny a))
  have cnt : Nat.card (Reference.inner a.val) ≤ Nat.card a.val :=
    Nat.card_le_card_of_surjective _ (MulAut.conj (G:=a.val)).rangeRestrict_surjective
  rw [← (Reference.inner a.val).index_mul_card]
  exact Nat.mul_le_mul le (cnt.trans (tiny a))

end
end DFA.Verification.Primitive

/-! Summing the exact costs of a transitive family of isomorphic
components, including the factorial for permuting them. -/
namespace DFA.Verification.Primitive
noncomputable section
variable {i s n A : ℕ}

lemma factorial_absorbed (many : 1≤s) (five : 5 ≤ i) :
    s.factorial ≤ i^((s-1)*s) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  have p : t+1 ≤ i^t := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) t)
  rw [Nat.succ_sub_one,pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left p _)

lemma powers (many : 1≤s) (five : 5 ≤ i) (budget : i^s ≤ n) :
    Nat.log 2 i + 2*(s-1) ≤ Nat.log 2 n := by
  have pos : 0<n := (Nat.pow_pos (by omega : 0< i)).trans_le budget
  apply (Nat.pow_le_iff_le_log (by decide) pos.ne').mp
  rw [pow_add,pow_mul]
  have h : (2:ℕ)^2 ≤ i := by omega
  apply (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega : i≠0))
    (Nat.pow_le_pow_left h (s-1))).trans
  rwa [←pow_succ',Nat.sub_add_cancel many]

lemma aggregate (_many : 1≤s) (five : 5 ≤ i) (budget : i^s ≤ n)
    (a b : ℕ) (cost : a+b≤1+Nat.log 2 n) :
    i^(a*s)*(i^b)^s ≤ n^(1+Nat.log 2 n) := by
  rw [←pow_mul,←pow_add,←Nat.add_mul,mul_comm (a+b),pow_mul]
  exact (Nat.pow_le_pow_left budget _).trans (Nat.pow_le_pow_right
    ((Nat.pow_pos (by omega : 0< i)).trans_le budget) cost)

lemma factorial_extra (many : 4≤s) (five : 5 ≤ i) :
    s.factorial*2^s < i^((s-1)*s) := by
  have p : s*2 < i^(s-1) := by
    induction s,many using Nat.le_induction with
    | base => exact lt_of_lt_of_le (by decide : 4*2 < 5^(4-1)) (Nat.pow_le_pow_left five _)
    | succ a ge ih =>
      rw [show a+1-1=a-1+1 by omega,pow_succ]
      nlinarith
  apply (Nat.mul_le_mul_right _ (Nat.factorial_le_pow s)).trans_lt
  rw [←mul_pow,pow_mul]
  exact Nat.pow_lt_pow_left p (by omega)

theorem many_total (big : 64<n) (many : 1≤s) (five : 5 ≤ i)
    (budget : i^s ≤ n) (order : Within A i) :
    s.factorial * A^s < n^(1+Nat.log 2 n) := by
  have l := powers many five budget
  have d : 6 ≤ Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp (show 2^6≤n by omega)
  rcases order with low|low
  · apply lt_of_lt_of_le _ (aggregate many five budget (s-1) (Nat.log 2 i+1) (by omega))
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left low (by omega))
      (Nat.factorial_pos _)).trans_le (Nat.mul_le_mul_right _ (factorial_absorbed many five))
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low s)).trans_lt
  rw [mul_pow,←Nat.mul_assoc]
  by_cases small : s≤3
  · have less : s.factorial*2^s < n := by
      have le : s.factorial*2^s ≤ (3:ℕ).factorial*2^3 :=
        Nat.mul_le_mul (Nat.factorial_le small) (Nat.pow_le_pow_right (by decide) small)
      exact le.trans_lt ((by decide : (3:ℕ).factorial*2^3 < 64).trans big)
    rw [←pow_mul,Nat.mul_comm 6 s,pow_mul]
    apply (Nat.mul_lt_mul_of_pos_right less (Nat.pow_pos (Nat.pow_pos (by omega : 0< i)))).trans_le
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left budget 6).trans (Nat.pow_le_pow_right (by omega) d))
  have z : 2 ≤ Nat.log 2 i :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : i≠0)).mp (show 2^2 ≤ i by omega)
  apply lt_of_lt_of_le _ (aggregate many five budget (s-1) 6 (by omega))
  exact Nat.mul_lt_mul_of_pos_right (factorial_extra (by omega) five)
    (Nat.pow_pos (Nat.pow_pos (by omega : 0< i)))

end
end DFA.Verification.Primitive

/-! In the large case the components are conjugate. Choose a least
orbit growth index and use it to bound the order, unless the
automorphism group of this component is too large for that index. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Equiv Socle Finset Subgroup MulAction
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}

lemma compare_aut {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : Nat.card (MulAut H) ≤ Nat.card (MulAut G) := by
  let f : MulAut H → MulAut G := fun v => (e.trans v).trans e.symm
  apply Nat.card_le_card_of_injective f
  intro v w eq
  apply MulEquiv.ext
  intro h
  obtain ⟨g,rfl⟩ := e.surjective h
  exact e.symm.injective (DFunLike.congr_fun eq g)

lemma least_return (tr : transitive (generated (univ : Finset (Pieces U))))
    (x : Fin n) (huge : ∀ b : Pieces U, n<Nat.card b.val) (a : Pieces U) :
    ∃ (b : Pieces U) (s : Finset (Pieces U)) (fresh : b∉s),
      returning (factors_commute fresh) x ≠ ⊤ ∧
      (returning (factors_commute fresh) x).index ^ Fintype.card (Pieces U) ≤ n := by
  let P := fun i => ∃ (b : Pieces U) (s : Finset (Pieces U)) (fresh : b∉s),
    (returning (factors_commute fresh) x).index = i
  have ex : ∃ i, P i := ⟨_,a,∅,by simp,rfl⟩
  let i := Nat.find ex
  have step (s : Finset (Pieces U)) : i^s.card ≤ volume (generated s) x := by
    induction s using Finset.induction_on with
    | empty => rw [card_empty,pow_zero]; exact volume_pos _ _
    | @insert b s fresh ih =>
      have le : i ≤ (returning (factors_commute fresh) x).index :=
        Nat.find_min' ex ⟨b,s,fresh,rfl⟩
      rw [card_insert_of_not_mem fresh,pow_succ',
        show generated (insert b s)=b.val ⊔ generated s from Finset.sup_insert]
      exact (Nat.mul_le_mul le ih).trans (volume_growth _ _)
  obtain ⟨b,s,fresh,eq⟩ := Nat.find_spec ex
  refine ⟨b,s,fresh,fun h => (not_le.mpr (huge b)) (return_small tr fresh x h),?_⟩
  rw [eq,← card_univ]
  exact (step _).trans (volume_bound _ _)

theorem large_order (big : 64<n) (prim : IsPreprimitive U (Fin n)) (red : Reduced U)
    (x : Fin n) (huge : n<Nat.card a.val) {i : ℕ} (lo : 5 ≤ i)
    (budget : i^Fintype.card (Pieces U) ≤ n) (cost : Within (Nat.card (MulAut a.val)) i) :
    Fintype.card U < n^(1+Nat.log 2 n) := by
  have many : 1≤Fintype.card (Pieces U) := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [←Nat.card_eq_fintype_card]
  apply (group_size red).trans_lt
  apply lt_of_le_of_lt _ (many_total big many lo budget cost)
  apply Nat.mul_le_mul_left
  rw [←card_univ,←prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro b _
  exact compare_aut (Classical.choice (conjugate_pieces prim red x huge b))

end
end DFA.Verification.Primitive
