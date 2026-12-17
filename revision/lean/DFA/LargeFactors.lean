import DFA.ComponentOrbits

/-!
# Alternating factors and their automorphism actions
-/

/-! A component of order larger than the permutation degree has no
room for another minimal normal subgroup. All components are then
conjugate, and each one increases the orbit by at least its least index. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
variable {n m : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}

theorem conjugate_factor (prim : IsPreprimitive U (Fin n)) (red : Reduced U)
    (x : Fin n) (huge : n<Nat.card a.val) (b : Pieces U) :
    ∃ g : U, Socle.move g a.val=b.val := by
  obtain ⟨N,h,p⟩ := a.property
  obtain ⟨K,k,t⟩ := b.property
  have eq : K=N := by
    by_contra ne
    exact (not_le.mpr huge) (centralizer_bound (normal_transitive prim k.normal k.ne)
      x (p.sub.trans (h.comm k (Ne.symm ne))))
  subst K
  by_contra found
  have c : N≤centralizer (b.val : Set U) := by
    apply h.span p
    intro g
    exact (h.moved p g).comm t (fun e => found ⟨g,e⟩)
  obtain ⟨u,v,ne⟩ := b.property.nonabelian red
  exact (ne (Subtype.ext (mem_centralizer_iff.mp (c (t.sub v.property)) _ u.property))).elim

theorem conjugate_pieces (prim : IsPreprimitive U (Fin n)) (red : Reduced U)
    (x : Fin n) (huge : n<Nat.card a.val) (b : Pieces U) :
    Nonempty (a.val ≃* b.val) := by
  obtain ⟨g,e⟩ := conjugate_factor prim red x huge b
  exact ⟨((MulAut.conj g).subgroupMap a.val).trans (MulEquiv.subgroupCongr e)⟩

theorem faithful_cosets {G : Type} [Group G] [IsSimpleGroup G] {K : Subgroup G} (proper : K≠⊤) :
    Injective (toPermHom G (G ⧸ K)) := by
  let f := MulAction.toPermHom G (G ⧸ K)
  have inj : Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker).resolve_right
    intro eq
    apply proper
    apply top_unique
    intro g _
    have h : f g = 1 := MonoidHom.mem_ker.mp (eq.ge (mem_top g))
    have cos : (QuotientGroup.mk (g*1) : G ⧸ K)=QuotientGroup.mk 1 :=
      Equiv.congr_fun h (QuotientGroup.mk 1)
    have z := QuotientGroup.eq.mp cos.symm
    simpa using z
  exact inj

theorem simple_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {K : Subgroup G} (proper : K ≠ ⊤) :
    Nat.card G ≤ K.index.factorial := by
  rw [Subgroup.index_eq_card,← Nat.card_perm]
  exact Nat.card_le_card_of_injective _ (faithful_cosets proper)

lemma alternating_size (lo : 9≤m) :
    2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have e := (alternatingGroup (Fin m)).index_mul_card
  rwa [alternatingGroup.index_eq_two,Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin m),
    Fintype.card_fin] at e

lemma alternating_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (lo : 9≤m) (iso : G ≃* alternatingGroup (Fin m)) {K : Subgroup G}
    (proper : K ≠ ⊤) : m ≤ K.index := by
  have size := simple_index proper
  rw [Nat.card_congr iso.toEquiv] at size
  by_contra! lt
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have step := size.trans (Nat.factorial_le (show K.index≤t by omega))
  have eq := alternating_size lo
  rw [Nat.factorial_succ] at eq
  have : 2*t.factorial < (t+1)*t.factorial :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  omega

lemma alternating_fits (lo : 9≤m)
    (iso : a.val ≃* alternatingGroup (Fin m)) (le : n≤m) :
    alternatingGroup (Fin n) ≤ U := by
  apply Perm.alternatingGroup_le_of_index_le_two
  have eq := U.index_mul_card
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin] at eq
  have c := Nat.card_le_card_of_injective _ a.val.subtype_injective
  rw [Nat.card_congr iso.toEquiv] at c
  have e := (Nat.factorial_le le).trans (alternating_size lo).ge
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=U))
  exact eq.le.trans (e.trans (Nat.mul_le_mul_left _ c))

end
end DFA.Verification

/-! The automorphism action for a large alternating factor is itself a
permutation action on its natural number of letters. -/
namespace DFA.Verification
noncomputable section
open Classical Equiv Function
variable {m : ℕ} {G : Type} [Group G]

lemma implementation_unique (lo : 9≤m) {p q : Perm (Fin m)}
    (h : ∀ g : alternatingGroup (Fin m), p*g.val*p⁻¹=q*g.val*q⁻¹) : p=q := by
  apply inv_mul_eq_one.mp
  by_contra ne
  obtain ⟨t,ht,no⟩ := Alt.noncentral ne (by rw [Fintype.card_fin]; omega)
  apply no
  have eq : q*t*q⁻¹=p*t*p⁻¹ := (h ⟨t,ht.mem_alternatingGroup⟩).symm
  change p⁻¹*q*t=t*(p⁻¹*q)
  calc
    _ = p⁻¹*(q*t*q⁻¹)*q := by simp only [mul_assoc,inv_mul_cancel,mul_one]
    _ = _ := by rw [eq]; simp only [←mul_assoc,inv_mul_cancel,one_mul]

theorem automorphism_extension (lo : 9≤m) (iso : G ≃* alternatingGroup (Fin m)) :
    ∃ f : MulAut G →* Perm (Fin m), Injective f ∧ ∀ g : G, f (MulAut.conj g) = (iso g).val := by
  have size : 9 ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  let transfer := fun e : MulAut G => (iso.symm.trans e).trans iso
  choose p hp using fun e : MulAut G => Recognition.implementation size (transfer e)
  have key (e : MulAut G) (g : G) : (iso (e g)).val=p e*(iso g).val*(p e)⁻¹ := by
    simpa only [transfer,MulEquiv.trans_apply,MulEquiv.symm_apply_apply] using hp e (iso g)
  have op (e d : MulAut G) : p (e*d) = p e * p d := by
    apply implementation_unique lo
    intro y
    obtain ⟨g,rfl⟩ := iso.surjective y
    rw [←key,MulAut.mul_apply,key,key]
    simp only [mul_inv_rev,mul_assoc]
  refine ⟨MonoidHom.mk' p op,?_,?_⟩
  case refine_2 =>
    intro t
    apply implementation_unique lo
    intro y
    obtain ⟨g,rfl⟩ := iso.surjective y
    change p (MulAut.conj t) * (iso g).val * (p (MulAut.conj t))⁻¹ = _
    rw [←key,MulAut.conj_apply,map_mul,map_mul,map_inv]
    rfl
  intro e d eq
  change p e=p d at eq
  apply MulEquiv.ext
  intro g
  apply iso.injective
  apply Subtype.ext
  rw [key,key,eq]

theorem automorphism_action (lo : 9≤m) (iso : G ≃* alternatingGroup (Fin m)) :
    ∃ f : MulAut G →* Perm (Fin m), Injective f := by
  obtain ⟨f,h,_⟩ := automorphism_extension lo iso
  exact ⟨f,h⟩

end
end DFA.Verification

/-! The large alternating case in the degree induction.  Even if its
primitive action has not been identified, the componentwise action
detects the kernel in a sufficiently small degree. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Socle Descent
variable {n m : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}

theorem product_orbit (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) (lo : 9≤m) (huge : ∀ b : Pieces U, n<Nat.card b.val)
    (iso : ∀ b : Pieces U, b.val ≃* alternatingGroup (Fin m)) :
    m^Fintype.card (Pieces U) ≤ n := by
  have step (s : Finset (Pieces U)) : m^s.card ≤ volume (generated s) x := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.card_empty,pow_zero]; exact volume_pos _ _
    | @insert b s fresh ih =>
      haveI : IsSimpleGroup b.val := b.property.simple
      have proper : returning (factors_commute fresh) x ≠ ⊤ :=
        fun eq => (not_le.mpr (huge b)) (return_small tr fresh x eq)
      rw [Finset.card_insert_of_not_mem fresh,pow_succ',
        show generated (insert b s)=b.val ⊔ generated s from Finset.sup_insert]
      exact (Nat.mul_le_mul (alternating_index lo (iso b) proper) ih).trans (volume_growth _ _)
  simpa using (step Finset.univ).trans (volume_bound _ _)

lemma times_le_power (hm : 2≤m) (s : ℕ) : s*m ≤ m^s := by
  cases s with
  | zero => simp
  | succ s =>
    have enough : s+1 ≤ m^s :=
      (Nat.lt_two_pow_self (n:=s)).trans_le (Nat.pow_le_pow_left hm s)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ enough

theorem large_alternating (prim : MulAction.IsPreprimitive U (Fin n))
    (tr : transitive (generated (Finset.univ : Finset (Pieces U)))) (red : Reduced U)
    (x : Fin n) (huge : n<Nat.card a.val) (lo : 9≤m)
    (iso : a.val ≃* alternatingGroup (Fin m)) :
    alternatingGroup (Fin n) ≤ U ∨ Reduces U n := by
  by_cases h : n≤m
  · exact Or.inl (alternating_fits lo iso h)
  right
  let e := fun b : Pieces U => Classical.choice (conjugate_pieces prim red x huge b)
  let f := fun b => (e b).symm.trans iso
  have many (b : Pieces U) : n<Nat.card b.val := by
    rwa [←Nat.card_congr (e b).toEquiv]
  have price := (times_le_power (by omega : 2≤m) _).trans (product_orbit tr x lo many f)
  let s := Fintype.card (Pieces U)
  have pos : 0<s := Fintype.card_pos_iff.mpr ⟨a⟩
  have small : s<n :=
    (show s<s*m by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<m) pos).trans_le price
  refine ⟨s,m,small,by omega,pos,by omega,price,arrange U,?_⟩
  intro z ne
  have miss : ∃ b : Pieces U, onPiece b z≠1 := by
    by_contra! no
    exact ne (jointly_faithful red z no)
  obtain ⟨b,hb⟩ := miss
  obtain ⟨u,inj⟩ := automorphism_action lo (f b)
  refine ⟨m,le_rfl,u.comp (onPiece b),?_⟩
  exact fun eq => hb (inj (eq.trans (map_one u).symm))

end
end DFA.Verification
