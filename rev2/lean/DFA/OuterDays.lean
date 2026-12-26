import DFA.SectionIndex

/-!
# Clearing the outer action by its order

This version does not need solvability of the outer group. A bounded
order target can be reduced by at least t bits every two epochs. Use
the last small-index subgroup and then any simple quotient of it.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Descent Subgroup Assembly Phases Sampling

variable {P G T : Type} [Group P] [Group G] [Group T]
    {H : ℕ → Subgroup P} {r t b j n i : ℕ}

lemma sub_order [Finite G] {K : Subgroup G} (J : Subgroup K) :
    J.index*K.index*Nat.card J=Nat.card G := by
  rw [mul_comm J.index,mul_assoc,J.index_mul_card,K.index_mul_card]

lemma positive_kernel [Nontrivial T] (π : G →* T) (onto : Surjective π) :
    π.ker≠⊤ := by
  obtain ⟨a,h⟩ := exists_ne (1:T)
  obtain ⟨x,rfl⟩ := onto a
  exact fun top => h (MonoidHom.mem_ker.mp (top.ge (mem_top x)))

namespace Schedule
variable (C : Schedule r t H)
include C

theorem order [Fintype G] (room : b≤64*(r+1)) (size : Nat.card G≤2^b)
    (f : H j →* G) (sub : Below ⊤ f.range) : Gone H j (1+2*(b/t)) f := by
  induction b using Nat.strong_induction_on generalizing j G with
  | h b ih =>
    by_cases lo : Nat.card G≤deep t
    · exact C.extend (C.tiny lo f) (Nat.le_add_right _ _)
    have big : 2*t<b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((lt_of_not_ge lo).trans_le size)
    obtain ⟨B,_,small,last⟩ := last_small (⊥ : Subgroup G) C.pos
    haveI : Nontrivial B := by
      by_contra! h
      have one : Nat.card B ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp h)
      apply lo
      rw [← B.index_mul_card]
      exact ((Nat.mul_le_mul_left _ one).trans_eq (Nat.mul_one _)).trans (small.le.trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have first := C.coset_step B
      (small.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) f
    obtain ⟨S,_,_,_,π,sur⟩ := simple_quotient B le_rfl
    have cut : 2^t ≤ π.ker.index * B.index :=
      last _ (by intro x hx; exact (Subtype.ext (mem_bot.mp hx) : x=1) ▸ π.ker.one_mem)
        (positive_kernel π sur)
    have save : Nat.card π.ker≤2^(b-t) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
      rw [← pow_add,Nat.add_sub_of_le (by omega)]
      exact (Nat.mul_le_mul_right _ cut).trans ((sub_order _).trans_le size)
    have lim : Fintype.card S ≤ 2^(64*(r+1)) := by
      apply (Fintype.card_le_of_surjective _ sur).trans
      apply (Fintype.card_le_of_injective _ B.subtype_injective).trans
      rw [← Nat.card_eq_fintype_card]
      exact size.trans (Nat.pow_le_pow_right (by decide) room)
    have second : Lands H (j+1) 1 (C.land first) π.ker := by
      intro x hx
      exact MonoidHom.mem_ker.mpr
        (C.immediate lim _ _ ((C.sub sub first).project π sur) x hx)
    have last' := ih (b-t) (by have := C.pos; omega) (by omega)
      save (C.land second) (C.sub (C.sub sub first) second)
    apply C.extend (C.done first (C.done second last'))
    rw [Nat.div_eq_sub_div C.pos (show t≤b by omega)]
    omega

/-- The permutation cost and the outer-group cost are both charged in
epochs. The second argument to the inner comparison is a degree bound. -/
theorem automorphism [Fintype T] [IsSimpleGroup T] (out : OuterBound)
    (room : b≤64*(r+1)) (size : Fintype.card T ≤ 2^n) (tiny : 2*n≤2^b)
    (na : Nonabelian T) (listed : Listed r (level t i) T) (hi : level t i≤2*(r+1))
    (g : G →* MulAut T) (incl : MulAut.conj.range≤g.range)
    (f : H j →* G) (sub : Below ⊤ f.range) :
    Gone H j (1+2*(b/t)+2^i) (g.comp f) := by
  obtain ⟨O,_,_,bound,p,ker⟩ := out _ na n size
  let q := p.comp g
  have small : Nat.card q.range ≤ 2^b := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ q.range.subtype_injective).trans (bound.trans tiny)
  let d := 1+2*(b/t)
  have hit := C.order room small (q.rangeRestrict.comp f)
    (sub.project _ q.rangeRestrict_surjective)
  have inner (x : H (j+d)) : g (C.after f d x)∈MulAut.conj.range := by
    have h := hit (Subgroup.inclusion (C.dec (Nat.le_add_right j d)) x) x.property
    exact ker (MonoidHom.mem_ker.mpr (congrArg Subtype.val h))
  obtain ⟨v,s,eq⟩ := pull_inside (C.image sub d) g MulAut.conj
    (faithful_conjugation na) incl inner
  have yes := C.visit hi listed _ v s
  apply C.join
  intro x hx
  change g (C.after f d x)=1
  rw [← eq x,yes x hx,map_one]

end Schedule
end
end DFA.Revision
