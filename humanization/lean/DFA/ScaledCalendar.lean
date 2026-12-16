import DFA.PrimitiveCheck
import DFA.SharpThree

/-!
# Comparison on a larger set of points
-/

/-! The action degree can be smaller than the degree used in the
word construction. Extend each pair of permutations by fixed points,
then restrict the initial group of differences to the original set. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv NormalWords Descent Assembly
variable {n r s a : ℕ} {G : Type} [Group G]

lemma vanish_embedded (data : DegreeBound 16) (out : OuterBound) (big : 64≤r)
    {H : ℕ → Subgroup G} (C : StrongCalendar (16*r) H)
    (f : H 0 →* Sym (2^r)) (inj : Injective f) :
    H (256*(16*r))=⊥ := by
  have up : 2^r ≤ 2^(16*r) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have done := actions data (by decide) le_rfl out C (by omega) up
    (by rw [Nat.log_pow (by decide : 1<2)]) 0 f
  apply bot_unique
  intro x hx
  have a : x ∈ H 0 := C.dec (Nat.zero_le _) hx
  have le : 0 + longTime 15 (2^r) ≤ 256*(16*r) := by
    rw [longTime,timeFor,Nat.log_pow (by decide : 1<2)]; omega
  have e : (⟨x,a⟩ : H 0)=1 := inj ((done ⟨x,a⟩ (C.dec le hx)).trans (map_one f).symm)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val e)

lemma diff_range (D : State r) (z : Input n) (p : Sym n →* G) :
    D.diff (p ∘ z) ≤ p.range := by
  apply (diff_group _ _).trans
  apply (group_words _ D.block).trans
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨z x,rfl⟩

lemma scaled_agreement (data : DegreeBound 16) (out : OuterBound) (big : 64≤r)
    {W : ℕ → State (16*r)}
    (play : ∀ u : Assembly.Tests (16*r), StrongCalendar (16*r) (fun t => (W t).diff u))
    (z : Input (2^r)) :
    let D := W (256*(16*r))
    val z (D.block D.x) = val z (D.block D.y) := by
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α:=Fin (2^r)) (β:=Fin (points (16*r))) (by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  let e := Equiv.ofInjective i i.injective
  let p := Perm.extendDomainHom e
  let v := MonoidHom.ofInjective (f:=p) (Perm.extendDomainHom_injective e)
  let f := v.symm.toMonoidHom.comp (Subgroup.inclusion (diff_range (W 0) z p))
  have h := vanish_embedded data out big (play (p ∘ z)) f
    (v.symm.injective.comp (Subgroup.inclusion_injective _))
  let D := W (256*(16*r))
  apply Perm.extendDomainHom_injective e
  rw [functorial,functorial]
  exact (identical h D.y).symm

lemma scaled_cost (r : ℕ) :
    DFA.scale 4 (16*r) ≤ (16^4*6)*DFA.scale 4 r := by
  have small : 16*r+1≤16*(r+1) := by omega
  have le := small.trans (Nat.mul_le_mul_left 16
    (Nat.lt_pow_succ_log_self (by decide : 1<2) (r+1)).le)
  rw [show 16=2^4 by decide,←pow_add] at le
  have l : Nat.log 2 (16*r+1) ≤ 4+(Nat.log 2 (r+1)+1) := by
    apply le_trans (Nat.log_mono_right (by simpa using le :
      16*r+1 ≤ 2^(4+(Nat.log 2 (r+1)+1))))
    rw [Nat.log_pow (by decide : 1<2)]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left small 4)
    (show Nat.log 2 (16*r+1)+1 ≤ 6*(Nat.log 2 (r+1)+1) by omega)).trans
  unfold DFA.scale
  exact le_of_eq (by ring)

theorem scaled_input (data : DegreeBound 16) (out : OuterBound) (diam : DiameterBound a) :
    SharpInput 4 := by
  refine ⟨512*directFee a*(16^4*6),64,?_⟩
  intro r big
  obtain ⟨W,price,play⟩ := direct_calendar out diam (16*r)
  let D := W (256*(16*r))
  have witness : AtLength (PermutationLaw (2^r)) (D.block D.x).length :=
    ⟨D.block D.x,D.block D.y,D.inj.ne D.ne,rfl,D.same D.y,
      from_fixed _ _ (scaled_agreement data out big play)⟩
  apply (Nat.find_min' (permutation_exists _) witness).trans
  apply (price _).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc (512*directFee a)]
  exact (direct_cost _ _).trans (Nat.mul_le_mul_left _ (scaled_cost _))

end
end DFA.Verification
