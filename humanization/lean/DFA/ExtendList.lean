import DFA.LayerDescent
import DFA.LayerCreation
import DFA.TripleComponents

/-!
# Iterating the splitting lemma with the original supply
-/

/-! Extend the list by points on the orbit until splitting must stop.
Remember a list one point shorter, to reserve an extra point. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l d m : ℕ} {A B Γ : Finset E} {D : Finset (↥A)}

lemma Admissible.maximal (h : Admissible S l A) (Γ : Finset E) :
    ∃ B C, A ⊆ B ∧ B ⊆ A ∪ Γ ∧ A ⊆ C ∧ Admissible S l C ∧ B.card ≤ C.card+1 ∧
      ∀ x∈Γ, ¬nextPoint S l B x := by
  let F := univ.filter fun B : Finset E => A ⊆ B ∧ B ⊆ A ∪ Γ ∧ Chain S l B ∧
    ∃ C, A ⊆ C ∧ Admissible S l C ∧ B.card ≤ C.card+1
  have start : A ∈ F := mem_filter.mpr ⟨mem_univ _,Subset.rfl,subset_union_left,h.1,
    A,Subset.rfl,h,Nat.le_succ _⟩
  obtain ⟨B,b,top⟩ := exists_max_image F card ⟨A,start⟩
  obtain ⟨ab,sub,c,C,ac,a,le⟩ := (mem_filter.mp b).2
  refine ⟨B,C,ab,sub,ac,a,le,?_⟩
  intro x hx more
  have m : insert x B ∈ F := mem_filter.mpr ⟨mem_univ _,
    ab.trans (subset_insert _ _),insert_subset (mem_union_right _ hx) sub,
    c.step more,B,ab,⟨c,x,more⟩,card_insert_le _ _⟩
  have u := top _ m
  rw [card_insert_of_not_mem more.1] at u
  omega

lemma new_point {x : E} (big : 2 ≤ Fintype.card E)
    (many : 9*Fintype.card E ≤ 10*(targets S l B x).card) : nextPoint S l B x := by
  refine ⟨?_,many⟩
  intro hx
  have one : targets S l B x ⊆ {x} := by
    intro y hy
    obtain ⟨g,_,fix,rfl⟩ := (mem_filter.mp hy).2
    exact mem_singleton.mpr (fix x hx)
  have := card_le_card one
  rw [card_singleton] at this
  omega

def added (Γ B : Finset E) := univ.filter fun x : ↥Γ => x.val ∈ B

lemma OrbitData.added_le (o : OrbitData A R Γ) (ab : A ⊆ B) :
    (added Γ B).card ≤ B.card-A.card := by
  let i := Function.Embedding.subtype (· ∈ Γ)
  have sub : (added Γ B).map i ⊆ B \ A := by
    intro x hx
    obtain ⟨y,b,rfl⟩ := mem_map.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp b).2,o.outside _ y.property⟩
  have n := card_le_card sub
  rwa [card_map,card_sdiff ab] at n

lemma OrbitData.lift_targets (o : OrbitData A R Γ) (h : Layer S l A D R)
    (sub : B ⊆ A ∪ Γ) (x : ↥Γ) (p : d*(3*layerCost (Fintype.card E) l) ≤ m) :
    (targets o.alphabet d (added Γ B) x).card ≤ (targets S m B x.val).card := by
  let i := Function.Embedding.subtype (· ∈ Γ)
  rw [←card_map i]
  apply card_le_card
  intro y hy
  obtain ⟨z,c,rfl⟩ := mem_map.mp hy
  obtain ⟨v,w,fix,e⟩ := (mem_filter.mp c).2
  obtain ⟨g,cost,base,a⟩ := o.lift_word h w
  subst v
  refine mem_filter.mpr ⟨mem_univ _,g.val,cost.weaken p,?_,?_⟩
  · intro b hb
    rcases mem_union.mp (sub hb) with old|inG
    · exact base _ old
    exact congrArg Subtype.val (fix ⟨b,inG⟩ (mem_filter.mpr ⟨mem_univ _,hb⟩))
  exact congrArg Subtype.val e

end
end DFA.DiameterProof

/-! The second use of the layer. If the orbit is large enough and
the action contains the alternating group, splitting gives a quantitative
extension bound in terms of the size of the fixed ball. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l m : ℕ} {A Γ : Finset E} {D : Finset (↥A)}

lemma fixed_le_alphabet (o : OrbitData A R Γ) (h : Layer S l A D R)
    (avoid : ¬Witness S (2*l)) :
    Fintype.card (fixedBall S l A) ≤ Fintype.card o.alphabet := by
  let W := fixedBall S l A
  have r (v : W) : v.val∈R := h.includeFixed v.val v.property.1 v.property.2
  let g (v : W) : Subgroup.closure R := ⟨v.val,Subgroup.subset_closure (r v)⟩
  have mem (v : W) : g v ∈ kernelSet R A :=
    show v.val ∈ kernelLetters R A from ⟨(Sampling.Cost.letter (r v)).weaken (by decide),v.property.2⟩
  let f (v : W) : o.alphabet := ⟨_,g v,mem v,rfl⟩
  apply Fintype.card_le_of_injective f
  intro u v e
  have eq : o.act (g u) = o.act (g v) := congrArg (fun p : o.alphabet => p.val) e
  have same : g u = g v := by
    apply o.identify avoid u.property.1 v.property.1
    rw [map_mul,map_inv,eq,mul_inv_cancel]
    simp
  exact Subtype.ext (congrArg (fun p : Subgroup.closure R => p.val) same)

theorem extend_list (a : Admissible S l A) (h : Layer S l A D R) (o : OrbitData A R Γ)
    (big : 200 ≤ Fintype.card E) (many : 19*Fintype.card E < 20*Γ.card)
    (rich : Rich o.alphabet) (avoid : ¬Witness S (2*l)) (le : l ≤ m)
    (p : splitLength Γ.card*(3*layerCost (Fintype.card E) l) ≤ m) :
    ∃ C, A ⊆ C ∧ Admissible S m C ∧
      Fintype.card (fixedBall S l A) ≤
        Fintype.card E^((C.card-A.card+1)*(300*(Nat.log 2 (Fintype.card E)+1))) := by
  obtain ⟨B,C,ab,sub,ac,v,length,maximal⟩ := (a.weaken le).maximal Γ
  have gap (x : ↥Γ) : 20*(targets o.alphabet (splitLength (Fintype.card (↥Γ)))
      (added Γ B) x).card ≤ 19*Fintype.card (↥Γ) := by
    rw [Fintype.card_coe]
    have t := o.lift_targets h sub x p
    by_contra! bad
    exact maximal _ x.property (new_point (by omega) (by omega))
  have r : 100 ≤ Fintype.card (↥Γ) := by rw [Fintype.card_coe]; omega
  have sz := splitting rich r gap
  rw [Fintype.card_coe] at sz
  refine ⟨C,ac,v,(fixed_le_alphabet o h avoid).trans (sz.trans ?_)⟩
  have n := card_le_univ Γ
  have y := o.added_le ab
  exact (Nat.pow_le_pow_left n _).trans (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right n)))))

end
end DFA.DiameterProof

/-! Passing to the stabilizer of d additional points loses at most n^d.
All differences in the same fiber fit at twice the initial radius. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {l m : ℕ} {A B : Finset E}

lemma surviving (ab : A ⊆ B) (le : 2*l ≤ m) :
    Fintype.card (fixedBall S l A) ≤
      Fintype.card E^(B.card-A.card)*Fintype.card (fixedBall S m B) := by
  let W := fixedBall S l A
  let F := fun (v : W) (x : ↥(B \ A)) => v.val x
  have n : Fintype.card (↥(B \ A) → E) = Fintype.card E^(B.card-A.card) := by
    rw [Fintype.card_fun,Fintype.card_coe,card_sdiff ab]
  rw [←n]
  apply fiber_count F
  intro f v
  let X := {w // F w=f}
  have mem (w : X) : v.val.val⁻¹*w.val.val ∈ fixedBall S m B := by
    rw [two_mul] at le
    refine ⟨(v.val.property.1.inv.mul w.val.property.1).weaken le,?_⟩
    intro x hx
    rw [Perm.mul_apply]
    apply v.val.val.injective
    rw [Perm.apply_inv_self]
    by_cases old : x∈A
    · exact (w.val.property.2 x old).trans (v.val.property.2 x old).symm
    exact congrFun (w.property.trans v.property.symm) (⟨x,mem_sdiff.mpr ⟨hx,old⟩⟩ : ↥(B \ A))
  let g := fun w : X => (⟨_,mem w⟩ : fixedBall S m B)
  apply le_trans (b:=Fintype.card X)
  · exact le_of_eq (congrArg (@Fintype.card X) (Subsingleton.elim _ _))
  apply Fintype.card_le_of_injective g
  intro u w eq
  have e : v.val.val⁻¹*u.val.val = v.val.val⁻¹*w.val.val :=
    congrArg (fun y : fixedBall S m B => y.val) eq
  exact Subtype.ext (Subtype.ext (mul_left_cancel e))

end
end DFA.DiameterProof
