import DFA.Summation
import DFA.Inversion
import DFA.Calendar
import DFA.Descent

/-!
# From the three internal inputs to the permutation and separation estimates
-/

/-! A multiplication in the permutation group and a run in reading
order are reconciled by assigning the inverses of the transitions. -/
namespace DFA.Assembly
noncomputable section
open Classical Equiv Perm Function NormalWords Descent
variable {E G K : Type} [Group G] [Group K] {k c a r : ℕ}

lemma functorial (f : G →* K) (z : Bool → G) (w : Word) :
    f (val z w)=val (f ∘ z) w := by
  simp [val,MonoidHom.map_list_prod,List.map_map]

lemma unwind (t : Table E) (bij : ∀ i, Bijective (t i)) (x : E) (w : Word) :
    val (fun i => (Equiv.ofBijective (t i) (bij i))⁻¹) w (run t x w)=x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [run_cons,val_cons,mul_apply,ih]
    exact inv_apply_self (Equiv.ofBijective (t i) (bij i)) x

theorem from_fixed (u v : Word) (ok : ∀ z : Input k, val z u=val z v) :
    PermutationLaw k u v := by
  intro A _ small t bij x
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (small.trans_eq (Fintype.card_fin k).symm)
  let e := Equiv.ofInjective i i.injective
  let z : Bool → Perm A := fun j => (Equiv.ofBijective (t j) (bij j))⁻¹
  have eq : val z u=val z v := by
    apply extendDomainHom_injective e
    rw [functorial,functorial]
    exact ok _
  apply (val z u).injective
  rw [show val z u (run t x u)=x from unwind t bij x u,eq]
  exact (unwind t bij x v).symm

end
end DFA.Assembly

/-! Binary identities on all permutation groups, using the
uniform order-bounded comparison. -/
namespace DFA.Assembly
noncomputable section
open Classical Descent NormalWords
variable {a r : ℕ}

theorem direct_agreement [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a)
    (big : 64≤r) :
    ∃ u v : Word, u≠v ∧ u.length=v.length ∧ u.length≤2^(2*runFee a r (256*r)) ∧
      ∀ z : Tests r, val z u=val z v := by
  obtain ⟨W,price,play⟩ := direct_calendar out diam r
  let D := W (256*r)
  refine ⟨D.block D.x,D.block D.y,D.inj.ne D.ne,(D.same D.y).symm,price _,?_⟩
  intro z
  have h := strong_vanish mrt out big (play z) 0
  rw [zero_add] at h
  exact (identical h D.y).symm

theorem direct_bound [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a)
    (big : 64≤r) :
    hS (2^r) ≤ 2^(2*runFee a r (256*r)) := by
  obtain ⟨u,v,ne,same,b,ok⟩ := direct_agreement mrt out diam big
  have atLen : AtLength (PermutationLaw (2^r)) u.length :=
    ⟨u,v,ne,rfl,same.symm,from_fixed u v ok⟩
  exact (Nat.find_min' (permutation_exists _) atLen).trans b

end
end DFA.Assembly

/-! The cubic exponent and the balanced all-lengths
corollary with the primitive action, outer group and diameter inputs. -/
namespace DFA
open Descent Assembly
variable {a : ℕ}

theorem direct_permutations [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a)
    (r : ℕ) (big : 64≤r) :
    hS (2^r) ≤ 2^(512*directFee a * DFA.scale 3 r) :=
  (Assembly.direct_bound mrt out diam big).trans
    (Nat.pow_le_pow_right (by decide) (direct_cost _ _))

theorem direct_input [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a) :
    SharpInput 3 :=
  ⟨_,64,direct_permutations mrt out diam⟩

theorem direct_separation [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a) :
    SharpConclusion 3 :=
  sharp_inverse (by decide) (direct_input mrt out diam)

theorem direct_superpolylog [Fact Linear.TwoClasses] [Fact Assembly.OrderList] (mrt : Maroti)
    (out : OuterBound) (diam : CubeBound a) :
    SuperPolylog separationNumber :=
  lower_bound_of_permutation_input (direct_input mrt out diam).qualitative

end DFA
