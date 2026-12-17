import DFA.LinearCenter

/-!
# The last nonscalar term of the derived series

Let N be the last term with a nonscalar matrix. Its commutators
are scalar. Thus its matrices are weight vectors for conjugation
by N. Two matrices of the same weight differ by an element of the
center of its image. Either that center has a nonscalar matrix,
or fixing these weights fixes the lines of all the matrices of N.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module
attribute [local instance] derivedSeries_normal

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {N : Subgroup G} {χ : N → F} {n : ℕ} {x y : G}

lemma same_weight (hx : x∈N) (hy : y∈N)
    (u : Joint (spin ρ) N χ (ρ x)) (v : Joint (spin ρ) N χ (ρ y)) :
    y*x⁻¹∈center ρ N := by
  have eq : ρ (y*x⁻¹)*ρ x=ρ y := by rw [← map_mul,inv_mul_cancel_right]
  refine ⟨N.mul_mem hy (N.inv_mem hx),?_⟩
  intro t ht
  let a : N := ⟨t,ht⟩
  have e : spin ρ t (ρ (y*x⁻¹))*spin ρ t (ρ x)=ρ (y*x⁻¹)*spin ρ t (ρ x) := by
    rw [← spin_mul,eq,v.2 a,u.2 a,mul_smul_comm,eq]
  rw [spin_group ρ t x] at e
  have c := cancel e
  exact spin_iff.mpr (spin_iff.mp c).symm

lemma central_weight (nx : ¬Scalar (ρ x)) (hx : x∈N)
    (sc : ∀ t∈⁅N,N⁆, Scalar (ρ t)) : ∃ χ, Joint (spin ρ) N χ (ρ x) := by
  have each (a : N) : ∃ c : F, spin ρ a.val (ρ x)=c • ρ x := by
    obtain ⟨c,h⟩ := sc _ (Subgroup.commutator_mem_commutator a.property hx)
    have e := congrArg (· * ρ x) h
    dsimp only at e
    rw [commutatorElement_def,← map_mul,inv_mul_cancel_right,smul_mul_assoc,one_mul] at e
    exact ⟨c,(spin_group ρ _ _).trans e⟩
  choose c hc using each
  exact ⟨c,fun e => nx ⟨0,by rw [zero_smul,e]⟩,hc⟩

variable [FiniteDimensional F V] [IsSolvable G]

lemma scalar_center [N.Normal] (length : Descent.CoarseLength)
    (dim : finrank F V≤2^n) (nx : ¬Scalar (ρ x)) (hx : x∈N)
    (sc : ∀ t∈⁅N,N⁆, Scalar (ρ t)) (all : ∀ t∈center ρ N, Scalar (ρ t))
    {g : G} (hg : g∈derivedSeries G (128*(n+n)+1)) : ρ x*ρ g=ρ g*ρ x := by
  obtain ⟨χ,h⟩ := central_weight nx hx sc
  have size : finrank F (End F V)≤2^(n+n) := by
    rw [pow_add,finrank_linearMap]
    exact Nat.mul_le_mul dim dim
  have keep (a) (ha : a∈derivedSeries G (128*(n+n))) : ∃ c : F, spin ρ a (ρ x)=c • ρ x := by
    have w := fixed length size h ha
    rw [spin_group] at w
    have mem := same_weight hx (Subgroup.Normal.conj_mem ‹N.Normal› x hx a) h w
    obtain ⟨b,hb⟩ := all _ mem
    have e := congrArg (· * ρ x) hb
    dsimp only at e
    rw [← map_mul,inv_mul_cancel_right,smul_mul_assoc,one_mul] at e
    exact ⟨b,(spin_group _ _ _).trans e⟩
  rw [derivedSeries_succ] at hg
  exact spin_iff.mp (line keep hg)

omit [FiniteDimensional F V] in
lemma final_step (some : ∃ x, ¬Scalar (ρ x)) :
    ∃ i, (∃ x∈derivedSeries G i, ¬Scalar (ρ x)) ∧ ∀ x∈derivedSeries G (i+1), Scalar (ρ x) := by
  let P (i : ℕ) := ∀ x∈derivedSeries G i, Scalar (ρ x)
  obtain ⟨j,hj⟩ := IsSolvable.solvable (G:=G)
  have yes : ∃ i, P i := by
    refine ⟨j,?_⟩
    intro x hx
    rw [hj,Subgroup.mem_bot] at hx
    exact ⟨1,by rw [hx,map_one,one_smul]⟩
  have good := Nat.find_spec yes
  have bad (j) (lt : j < Nat.find yes) := Nat.find_min yes lt
  generalize Nat.find yes=t at good bad
  cases t with
  | zero =>
    obtain ⟨x,hx⟩ := some
    exact False.elim (hx (good x (Subgroup.mem_top _)))
  | succ i =>
    have h := bad i (Nat.lt_succ_self i)
    unfold P at h
    push_neg at h
    exact ⟨i,h,good⟩

theorem commuting [IsAlgClosed F] [Nontrivial V] (length : Descent.CoarseLength)
    (dim : finrank F V≤2^n) (irr : Irred ρ) (some : ∃ x, ¬Scalar (ρ x)) :
    ∃ L : End F V, ¬Scalar L ∧ ∀ g∈derivedSeries G (128*(n+n)+1), L*ρ g=ρ g*L := by
  obtain ⟨i,⟨x,hx,nx⟩,sc⟩ := final_step some
  rw [derivedSeries_succ] at sc
  by_cases all : ∀ t∈center ρ (derivedSeries G i), Scalar (ρ t)
  · exact ⟨ρ x,nx,fun _ h => scalar_center length dim nx hx sc all h⟩
  push_neg at all
  obtain ⟨y,hy,ne⟩ := all
  exact ⟨ρ y,ne,fun _ h => abelian_case length dim irr center_comm (dec (by omega) h) ⟨y,hy⟩⟩

end
end DFA.Revision.Solvable
