import DFA.SolvablePerm

/-!
# Conjugation permutes the joint weights

The operators need only have a common eigenvector for each weight
under consideration. Distinct weights give linearly independent
vectors. This applies both to the given space and to its space
of endomorphisms.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module Finset Equiv

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {N : Subgroup G} {v : V} {χ : N → F} {n : ℕ}

def Joint (ρ : G →* End F V) (N : Subgroup G) (χ : N → F) (v : V) :=
  v≠0 ∧ ∀ a : N, ρ a.val v=χ a • v

abbrev Weight (ρ : G →* End F V) (N : Subgroup G) :=
  {χ : N → F // ∃ v, Joint ρ N χ v}

lemma independent (w : Weight ρ N → V) (h : ∀ i, Joint ρ N i.val (w i)) :
    LinearIndependent F w := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f sum i hi
    by_cases single : ∀ j∈s, j=i
    · rw [sum_eq_single_of_mem _ hi (fun j hj ne => False.elim (ne (single j hj)))] at sum
      exact (smul_eq_zero.mp sum).resolve_right (h i).1
    push_neg at single
    obtain ⟨j,hj,ne⟩ := single
    have diff : ∃ a, i.val a≠j.val a :=
      by_contra (fun e => ne (Subtype.ext (funext (fun a => by_contra (fun t => e ⟨a,Ne.symm t⟩)))))
    obtain ⟨a,ha⟩ := diff
    let c (u : Weight ρ N) := f u*(u.val a-j.val a)
    have kill : ∑ u∈s.erase j, c u • w u=0 := by
      have whole : ∑ u∈s, c u • w u=ρ a.val (∑ u∈s, f u • w u)-j.val a • ∑ u∈s, f u • w u := by
        rw [map_sum,Finset.smul_sum,← sum_sub_distrib]
        refine sum_congr rfl (fun u _ => ?_)
        dsimp only [c]
        rw [map_smul,(h u).2,mul_sub,sub_smul,mul_smul,mul_smul,smul_comm (j.val a)]
      rw [sum,map_zero,smul_zero,sub_zero,← sum_erase_add _ _ hj] at whole
      simpa [c] using whole
    have eq := ih _ (erase_ssubset hj) c kill i (mem_erase.mpr ⟨ne.symm,hi⟩)
    exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ha)

def representatives (ρ : G →* End F V) (N : Subgroup G) (a : Weight ρ N) :=
  choose a.property

lemma representatives_independent (ρ : G →* End F V) (N : Subgroup G) :
    LinearIndependent F (representatives ρ N) := independent _ (fun i => choose_spec i.property)

variable [N.Normal]

lemma translate (h : Joint ρ N χ v) (x : G) :
    Joint ρ N (χ ∘ MulAut.conjNormal x⁻¹) (ρ x v) := by
  constructor
  · intro bad
    have e := congrArg (ρ x⁻¹) bad
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,map_zero] at e
    exact h.1 e
  intro a
  rw [comp_apply,← map_smul,← h.2,← End.mul_apply,← End.mul_apply,
    ← map_mul,← map_mul,MulAut.conjNormal_apply,inv_inv,← mul_assoc,mul_inv_cancel_left]

def twist (ρ : G →* End F V) (N : Subgroup G) [N.Normal] (x : G) (a : Weight ρ N) :
    Weight ρ N := ⟨a.val ∘ MulAut.conjNormal x⁻¹,by
      obtain ⟨v,h⟩ := a.property
      exact ⟨_,translate h x⟩⟩

lemma twist_one (a : Weight ρ N) : twist ρ N 1 a=a := by
  apply Subtype.ext
  simp [twist]

lemma twist_mul (x y : G) (a : Weight ρ N) :
    twist ρ N (x*y) a=twist ρ N x (twist ρ N y a) := by
  apply Subtype.ext
  funext u
  simp only [twist,comp_apply,mul_inv_rev,map_mul,MulAut.mul_apply]

def permute (ρ : G →* End F V) (N : Subgroup G) [N.Normal] : G →* Perm (Weight ρ N) where
  toFun x := ⟨twist ρ N x,twist ρ N x⁻¹,
    fun a => by rw [← twist_mul,inv_mul_cancel,twist_one],
    fun a => by rw [← twist_mul,mul_inv_cancel,twist_one]⟩
  map_one' := Equiv.ext twist_one
  map_mul' x y := Equiv.ext (twist_mul x y)

theorem fixed [IsSolvable G] [FiniteDimensional F V] (length : Descent.CoarseLength)
    (le : finrank F V≤2^n) (h : Joint ρ N χ v) {g : G} (hg : g∈derivedSeries G (128*n)) :
    Joint ρ N χ (ρ g v) := by
  letI := (representatives_independent ρ N).finite
  letI := Fintype.ofFinite (Weight ρ N)
  have small := (representatives_independent ρ N).fintype_card_le_finrank.trans le
  have e := permutation length (permute ρ N) small hg
  let a : Weight ρ N := ⟨χ,v,h⟩
  have eq : χ ∘ MulAut.conjNormal g⁻¹=χ :=
    congrArg Subtype.val (congrArg (fun p : Perm (Weight ρ N) => p a) e)
  have t := translate h g
  rwa [eq] at t

end
end DFA.Revision.Solvable
