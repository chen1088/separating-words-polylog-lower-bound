import DFA.SchurEvaluation

/-!
# Independence of the coset matrices of a group of class two
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Finset Subgroup
variable {B : Type} [Group B] {p : G →* B} {r : B → G}

def weightOf (ρ : G →* End F V) (a x : G) := ρ (a*x*a⁻¹*x⁻¹)

lemma weight_in (ce : p.ker≤center G) (ab : ∀ x y : B, x*y=y*x) (a x : G) :
    weightOf ρ a x∈ringOf ρ := by
  have h : a*x*a⁻¹*x⁻¹∈p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,ab (p a) (p x),
      mul_inv_cancel_right,mul_inv_cancel]
  apply commutes.mpr
  intro g
  unfold weightOf
  rw [←map_mul,←map_mul,mem_center_iff.mp (ce h) g]

lemma weight_distinct (inj : Injective ρ) (cen : center G≤p.ker)
    (rep : ∀ b, p (r b)=b) {i j : B} (ne : i≠j) :
    ∃ a, weightOf ρ a (r i)≠weightOf ρ a (r j) := by
  by_contra! bad
  have cent : (r i)⁻¹*r j ∈ center G := by
    apply mem_center_iff.mpr
    intro a
    have e : a*r i*a⁻¹*(r i)⁻¹=a*r j*a⁻¹*(r j)⁻¹ := inj (bad a)
    let t := a*r i*a⁻¹*(r i)⁻¹
    have u : MulAut.conj a (r i)=t*r i := (mul_inv_eq_iff_eq_mul.mp rfl)
    have v : MulAut.conj a (r j)=t*r j := (mul_inv_eq_iff_eq_mul.mp e.symm)
    have z : MulAut.conj a ((r i)⁻¹*r j)=(r i)⁻¹*r j := by
      rw [map_mul,map_inv,u,v,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact mul_inv_eq_iff_eq_mul.mp z
  have h := MonoidHom.mem_ker.mp (cen cent)
  rw [map_mul,map_inv,rep,rep,inv_mul_eq_one] at h
  exact ne h

lemma weight_mul (ρ : G →* End F V) (a x : G) :
    ρ a * ρ x * ρ a⁻¹ = weightOf ρ a x * ρ x := by
  unfold weightOf
  rw [←map_mul,←map_mul,←map_mul,inv_mul_cancel_right]

theorem weight_relation (irr : Irred ρ) (inj : Injective ρ) (cen : p.ker=center G)
    (ab : ∀ x y : B, x*y=y*x) (rep : ∀ b, p (r b)=b) :
    ∀ s : Finset B, ∀ f : B → End F V, (∀ b, f b∈ringOf ρ) →
      ∑ b∈s, f b * ρ (r b)=0 → ∀ i∈s, f i=0 := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f cf z i hi
    by_cases one : ∀ j∈s, j=i
    · rw [sum_eq_single_of_mem _ hi (fun j hj ne => (ne (one _ hj)).elim)] at z
      have a := congrArg (· * ρ (r i)⁻¹) z
      dsimp only at a
      rwa [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one,zero_mul] at a
    push_neg at one
    obtain ⟨j,hj,ne⟩ := one
    obtain ⟨a,dif⟩ := weight_distinct inj cen.ge rep ne.symm
    let w (b) := weightOf ρ a (r b)
    let c (b) := (w b-w j)*f b
    have cw (b) : w b∈ringOf ρ := weight_in cen.le ab _ _
    have cc (b) : c b∈ringOf ρ :=
      (ringOf ρ).mul_mem ((ringOf ρ).sub_mem (cw b) (cw j)) (cf b)
    have id (b) : c b * ρ (r b) =
        ρ a * (f b * ρ (r b)) * ρ a⁻¹ - w j * (f b * ρ (r b)) := by
      have comm : w b*f b=f b*w b := commutes.mp (cf b) _
      unfold c
      rw [sub_mul,sub_mul,comm,←mul_assoc (ρ a),commutes.mp (cf b) a,
        mul_assoc (f b),mul_assoc (f b),mul_assoc (f b),weight_mul]
      simp only [w,mul_assoc]
    have eq : ∑ b∈s, c b*ρ (r b) = 0 := by
      simp_rw [id]
      rw [sum_sub_distrib,←sum_mul,←mul_sum,←mul_sum,z,mul_zero,zero_mul,mul_zero,sub_zero]
    rw [←sum_erase_add _ _ hj] at eq
    have kill : ∑ b∈s.erase j, c b*ρ (r b) = 0 := by simpa [c] using eq
    have vanish := ih _ (erase_ssubset hj) c cc kill i (mem_erase.mpr ⟨ne.symm,hi⟩)
    have cancel := cancel_matrix irr ((ringOf ρ).sub_mem (cw i) (cw j)) (sub_ne_zero.mpr dif)
    apply LinearMap.ext
    intro x
    apply cancel
    change (w i-w j) (f i x)=(w i-w j) 0
    rw [←End.mul_apply,show (w i-w j)*f i=0 from vanish,LinearMap.zero_apply,map_zero]

theorem coset_independent [Nontrivial V] (irr : Irred ρ) (inj : Injective ρ)
    (cen : p.ker=center G) (ab : ∀ x y : B, x*y=y*x) (rep : ∀ b, p (r b)=b) :
    LinearIndependent F (fun i => ρ (r i)) := by
  rw [linearIndependent_iff']
  intro s f z i hi
  let c (b) := f b • (1 : End F V)
  have cc (b) : c b∈ringOf ρ := commutes.mpr fun g => by
    simp [c,mul_smul_comm,smul_mul_assoc]
  have eq : ∑ b∈s, c b*ρ (r b)=0 := by simpa [c,smul_mul_assoc] using z
  have kill := weight_relation irr inj cen ab rep s c cc eq i hi
  exact (smul_eq_zero.mp kill).resolve_right one_ne_zero

theorem coset_bound [Finite V] [Nontrivial V] [Finite B] (irr : Irred ρ) (inj : Injective ρ)
    (cen : p.ker=center G) (ab : ∀ x y : B, x*y=y*x) (onto : Surjective p) :
    Nat.card B≤finrank F V^2 := by
  letI := Fintype.ofFinite B
  have a := coset_independent irr inj cen ab (fun b => rightInverse_surjInv onto b)
  rw [Nat.card_eq_fintype_card,pow_two,←finrank_linearMap F F V V]
  exact a.fintype_card_le_finrank

end
end DFA.Revision.Composition
