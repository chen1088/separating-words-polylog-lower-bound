import DFA.FormFrame

/-!
# Two balanced diagonal elements

An element scaling the first pair of axes need not belong to
the kernel. Compensating on a second pair puts it in the kernel.
Two choices suffice to avoid any prescribed coordinate.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

open Block

def weights (h : I → F) : Op I F where
  toFun v i := h i*v i
  map_add' x y := funext fun i => mul_add (h i) (x i) (y i)
  map_smul' a x := funext fun i => mul_left_comm (h i) a (x i)

omit [Fintype I] in
lemma weights_axis (h : I → F) (i : I) :
    weights h (axis F i)=h i • axis F i := by
  ext j
  change h j*axis F i j=h i*axis F i j
  by_cases e : j=i
  · rw [e]
  simp [axis_val,e]

lemma cyclic_units [Fintype F] :
    ∃ z : F, z≠0 ∧ ∀ a : F, a≠0 → ∃ n : ℕ, z^n=a := by
  obtain ⟨z,h⟩ := (IsCyclic.exists_monoid_generator (α:=Fˣ))
  refine ⟨z.val,z.ne_zero,fun a ha => ?_⟩
  obtain ⟨n,e⟩ := (Submonoid.mem_powers_iff _ _).mp (h (Units.mk0 a ha))
  exact ⟨n,(Units.val_pow_eq_pow_val z n).symm.trans (congrArg Units.val e)⟩

lemma eigen_pow {g : G} (h : run τ g v=a • v) (n : ℕ) :
    run τ (g^n) v=a^n • v := by
  induction n with
  | zero => rw [pow_zero,pow_zero,run_one,one_smul]
  | succ n ih => rw [run_succ,ih,map_smul,h,smul_smul,pow_succ]

lemma balanced_move {g h : G} (at_image : run τ g (run τ h v)=run τ h v) :
    run τ ⁅g,h⁻¹⁆ v=run τ g v :=
  Geometry.bracket_at τ (by rw [← run_mul,inv_mul_cancel,run_one]) at_image

variable {n : ℕ} {B : Type} {u : (Fin n × B) ↪ I} {hn : 8≤n}

def Scales (τ : G →* Square I F) (u : (Fin n × B) ↪ I) (hn : 8≤n) (b : B)
    (L : Subgroup G) :=
  ∀ i, Off u hn i → ∀ a : F, a≠0 → ∃ g∈L,
    run τ g (axis F (u (origin hn,b)))=a • axis F (u (origin hn,b)) ∧
    run τ g (axis F i)=axis F i

lemma balance [Fintype F] (r : Rotations τ π u) (hn : 8≤n) (b : B)
    (diag : ∀ a : F, a≠0 → ∃ g : G,
      run τ g (axis F (u (origin hn,b)))=a • axis F (u (origin hn,b)) ∧
      ∀ i, Off u hn i → run τ g (axis F i)=axis F i) :
    Forces π.ker 2 (Scales τ u hn b) := by
  obtain ⟨p⟩ := twins r hn
  obtain ⟨z,nz,gen⟩ := cyclic_units (F:=F)
  obtain ⟨g,s,h⟩ := diag z nz
  let t (d : Bool) := ⁅g,(p.g d)⁻¹⁆
  have c (d : Bool) : Forces π.ker 1 (fun L => t d∈L) :=
    Forces.of_one (Geometry.bracket_right (π:=π) (g:=g) (π.ker.inv_mem (p.mem d))) (fun _ w => w)
  have pair := Forces.family (D:=fun d L => t d∈L) c
  rw [Fintype.card_bool,mul_one] at pair
  apply pair.use
  intro L mem i hi a na
  obtain ⟨d,fix⟩ := p.avoid i hi
  obtain ⟨j,ne,move⟩ := p.away d
  have away : Off u hn (u (j,b)) := fun _ =>
    u.injective.ne (fun eq => ne (congrArg Prod.fst eq))
  have e : run τ (t d) (axis F (u (origin hn,b)))=z • axis F (u (origin hn,b)) :=
    (balanced_move (h:=p.g d) (by rw [move,h _ away])).trans s
  have f : run τ (t d) (axis F i)=(1:F) • axis F i := by
    rw [one_smul]
    exact (balanced_move (h:=p.g d) (by rw [fix,h i hi])).trans (h i hi)
  obtain ⟨m,hm⟩ := gen a na
  exact ⟨_,L.pow_mem (mem d) m,by rw [eigen_pow e,hm],by rw [eigen_pow f,one_pow,one_smul]⟩

namespace Geometry.Frame
variable (D : H.Frame τ π)

def scale (a : F) (k : I) := if k=D.i then a else if k=D.j then (H.σ a)⁻¹ else 1

lemma scale_first : D.scale a D.i=a := if_pos rfl
lemma scale_second : D.scale a D.j=(H.σ a)⁻¹ := by simp [scale,D.apart.symm]
lemma scale_other {k : I} (h : D.Other k) : D.scale a k=1 := by
  rw [scale,if_neg (h false),if_neg (h true)]

lemma scale_iso (na : a≠0) : H.Isometry (weights (D.scale a)) := by
  apply Geometry.basis_check
  · intro i j
    rw [weights_axis,weights_axis,H.scale_left,map_smul,smul_eq_mul]
    by_cases hi : i=D.i
    · subst i
      rw [D.scale_first]
      by_cases hj : j=D.j
      · subst j
        rw [D.scale_second,← mul_assoc,mul_inv_cancel₀ ((map_ne_zero H.σ).mpr na),one_mul]
      by_cases k : j=D.i
      · subst j; rw [D.iso.1,mul_zero,mul_zero]
      rw [(D.side (D.other k hj)).1,mul_zero,mul_zero]
    by_cases ki : i=D.j
    · subst i
      rw [D.scale_second,map_inv₀,H.invol]
      by_cases hj : j=D.i
      · subst j
        rw [D.scale_first,← mul_assoc,inv_mul_cancel₀ na,one_mul]
      by_cases k : j=D.j
      · subst j; rw [D.dual_iso.1,mul_zero,mul_zero]
      rw [(D.side (D.other hj k)).2,mul_zero,mul_zero]
    have h := D.other hi ki
    by_cases hj : j=D.i
    · subst j; rw [orth (D.side h).1,mul_zero,mul_zero]
    by_cases kj : j=D.j
    · subst j; rw [orth (D.side h).2,mul_zero,mul_zero]
    rw [D.scale_other h,D.scale_other (D.other hj kj),map_one,one_mul,one_mul]
  intro i
  rw [weights_axis]
  by_cases hi : i=D.i
  · subst i; rw [(iso_smul _ D.iso).2,D.iso.2]
  by_cases ki : i=D.j
  · subst i; rw [(iso_smul _ D.dual_iso).2,D.dual_iso.2]
  rw [D.scale_other (D.other hi ki),one_smul]

lemma scales [Fintype F] : Forces π.ker 2 (Scales τ D.u D.hn false) := by
  apply balance D.rot
  intro a na
  obtain ⟨g,h⟩ := D.full.2 _ (D.scale_iso na)
  exact ⟨g,by rw [draw_mat h,weights_axis,D.scale_first],
    fun i hi => by rw [draw_mat h,weights_axis,D.scale_other hi,one_smul]⟩

end Geometry.Frame

end
end DFA.Revision.MatrixGroup
