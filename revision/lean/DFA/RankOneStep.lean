import DFA.ColumnSteps

/-!
# A rank-one correction

The same formula will be used for a pivot in the general linear
group and for a reflection in a nondegenerate space. Its value at
a zero denominator is defined but is never used for a successful
trial.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit

variable {F I Y : Type} [Field F] {A : Input Y} {d : ℕ}
  {x y v : V I F} {L : V I F →ₗ[F] F}

def slide (L : V I F →ₗ[F] F) (x y : V I F) : Op I F :=
  1 + ((L x)⁻¹ • L).smulRight (y-x)

lemma slide_apply (L : V I F →ₗ[F] F) (x y v : V I F) :
    slide L x y v = v + (L v / L x) • (y-x) := by
  rw [slide,LinearMap.add_apply,Module.End.one_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma slide_fixes (h : L v=0) : slide L x y v=v := by
  rw [slide_apply,h,zero_div,zero_smul,add_zero]

lemma slide_moves (h : L x≠0) : slide L x y x=y := by
  rw [slide_apply,div_self h,one_smul,add_sub_cancel]

lemma slide_injective (hx : L x≠0) (hy : L y≠0) : Injective (slide L x y) := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro v hv
  have h := LinearMap.mem_ker.mp hv
  have t : L x * L (slide L x y v)=L v*L y := by
    rw [slide_apply,map_add,map_smul,map_sub,smul_eq_mul]
    field_simp
    ring
  rw [h,map_zero,mul_zero,eq_comm,mul_eq_zero] at t
  rwa [slide_fixes (t.resolve_right hy)] at h

variable [Fintype I] [DecidableEq I]

lemma slide_rank (L : V I F →ₗ[F] F) (x y : V I F) :
    Update (Fin 2) (mat (slide L x y)) := by
  apply two_directions _ (y-x) 0
  intro i
  rw [mat_apply,slide_apply]
  exact ⟨L (axis F i)/L x,0,by rw [zero_smul,add_zero]⟩

lemma slide_pair (L H : V I F →ₗ[F] F) (x y z : V I F) :
    Update (Fin 2) (mat (slide H y z)*mat (slide L x y)) := by
  apply two_directions _ (y-x) (z-y)
  intro i
  rw [← mulVec_mulVec,mat_apply,mat_apply,slide_apply,slide_apply]
  exact ⟨_,_,rfl⟩

variable [Fintype F]

omit [DecidableEq I] in
lemma forms_visible (L : V I F →ₗ[F] F) {w : Y → V I F} (pos : 1≤d)
    (h : Circuit.Vector A d w) : Seen A (d+pace I F) (fun t => L (w t)) := by
  classical
  let r := LinearMap.toMatrix' ((LinearMap.pi (fun _ : Unit => L)) : V I F →ₗ[F] Unit → F)
  have const := Circuit.Vector.const (A:=A) (r ()) pos
  apply (const.dot h).transport
  intro t
  have e := congrFun (LinearMap.congr_fun
    (Matrix.toLin'_toMatrix' (LinearMap.pi (fun _ : Unit => L))) (w t)) ()
  exact e.symm

lemma slide_cost {B : Y → V I F →ₗ[F] F} {w : Y → V I F}
    (h : Circuit.Vector A d w) (pos : 1≤d)
    (den : Seen A d (fun t => B t (w t)))
    (cols : ∀ j, Seen A d (fun t => B t (axis F j)))
    (z : V I F) :
    Entries A (d+3*pace I F) (fun t => mat (slide (B t) (w t) z)) := by
  apply read_mat
  intro j
  have delta := (Circuit.Vector.const z pos).sub h
  have coef := (cols j).binary I den (·/·)
  have move := Circuit.Vector.smul coef delta
  have full := (Circuit.Vector.const (axis F j) (show 1≤d+pace I F+pace I F by omega)).add move
  exact (full.more (by omega)).transport (fun _ => slide_apply _ _ _ _)

end
end DFA.Revision.MatrixGroup
