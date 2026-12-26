import DFA.LinearPivots

/-!
# Nondegenerate forms and hyperbolic pairs

The form is linear in the second variable. The alternating and
Hermitian cases use no quadratic constraint. In the orthogonal
case the quadratic form is recorded separately and its polar
form supplies the pairings, also in characteristic two.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix
variable {F I G : Type} [Field F]

structure Geometry (I F : Type) [Field F] where
  σ : F →+* F
  invol : ∀ t, σ (σ t)=t
  sign : F
  B : V I F → V I F →ₗ[F] F
  swap : ∀ x y, B x y=sign*σ (B y x)
  sep : ∀ x, (∀ y, B y x=0) → x=0
  Q : V I F → F
  kind : ((∀ x, Q x=0) ∧ ((∀ x, B x x=0) ∨ ∃ t, t+σ t≠0)) ∨
    ((∀ a : F, ∀ x, Q (a • x)=a^2*Q x) ∧
      ∀ x y, Q (x+y)=Q x+Q y+B x y)

namespace Geometry
variable (H : Geometry I F) {x y z : V I F}

def Isotropic (v : V I F) := H.B v v=0 ∧ H.Q v=0

def Isometry (L : Op I F) :=
  (∀ v w, H.B (L v) (L w)=H.B v w) ∧ (∀ v, H.Q (L v)=H.Q v)

lemma orth {H : Geometry I F} (h : H.B x y=0) : H.B y x=0 := by
  rw [H.swap y x,h,map_zero,mul_zero]

lemma add_left (x y z : V I F) : H.B (x+y) z=H.B x z+H.B y z := by
  rw [H.swap (x+y),H.swap x z,H.swap y z,map_add,map_add,mul_add]

lemma sub_left (x y z : V I F) : H.B (x-y) z=H.B x z-H.B y z := by
  rw [H.swap (x-y),H.swap x z,H.swap y z,map_sub,map_sub,mul_sub]

lemma scale_left (a : F) (x y : V I F) : H.B (a • x) y=H.σ a*H.B x y := by
  rw [H.swap (a • x),H.swap x y,map_smul,smul_eq_mul,map_mul]
  ring

lemma sum_left {J : Type} (s : Finset J) (v : J → V I F) (w : V I F) :
    H.B (∑ j∈s, v j) w=∑ j∈s, H.B (v j) w := by
  rw [H.swap,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (H.swap _ _).symm)

variable [Fintype I] [DecidableEq I]

def Full [Group G] (τ : G →* Square I F) :=
  (∀ g, H.Isometry (run τ g)) ∧ (∀ L, H.Isometry L → ∃ g, τ g=mat L)

structure Pair (e f : I) : Prop where
  first : H.Isotropic (axis F e)
  second : H.Isotropic (axis F f)
  dual : H.B (axis F e) (axis F f)=1
  side : ∀ j, j≠e → j≠f → H.B (axis F e) (axis F j)=0 ∧
    H.B (axis F f) (axis F j)=0

lemma separate (v : V I F) (h : ∀ j, H.B (axis F j) v=0) : v=0 := by
  apply H.sep
  intro w
  rw [← coordinates_sum w,H.sum_left]
  simp only [H.scale_left,h,mul_zero,Finset.sum_const_zero]

lemma fixed_pairing [Group G] {τ : G →* Square I F} (full : H.Full τ) {S : Set I}
    {g : G} (fixed : Fixed (τ g) S) {j : I} (hj : j∈S) (v : V I F) :
    H.B (axis F j) (run τ g v)=H.B (axis F j) v := by
  have e := (full.1 g).1 (axis F j) v
  rwa [show run τ g (axis F j)=axis F j from fixed j hj] at e

lemma preserves [Group G] {τ : G →* Square I F} (full : H.Full τ)
    (g : G) (x : V I F) (h : H.Isotropic x) : H.Isotropic (run τ g x) :=
  ⟨((full.1 g).1 x x).trans h.1,((full.1 g).2 x).trans h.2⟩

end Geometry
end
end DFA.Revision.MatrixGroup
