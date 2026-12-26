import DFA.StableSpace

/-!
# Conjugation on a translation-invariant space

We use spaces invariant under both translations and conjugation. On
a minimal such space every conjugacy-class sum acts by a scalar.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H] {W : Submodule ℂ (Space H)}

def turn : H →* Op H where
  toFun g := pull (fun x => g⁻¹*x*g)
  map_one' := by ext v x; change v (1⁻¹*x*1)=v x; rw [inv_one,one_mul,mul_one]
  map_mul' g h := by
    ext v x
    change v ((g*h)⁻¹*x*(g*h))=v (h⁻¹*(g⁻¹*x*g)*h)
    simp only [mul_inv_rev,mul_assoc]

lemma turn_left (g t : H) :
    turn g * left t=left (MulAut.conj g t) * turn g := by
  ext v x
  change v (t⁻¹*(g⁻¹*x*g))=v (g⁻¹*((g*t*g⁻¹)⁻¹*x)*g)
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

structure Invariant (W : Submodule ℂ (Space H)) : Prop where
  move : Stable W
  rotate : ∀ g : H, ∀ f∈W, turn g f∈W

variable [Fintype H]

lemma turn_center (g : H) : turn g * center H=center H ∧ center H * turn g=center H := by
  change turn g * (invSize H • ∑ t : H, turn t) = _ ∧
    (invSize H • ∑ t : H, turn t) * turn g = _
  constructor
  · rw [mul_smul_comm,mul_sum]
    simp only [← map_mul]
    exact congrArg (fun z : Op H => invSize H • z) (Equiv.sum_comp (Equiv.mulLeft g) turn)
  · rw [smul_mul_assoc,sum_mul]
    simp only [← map_mul]
    exact congrArg (fun z : Op H => invSize H • z) (Equiv.sum_comp (Equiv.mulRight g) turn)

lemma turn_error (g : H) : turn g * error H = error H * turn g := by
  have j : turn g * jump H = jump H * turn g := by
    simp only [jump,average,mul_smul_comm,smul_mul_assoc,sum_mul,mul_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAut.conj g).toEquiv
      (fun h : H => left h * center H * left h⁻¹ * turn g)]
    apply sum_congr rfl
    intro t _
    change _ = left (MulAut.conj g t)*center H*left (MulAut.conj g t)⁻¹*turn g
    rw [← mul_assoc,← mul_assoc,turn_left,mul_assoc _ (turn g),(turn_center g).1,
      mul_assoc _ (left _⁻¹),← map_inv,← turn_left,← mul_assoc,mul_assoc _ (center H) (turn g),
      (turn_center g).2]
  have m : turn g * mean H = mean H * turn g := by
    simp only [mean,mul_smul_comm,smul_mul_assoc,sum_mul,mul_sum,turn_left]
    exact congrArg (fun z : Op H => invSize H • z)
      (Equiv.sum_comp (MulAut.conj g).toEquiv (fun h : H => left h * turn g))
  rw [error,mul_sub,sub_mul,j,m]

lemma turn_row (g x : H) : turn g * row x = row x * turn g := by
  simp only [row,mul_smul_comm,smul_mul_assoc,sum_mul,mul_sum,turn_left]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun t : H => left ((t⁻¹*x*t)⁻¹)*turn g)]
  apply sum_congr rfl
  intro t _
  change left (g*(t⁻¹*x*t)⁻¹*g⁻¹)*turn g=left (((t*g⁻¹)⁻¹*x*(t*g⁻¹))⁻¹)*turn g
  simp only [mul_inv_rev,inv_inv,mul_assoc]

lemma Invariant.center_mem (w : Invariant W) : ∀ v∈W, center H v∈W := by
  intro v hv
  rw [center,LinearMap.smul_apply,LinearMap.sum_apply]
  exact W.smul_mem _ (W.sum_mem fun g _ => w.rotate g _ hv)

def Least (W : Submodule ℂ (Space H)) : Prop :=
  ∀ V : Submodule ℂ (Space H), V≤W → V≠⊥ → Invariant V → V=W

lemma minimal (live : W≠⊥) (w : Invariant W) :
    ∃ U : Submodule ℂ (Space H), U≤W ∧ U≠⊥ ∧ Invariant U ∧ Least U := by
  let good (n : ℕ) := ∃ V : Submodule ℂ (Space H), V≤W ∧ V≠⊥ ∧ Invariant V ∧ finrank ℂ V=n
  have ok : ∃ n, good n := ⟨_,W,le_rfl,live,w,rfl⟩
  obtain ⟨U,inc,u,p,e⟩ := Nat.find_spec ok
  refine ⟨U,inc,u,p,fun V le ne s => Submodule.eq_of_le_of_finrank_le le ?_⟩
  rw [e]
  exact Nat.find_min' ok ⟨V,le.trans inc,ne,s,rfl⟩

end
end DFA.CommWidth
