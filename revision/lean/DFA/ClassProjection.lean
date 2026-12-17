import DFA.InvariantSpace

/-!
# The class projection on a minimal space

For each class sum we pass to an eigenspace inside the given space.
Minimality then makes the eigenvalue common to the entire space.
Evaluation at the identity gives a rank-one factorization for the
projection onto class functions.
-/
namespace DFA.CommWidth
noncomputable section
open Classical Function Finset Module

variable {H : Type} [Group H] [Fintype H] {W : Submodule ℂ (Space H)}

def acts (a : Op H) (u : ℂ) : Submodule ℂ (Space H) :=
  LinearMap.ker (a-u • 1)

omit [Group H] [Fintype H] in
lemma acts_iff {v : Space H} {a : Op H} {u : ℂ} :
    v∈acts a u ↔ a v=u • v := by
  simp only [acts,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero]

omit [Fintype H] in
lemma acts_stable {a : Op H} {u : ℂ} (l : ∀ g : H, left g * a=a * left g)
    (r : ∀ g : H, turn g * a=a * turn g) : Invariant (acts a u) := by
  constructor
  · intro g v hv
    rw [acts_iff,← End.mul_apply,← l,End.mul_apply,acts_iff.mp hv,map_smul]
  · intro g v hv
    rw [acts_iff,← End.mul_apply,← r,End.mul_apply,acts_iff.mp hv,map_smul]

lemma scalar_row (w : Invariant W) (only : Least W) (x : H)
    (ex : ∃ u : ℂ, ∃ v : W, v≠0 ∧ row x v.val=u • v.val) :
    ∃ u : ℂ, ∀ v∈W, row x v=u • v := by
  obtain ⟨u,v,nz,h⟩ := ex
  have rowInv : Invariant (acts (row x) u) :=
    acts_stable (fun g => (row_left x g).symm) (fun g => turn_row g x)
  have live : W ⊓ acts (row x) u ≠ ⊥ := by
    intro bot
    have m : v.val∈W ⊓ acts (row x) u := ⟨v.property,acts_iff.mpr h⟩
    rw [bot,Submodule.mem_bot] at m
    exact nz (Subtype.ext m)
  have hInv : Invariant (W ⊓ acts (row x) u) :=
    ⟨fun g f hf => ⟨w.move g f hf.1,rowInv.move g f hf.2⟩,
      fun g f hf => ⟨w.rotate g f hf.1,rowInv.rotate g f hf.2⟩⟩
  have eq := only _ inf_le_left live hInv
  refine ⟨u,fun f hf => acts_iff.mp ?_⟩
  exact (show W≤acts (row x) u by simpa only [eq] using
    (inf_le_right : W ⊓ acts (row x) u ≤ acts (row x) u)) hf

def ev (W : Submodule ℂ (Space H)) : W →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R:=ℂ) (φ:=fun _ : H => ℂ) (1:H)).comp W.subtype

omit [Fintype H] in
lemma ev_one (live : W≠⊥) (s : Stable W) : ∃ v : W, ev W v=1 := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr live
  obtain ⟨f,hf⟩ := exists_ne (0:W)
  have ex : ∃ x, f.val x≠0 := by
    by_contra! h
    exact hf (Subtype.ext (funext h))
  obtain ⟨x,hx⟩ := ex
  refine ⟨(f.val x)⁻¹ • s.action x⁻¹ f,?_⟩
  change (f.val x)⁻¹ * left x⁻¹ f.val 1=1
  rw [left_apply,inv_inv,mul_one,inv_mul_cancel₀ hx]

lemma rank_one (w : Invariant W) (live : W≠⊥)
    (scalar : ∀ x : H, ∃ u : ℂ, ∀ v∈W, row x v=u • v) :
    ∃ b : ℂ →ₗ[ℂ] W, (center H).restrict w.center_mem=b ∘ₗ ev W ∧
      ev W ∘ₗ b=1 := by
  obtain ⟨v,hv⟩ := ev_one live w.move
  let p := (center H).restrict w.center_mem
  let b := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (p v)
  refine ⟨b,?_,?_⟩
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change center H f.val x=ev W f * center H v.val x
    obtain ⟨u,hu⟩ := scalar x
    change v.val 1=1 at hv
    rw [← at_one,← at_one,hu _ f.property,hu _ v.property,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,hv,mul_one,mul_comm]
    rfl
  · apply LinearMap.ext
    intro z
    change z * center H v.val 1=z
    rw [project]
    simp only [mul_one,inv_mul_cancel]
    have e : invSize H * ∑ _g : H, v.val 1 = 1 := (avg_const H _).trans hv
    rw [e,mul_one]

end
end DFA.CommWidth
