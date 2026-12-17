import DFA.WeightAction
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# An abelian normal action

In an irreducible representation the translates of one nonzero
vector span the whole space. If a normal subgroup has commuting
matrices, one joint eigenvector therefore supplies a spanning set
of weight vectors. The subgroup that fixes the weights commutes
with each of these matrices.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module Submodule

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {N : Subgroup G} {v : V} {χ : N → F}
    {W : Submodule F V} {n : ℕ}

def Stable (ρ : G →* End F V) (W : Submodule F V) := ∀ x, ∀ v∈W, ρ x v∈W

def Stable.action (s : Stable ρ W) : G →* End F W where
  toFun g := (ρ g).restrict (s g)
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (by change ρ (1:G) v.val=v.val; rw [map_one,End.one_apply])
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (by change ρ (g*h) v.val=ρ g (ρ h v.val); rw [map_mul,End.mul_apply])

def Irred (ρ : G →* End F V) := ∀ W, Stable ρ W → W=⊥ ∨ W=⊤

def Scalar (x : End F V) := ∃ c : F, x=c • (1 : End F V)

lemma Irred.agree (irr : Irred ρ) (nz : v≠0) {A B : End F V}
    (same : ∀ x, A (ρ x v)=B (ρ x v)) : A=B := by
  let Y := Set.range (fun x => ρ x v)
  have stable : Stable ρ (span F Y) := by
    intro x u hu
    induction hu using Submodule.span_induction with
    | mem z h =>
      obtain ⟨g,rfl⟩ := h
      exact subset_span ⟨x*g,by simp only [map_mul,End.mul_apply]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul _ _ _ a => rw [map_smul]; exact smul_mem _ _ a
  have full : span F Y=⊤ := (irr _ stable).resolve_left (by
    intro bad
    have h : v∈span F Y := subset_span ⟨1,by simp only [map_one,End.one_apply]⟩
    rw [bad,Submodule.mem_bot] at h
    exact nz h)
  apply LinearMap.ext
  intro w
  have h : w∈span F Y := full.ge (Submodule.mem_top)
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,rfl⟩ := h
    exact same x
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,a]

variable [IsAlgClosed F] [FiniteDimensional F V]

lemma joint_exists [Nontrivial V] (comm : ∀ x y : N, ρ x.val * ρ y.val=ρ y.val * ρ x.val) :
    ∃ (χ : N → F) (v : V), Joint ρ N χ v := by
  let σ := ρ.comp N.subtype
  let P (n : ℕ) := ∃ U : Submodule F V, U≠⊥ ∧ Stable σ U ∧ finrank F U=n
  have yes : ∃ n, P n := ⟨_,⊤,top_ne_bot,fun _ _ _ => Submodule.mem_top,rfl⟩
  obtain ⟨U,live,s,dim⟩ := Nat.find_spec yes
  letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr live
  obtain ⟨w,nz⟩ := exists_ne (0:U)
  have eigen (x : N) : ∃ c : F, ρ x.val w.val=c • w.val := by
    obtain ⟨c,hc⟩ := End.exists_eigenvalue (s.action x)
    obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
    let S := U ⊓ (ρ x.val).eigenspace c
    have stable : Stable σ S := by
      rintro y a ⟨ha,e⟩
      refine ⟨s y a ha,End.mem_eigenspace_iff.mpr ?_⟩
      change ρ x.val (ρ y.val a)=c • ρ y.val a
      rw [← End.mul_apply,comm,End.mul_apply,End.mem_eigenspace_iff.mp e,map_smul]
    have good : S≠⊥ := by
      intro dead
      have hu' : u.val∈S :=
        ⟨u.property,End.mem_eigenspace_iff.mpr (congrArg Subtype.val hu.apply_eq_smul)⟩
      rw [dead,Submodule.mem_bot] at hu'
      exact hu.2 (Subtype.ext hu')
    have le : S≤U := inf_le_left
    have h := Nat.find_min' yes (show P (finrank F S) from ⟨_,good,stable,rfl⟩)
    have eq := Submodule.eq_of_le_of_finrank_eq le
      (le_antisymm (Submodule.finrank_mono le) (dim.le.trans h))
    have hw : w.val∈S := eq.ge w.property
    exact ⟨c,End.mem_eigenspace_iff.mp hw.2⟩
  choose c hc using eigen
  exact ⟨c,w.val,fun e => nz (Subtype.ext e),hc⟩

lemma abelian_case [Nontrivial V] [N.Normal] [IsSolvable G]
    (length : Descent.CoarseLength) (dim : finrank F V≤2^n) (irr : Irred ρ)
    (comm : ∀ x y : N, ρ x.val * ρ y.val=ρ y.val * ρ x.val)
    {g : G} (hg : g∈derivedSeries G (128*n)) (x : N) :
    ρ x.val*ρ g=ρ g*ρ x.val := by
  obtain ⟨χ,v,h⟩ := joint_exists comm
  apply irr.agree h.1
  intro t
  have a := translate h t
  rw [End.mul_apply,End.mul_apply,(fixed length dim a hg).2,a.2,map_smul]

end
end DFA.Revision.Solvable
