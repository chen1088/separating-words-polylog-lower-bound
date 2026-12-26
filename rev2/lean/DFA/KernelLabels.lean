import DFA.FixedSpaces

/-!
# Permutation of maximal kernels
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Equiv
attribute [local instance] finite_subgroups

def Labels (ρ : G →* End F V) (N : Subgroup G) := {A : Subgroup G // Maximal ρ N A}

instance [Finite G] : Fintype (Labels ρ N) := Fintype.ofFinite {A // Maximal ρ N A}

def changeLabel [N.Normal] (g : G) (i : Labels ρ N) : Labels ρ N :=
  ⟨move g i.val,i.property.conj g⟩

def labelAction (ρ : G →* End F V) (N : Subgroup G) [N.Normal] : G →* Perm (Labels ρ N) where
  toFun g := {
    toFun := changeLabel g
    invFun := changeLabel g⁻¹
    left_inv := fun i => Subtype.ext (by
      change move g⁻¹ (move g i.val)=i.val
      rw [move_mul,inv_mul_cancel,move_one])
    right_inv := fun i => Subtype.ext (by
      change move g (move g⁻¹ i.val)=i.val
      rw [move_mul,mul_inv_cancel,move_one]) }
  map_one' := Perm.ext fun i => Subtype.ext (move_one i.val)
  map_mul' g h := Perm.ext fun i => Subtype.ext (move_mul g h i.val).symm

variable [N.Normal]

lemma label_kernel (ρ : G →* End F V) (N : Subgroup G) [N.Normal] :
    N≤(labelAction ρ N).ker := by
  intro x hx
  exact MonoidHom.mem_ker.mpr (Perm.ext fun i =>
    Subtype.ext ((move_eq x i.val).mpr (i.property.norm hx)))

lemma label_normalizer (i : Labels ρ N) : (labelAction ρ N).ker ≤ i.val.normalizer := by
  intro g hg
  exact (move_eq _ _).mp (congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp hg) i))

lemma label_fixed (i : Labels ρ N) :
    Stable (ρ.comp (labelAction ρ N).ker.subtype) (space ρ i.val) :=
  space_stable _ (label_normalizer i)

lemma label_size (inj : Injective ρ) (irr : Irred ρ) (i : Labels ρ N) :
    Nontrivial (Labels ρ N) := by
  rcases subsingleton_or_nontrivial (Labels ρ N) with tiny|h
  case inr => exact h
  exfalso
  have norm : (⊤ : Subgroup G) ≤ i.val.normalizer := fun g _ =>
    (move_eq _ _).mp (congrArg Subtype.val (Subsingleton.elim (changeLabel g i) i))
  have st : Stable ρ (space ρ i.val) :=
    fun g => space_stable ρ norm ⟨g,Subgroup.mem_top _⟩
  have all := (irr _ st).resolve_left i.property.live
  apply i.property.ne
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply inj
  rw [map_one]
  exact LinearMap.ext fun v => fixed_iff.mp (all.ge Submodule.mem_top) _ hx

/-- A simple submodule for the kernel, fixed by a specified label. -/
structure Tile (ρ : G →* End F V) (N : Subgroup G) [N.Normal] where
  W : Submodule F V
  i : Labels ρ N
  simple : Piece (ρ.comp (labelAction ρ N).ker.subtype) W
  inside : W≤space ρ i.val

namespace Tile

lemma exists_tile [Finite V] (i : Labels ρ N) : Nonempty (Tile ρ N) := by
  obtain ⟨W,l,h⟩ := choose_piece _ _ i.property.live (label_fixed i)
  exact ⟨W,i,h,l⟩

def translate (D : Tile ρ N) (g : G) : Tile ρ N where
  W := D.W.map (ρ g)
  i := changeLabel g D.i
  simple := D.simple.translate _
  inside := (Submodule.map_mono D.inside).trans (space_shift _ _ _)

lemma single_label [Finite G] (D : Tile ρ N) (j : Labels ρ N) {v : V} (nz : v≠0)
    (h : v∈D.W) (e : v∈space ρ j.val) : D.i=j := by
  exact Subtype.ext (unique_kernel D.i.property j.property nz (D.inside h) e)

end Tile

end
end DFA.Revision.Composition
