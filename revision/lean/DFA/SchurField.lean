import DFA.SchurEvaluation
import Mathlib.RingTheory.LittleWedderburn

/-!
# The commutant over a finite field
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Subgroup
variable [Finite V] [Nontrivial V]

lemma commutant_field (irr : Irred ρ) : IsField (ringOf ρ) := by
  haveI := schur_domain irr
  haveI := schur_finite irr
  exact Finite.isDomain_to_isField _

lemma field_comm (irr : Irred ρ) {a b : End F V} (x : a∈ringOf ρ) (y : b∈ringOf ρ) :
    a*b=b*a :=
  congrArg Subtype.val ((commutant_field irr).mul_comm ⟨a,x⟩ ⟨b,y⟩)

lemma abelian_size [Finite G] (irr : Irred ρ) (inj : Injective ρ)
    (ab : ∀ x y : G, x*y=y*x) : IsCyclic G ∧ Nat.card G≤Nat.card V := by
  let p := ρ.codRestrict (ringOf ρ) (fun x => commutes.mpr fun y => by
    rw [←map_mul,←map_mul,ab])
  have ip : Injective p := fun _ _ h => inj (congrArg Subtype.val h)
  haveI := schur_finite irr
  letI := (commutant_field irr).toField
  exact ⟨isCyclic_of_subgroup_isDomain p ip,
    (Nat.card_le_card_of_injective _ ip).trans (schur_size irr)⟩

lemma Sound.abelian [Finite G] [N.Normal] (h : Sound ρ) (ab : N≤centralizer (N : Set G)) :
    IsCyclic N ∧ Nat.card N≤Nat.card V := by
  obtain ⟨W,s⟩ := any_piece (ρ.comp N.subtype)
  haveI := Submodule.nontrivial_iff_ne_bot.mpr s.live
  obtain ⟨c,k⟩ := abelian_size s.irred (h.faithful s)
    (fun x y => Subtype.ext (mem_centralizer_iff.mp (ab y.property) _ x.property))
  exact ⟨c,k.trans (Nat.card_le_card_of_injective _ W.subtype_injective)⟩

lemma commutant_forces (inj : Injective ρ) (irr : Irred (ρ.comp N.subtype))
    (A : Subgroup G) (le : A≤centralizer (N : Set G)) :
    A≤centralizer (A : Set G) := by
  have inRing (x) (hx : x∈A) : ρ x∈ringOf (ρ.comp N.subtype) := by
    apply commutes.mpr
    intro y
    change ρ y.val*ρ x=ρ x*ρ y.val
    rw [←map_mul,←map_mul,mem_centralizer_iff.mp (le hx) _ y.property]
  intro x hx
  apply mem_centralizer_iff.mpr
  intro y hy
  apply inj
  rw [map_mul,map_mul]
  exact field_comm irr (inRing y hy) (inRing x hx)

lemma central_half [N.Normal] (inj : Injective ρ) (irr : Irred ρ)
    (s : Piece (ρ.comp N.subtype) W) {A : Subgroup G}
    (le : A≤centralizer (N : Set G)) (na : ¬A≤centralizer (A : Set G)) :
    2*finrank F W ≤ finrank F V := by
  apply s.half irr
  intro top
  have t : Irred (ρ.comp N.subtype) := by
    intro D st
    by_cases z : D=⊥
    · exact .inl z
    exact .inr (top_unique (top.ge.trans (s.least D (by rw [top]; exact le_top) st z)))
  exact na (commutant_forces inj t _ le)

lemma half_card {W : Submodule F V} (le : 2*finrank F W ≤ finrank F V) :
    2*Nat.log 2 (Nat.card W) ≤ Nat.log 2 (Nat.card V) := by
  have size : Nat.card W*Nat.card W ≤ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K:=F) (V:=W),
      Module.natCard_eq_pow_finrank (K:=F) (V:=V),←pow_add]
    have pos : 0<Nat.card F := by
      obtain ⟨v,nz⟩ := exists_ne (0:V)
      haveI := Finite.of_injective (fun x : F => x • v) (smul_left_injective F nz)
      exact Nat.card_pos
    exact Nat.pow_le_pow_right pos (by omega)
  rw [two_mul]
  exact (Descent.log_product Nat.card_pos Nat.card_pos).trans (Nat.log_mono_right size)

theorem central_cost [Finite G] {n : ℕ} (inj : Injective ρ) (irr : Irred ρ) (h : Sound ρ)
    (cap : Nat.card V≤n) (ih : ∀ j<finrank F V, LinearGoal F n j)
    (A : Subgroup G) [A.Normal] (na : ¬A≤centralizer (A : Set G)) :
    2*(len (action A).ker+12) ≤ 127*Nat.log 2 (Nat.card V) := by
  obtain ⟨W,s⟩ := any_piece (ρ.comp (action A).ker.subtype)
  haveI := Submodule.nontrivial_iff_ne_bot.mpr s.live
  have le := central_half inj irr s (A:=A)
    (by rw [central_ker]; exact le_centralizer_iff.mpr le_rfl) na
  have p : 0<finrank F W := finrank_pos
  have small := ih _ (by omega : finrank F W<finrank F V) (action A).ker W rfl
    ((Nat.card_le_card_of_injective _ W.subtype_injective).trans cap)
    s.stable.action (h.faithful s) s.irred
  have a := half_card le
  omega

end
end DFA.Revision.Composition
