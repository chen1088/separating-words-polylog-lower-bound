import DFA.NormalConstituent

/-!
# Evaluation in the commutant of a simple representation
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

def ringOf (ρ : G →* End F V) := Subring.centralizer (Set.range ρ)

lemma commutes {a : End F V} : a ∈ ringOf ρ ↔ ∀ g, ρ g * a = a * ρ g := by
  rw [ringOf,Subring.mem_centralizer_iff]
  exact ⟨fun h g => h _ ⟨g,rfl⟩,by rintro h _ ⟨g,rfl⟩; exact h g⟩

lemma at_vector (irr : Irred ρ) {v : V} (nz : v≠0) :
    Injective (fun a : ringOf ρ => a.val v) := by
  intro a b e
  apply Subtype.ext
  apply irr.agree nz
  intro g
  rw [← End.mul_apply,←End.mul_apply,←commutes.mp a.property,←commutes.mp b.property,
    End.mul_apply,End.mul_apply,show a.val v=b.val v from e]

lemma cancel_matrix (irr : Irred ρ) {a : End F V} (h : a∈ringOf ρ) (nz : a≠0) :
    Injective a := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  by_contra ne
  have e : (⟨a,h⟩ : ringOf ρ)=0 := at_vector irr ne (LinearMap.mem_ker.mp hx)
  exact nz (congrArg Subtype.val e)

lemma schur_domain [Nontrivial V] (irr : Irred ρ) : IsDomain (ringOf ρ) := by
  haveI : NoZeroDivisors (ringOf ρ) := by
    constructor
    intro a b h
    by_cases z : a=0
    · exact Or.inl z
    have inj := cancel_matrix irr a.property (fun e => z (Subtype.ext e))
    right
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply inj
    have e : a.val * b.val = 0 := congrArg Subtype.val h
    change a.val (b.val x)=a.val 0
    rw [map_zero,← End.mul_apply,e,LinearMap.zero_apply]
  exact NoZeroDivisors.to_isDomain _

lemma schur_size [Finite V] [Nontrivial V] (irr : Irred ρ) :
    Nat.card (ringOf ρ) ≤ Nat.card V := by
  obtain ⟨v,nz⟩ := exists_ne (0:V)
  exact Nat.card_le_card_of_injective _ (at_vector irr nz)

lemma schur_finite [Finite V] [Nontrivial V] (irr : Irred ρ) : Finite (ringOf ρ) := by
  obtain ⟨v,nz⟩ := exists_ne (0:V)
  exact Finite.of_injective _ (at_vector irr nz)

end
end DFA.Revision.Composition
