import DFA.SubsetCoordinates
import DFA.PrimitiveCheck
import DFA.Classification

/-!
# Deriving the three group inputs from the simple group tables
-/

/-! The primitive permutation theorem in the precise form used
in this project. In particular, the product alternative supplies a
bijection of permutation sets and the independent alternating actions. -/
namespace DFA
noncomputable section
open Classical Equiv MulAction Socle
namespace Verification
open Primitive

theorem ActionData.maroti (data : ActionData) : Reference.Maroti := by
  intro n big U prim
  let x : Fin n := ⟨0,by omega⟩
  have tr := full_socle prim x ⟨⟨1,by omega⟩,
    fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)⟩
  rcases affine_strict_or_reduced prim x with h|red
  · exact .inl h
  by_cases tiny : ∀ b : Pieces U, Nat.card b.val ≤ n
  · exact .inl (tiny_case data big red tr x tiny)
  push_neg at tiny
  obtain ⟨c,hc⟩ := tiny
  have huge (b : Pieces U) : n<Nat.card b.val := by
    obtain ⟨e⟩ := conjugate_pieces prim red x hc b
    rwa [←Nat.card_congr e.toEquiv]
  obtain ⟨a,s,fresh,proper,budget⟩ := least_return tr x huge c
  have finish := large_order big prim red x (huge a) (five data red proper) budget
  haveI : IsSimpleGroup a.val := a.property.simple
  obtain ⟨g,h,ne⟩ := a.property.nonabelian red
  rcases (data a.val ⟨g,h,fun e => ne e⟩).2 with ⟨m,lo,⟨iso⟩⟩|row
  · obtain ⟨f,inj,ext⟩ := automorphism_extension lo iso
    by_cases full : Descent.Transitive (localImage x f).subtype
    · exact .inl (finish (local_price tr fresh x (huge a) lo inj ext full))
    obtain ⟨j,start,half,S,fixed⟩ := invariant_layer lo full
    obtain ⟨L,act⟩ := normalizer_label tr x S fixed
    let e := (Fintype.equivFin (Pieces U)).symm
    choose r hr using fun i => conjugate_factor prim red x (huge a) (e i)
    have pos := Fintype.card_pos_iff.mpr (show Nonempty (Pieces U) from ⟨a⟩)
    exact .inr ⟨m,_,j,pos,start,by omega,product_of_coordinates prim x lo start half pos
      (tuple r L) (tuple_action e r hr L act) (tuple_base e r hr L act ext)⟩
  exact .inl (finish (row _ proper).2.price)

end Verification

/-- All three reference statements, conditional only on the listed
simple group data with subgroup index bounds. -/
theorem references_from_indices (data : Verification.ActionData) :
    Reference.Maroti ∧ Reference.Kohl ∧ Reference.HelfgottSeress :=
  ⟨data.maroti,data.tables.kohl,helfgott_seress_from_data data.tables⟩

end
end DFA
