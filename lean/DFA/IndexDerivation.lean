import DFA.LinearRows
import DFA.OrthogonalRows
import DFA.ExceptionalRows
import DFA.MarotiDerivation

/-!
# From the tabulated subgroup degrees to the three comparison theorems

This proof uses the order, outer order and subgroup degree formulas,
independently of the matrix argument. It derives each coarse inequality
required by the primitive group proof.
-/

namespace DFA.Verification
noncomputable section
open Classical Reference Catalogue Indices

theorem Family.checked (F : Family) {o b i : ℕ}
    (ord : F.orders o b) (data : F.indices o b i) : Checked o b i := by
  cases F with
  | finite => exact finite_checked data
  | line q f =>
    obtain ⟨p,start,size,out⟩ := ord
    exact line_checked p start size out data
  | linear q f d tw =>
    obtain ⟨p,rank,start,size,out⟩ := ord
    exact linear_checked p rank start size out data
  | symplectic q f t odd =>
    obtain ⟨p,rank,_,size,out⟩ := ord
    exact symplectic_checked p rank size out data
  | orthogonal q f t minus =>
    obtain ⟨p,rank,size,out⟩ := ord
    exact orthogonal_checked p rank size out data
  | exceptionalType q f e =>
    obtain ⟨p,size,out⟩ := ord
    exact lie_checked p e size out data
  | smallRee q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨base,idx⟩ := data
    exact ree_checked p size out base idx
  | suzuki q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨base,idx⟩ := data
    exact suzuki_checked p size out base idx

lemma automorphism_order {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (nonab : ∃ x y : T, x*y ≠ y*x) :
    Nat.card (MulAut T) = Fintype.card T * (inner T).index := by
  obtain ⟨x,y,h⟩ := nonab
  have ne : Sampling.Nonabelian T := ⟨x,y,fun e => h e⟩
  have iso : T ≃* inner T := MonoidHom.ofInjective (Phases.faithful_conjugation ne)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr iso.toEquiv, Nat.mul_comm,
    (inner T).index_mul_card]

theorem IndexCoverage.actions (cover : IndexCoverage) : ActionData := by
  intro T _ _ _ ne
  rcases cover T ne with ⟨m,lo,⟨e⟩⟩|⟨F,ord,indices⟩
  · have order : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]
      exact alternating_size lo
    have big : 64 ≤ m.factorial := (show 64 ≤ (9:ℕ).factorial by decide).trans
      (Nat.factorial_le lo)
    exact ⟨by omega,.inl ⟨m,lo,⟨e⟩⟩⟩
  have large := (F.checked ord (indices ⊥ bot_ne_top)).1
  rw [Nat.card_eq_fintype_card]
  refine ⟨large,.inr ?_⟩
  intro B proper
  rw [automorphism_order ne]
  exact (F.checked ord (indices B proper)).2

theorem IndexCoverage.references (cover : IndexCoverage) :
    Maroti ∧ Kohl ∧ HelfgottSeress :=
  references_from_indices cover.actions

end
end DFA.Verification
