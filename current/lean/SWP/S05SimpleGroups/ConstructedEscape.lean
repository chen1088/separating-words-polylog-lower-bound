import SWP.S03GroupWords.Walk.NormalCore

namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- The constructed form of the escape-mass theorem.  The normal intersection
and its bounded positive-prefix spellings are produced inside the proof;
they are not hypotheses hidden in a theorem type.  The favourable event is
exactly `(P)w(P)⁻¹ ∉ U`, with the fixed left multiplier normalized to one. -/
theorem constructed_escape_mass_sharp (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U]
    (hU : FiniteSubgroup G U) (hgen : Generates G S)
    (μ : Fin n → Nat) (B : Nat) (hn : n ≤ 2 ^ B)
    (hT : Tolerates G S μ 1 (4 * (B + 1) * (B + 1)))
    (w : Fin n) (hwout : ∃ z, ¬ U (conjugate G z w)) :
    sumFin n μ * (4 * (B + 1) * (B + 1)) ≤
      2 * ((B + 1) * (eventMass μ (BadConjugate G U w) *
        (4 * (B + 1) * (B + 1)))) := by
  obtain ⟨d, st, hd, hn⟩ := exists_bounded_normal_core G S U B hgen hU hn
  let bs := st.words.map (evalPositive G S)
  have hsub : ∀ x, st.I x → U x := by
    have hb : G.one ∈ st.words.map (evalPositive G S) :=
      mem_map_intro st.root (evalPositive G S)
    exact core_sub_of_one G U st.I bs hb st.core
  have hsize : bs.length ≤ B + 1 := by
    unfold bs
    rw [List.length_map, st.count]
    exact Nat.add_le_add_right hd 1
  exact escape_mass_sharp G S U st.I μ B hT w bs hsize st.core hn hsub hwout
    (by
      intro b hb
      obtain ⟨v, hv, he⟩ := SWP.Sweep.mem_map_cases hb
      cases he
      exact ⟨v, Nat.le_trans (st.short v hv) hd, rfl⟩)

end SWP
