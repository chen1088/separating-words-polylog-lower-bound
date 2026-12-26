import DFA.LinearBlock
import DFA.ConjugateRows
import DFA.TableChecks
import DFA.ClassicalOrders
import DFA.ExceptionalOrders

/-!
# Applying the simple group estimates to permutation actions
-/

/-! The numerical estimates and subgroups used in the orbit bound
are obtained from the standard models in Families.lean. -/
namespace DFA.Verification
noncomputable section
open Classical Reference

inductive GroupModel (T : Type) [Group T] (o : ℕ) : Prop
  | small (upper : o≤2^256)
  | linearUnitary (q d : ℕ) (field : 2≤q) (rank : 2≤d) (size : o≤q^(2*d^2))
      (sub : LinearBlock T q (max 1 (d/2-1)))
  | symplectic (q t : ℕ) (field : 2≤q) (rank : 2≤t) (size : o≤q^(7*t^2))
      (sub : LinearBlock T q (t-1))
  | orthogonal (q t : ℕ) (field : 2≤q) (rank : 4≤t) (size : o≤q^(7*t^2))
      (sub : LinearBlock T q (t-2))
  | exceptionalType (q : ℕ) (field : 2≤q) (size : o≤q^249) (sub : LinearBlock T q 1)
  | suzuki (q : ℕ) (field : 2≤q) (size : o≤q^16) (sub : AffineBlock T q)

theorem GroupModel.degree {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (model : GroupModel T (Fintype.card T)) {B : Subgroup T} (proper : B≠⊤) :
    Fintype.card T ≤ capacity 16 B.index := by
  cases model with
  | small upper =>
    exact (index_small upper B.index).trans (capacity_mono (by decide : 1≤16) le_rfl)
  | linearUnitary q d field _ size sub =>
    apply (sub.rows (by omega)).capacity field size _ proper
    let k := max 1 (d/2-1)
    have lo : 1≤k := by omega
    have hi := Nat.pow_le_pow_left (show d≤2*k+3 by omega) 2
    change 2*d^2 ≤ k*(32*k+256)
    nlinarith
  | symplectic q t field rank size sub =>
    apply (sub.rows (by omega)).capacity field size _ proper
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2+z-1=1+z by omega]
    nlinarith
  | orthogonal q t field rank size sub =>
    apply (sub.rows (by omega)).capacity field size _ proper
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 4+z-2=2+z by omega]
    nlinarith
  | exceptionalType q field size sub =>
    exact (sub.rows le_rfl).capacity field size (by decide) proper
  | suzuki q field size sub =>
    have h : HasRows T (q^1) := by rw [pow_one]; exact sub.rows
    exact h.capacity field size (by decide) proper

/-- Intermediate estimates derived from the standard models.
There is no permutation degree or diameter bound in the statement. -/
def StandardData : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    2^(inner T).index < Fintype.card T ∧ GroupModel T (Fintype.card T)

theorem StandardData.kohl (data : StandardData) : Reference.Kohl := by
  intro T _ _ _ nonab
  rcases data T nonab with ⟨m,lo,⟨e⟩⟩|entry
  · obtain ⟨x,y,h⟩ := nonab
    exact alternating_outer ⟨x,y,fun eq => h eq⟩ lo e
  exact entry.1

theorem StandardData.degree (data : StandardData) : DegreeBound 16 := by
  intro T _ _ _ nonab B proper
  obtain ⟨u,v,ne⟩ := nonab
  rcases data T ⟨u,v,fun eq => ne eq⟩ with alt|entry
  · exact .inr alt
  exact .inl (entry.2.degree proper)

end
end DFA.Verification
