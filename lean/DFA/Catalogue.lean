import DFA.LinearBlock
import DFA.ConjugateRows
import DFA.TableChecks
import DFA.ClassicalOrders
import DFA.ExceptionalOrders

/-!
# The precise classification and order data, without minimum degrees
-/

/-! A version of the simple group data with no hypothesis on the
indices of subgroups. The upper bounds on orders and the dimensions of
the available subgroups are read from the usual models. -/
namespace DFA.Verification
noncomputable section
open Classical Reference

inductive GroupModel (T : Type) [Group T] (o : ℕ) : Prop
  | small (upper : o≤2^256)
  | linearUnitary (q d : ℕ) (field : 2≤q) (rank : 2≤d) (size : o≤q^(2*d^2))
      (sub : LinearBlock T q (max 1 (d/2-1)))
  | symplectic (q t : ℕ) (field : 2≤q) (rank : 2≤t) (size : o≤q^(3*t^2))
      (sub : LinearBlock T q (t-1))
  | orthogonal (q t : ℕ) (field : 2≤q) (rank : 4≤t) (size : o≤q^(3*t^2))
      (sub : LinearBlock T q (t-2))
  | exceptionalType (q : ℕ) (field : 2≤q) (size : o≤q^249) (sub : LinearBlock T q 1)
  | suzuki (q : ℕ) (field : 2≤q) (size : o≤q^5) (sub : AffineBlock T q)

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

end
end DFA.Verification

/-! The precise group-theoretic input, with equations for the orders.
We allow overlaps and require each simple group to be covered once.
Restrictions on parameters that do not enter the proof are omitted. -/
namespace DFA.Verification
noncomputable section
open Classical Reference Catalogue

/-- An order formula, the outer order, and a standard subgroup
sufficient for the fixed point calculation. -/
inductive Entry (T : Type) [Group T] (o b : ℕ) : Prop
  | finite (item : (o,b) ∈ finiteCases)
  | line (q f : ℕ) (field : primePower q f) (start : 8≤q)
      (size : Nat.gcd 2 (q-1)*o=q*(q^2-1)) (out : b=Nat.gcd 2 (q-1)*f)
      (sub : LinearBlock T q 1)
  | linear (q f d : ℕ) (tw : Bool) (field : primePower q f) (rank : 3≤d)
      (start : d=3 → 3≤q)
      (size : linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d)
      (out : b=2*linearCenter q tw d*f) (sub : LinearBlock T q (max 1 (d/2-1)))
  | symplectic (q f t : ℕ) (field : primePower q f) (rank : 2≤t)
      (size : Nat.gcd 2 (q-1)*o=q^(t^2)*evenPart q t)
      (out : b=sympOuter q f t) (sub : LinearBlock T q (t-1))
  | orthogonal (q f t : ℕ) (minus : Bool) (field : primePower q f) (rank : 4≤t)
      (size : orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)))
      (out : b=orthOuter q f t minus) (sub : LinearBlock T q (t-2))
  | exceptionalType (q f : ℕ) (e : Exceptional) (field : primePower q f)
      (size : e.center q*o=q^e.characteristic*value q e.factors)
      (out : b=e.center q*e.multiplier q*f) (sub : LinearBlock T q 1)
  | smallRee (q f : ℕ) (field : primePower q f) (size : o=q^3*(q^3+1)*(q-1))
      (out : b=f) (sub : LinearBlock T q 1)
  | suzuki (q f : ℕ) (field : primePower q f) (size : o=q^2*(q^2+1)*(q-1))
      (out : b=f) (sub : AffineBlock T q)

/-- External classification, order and subgroup data. No estimate on a
permutation degree, a primitive group or a diameter occurs here. -/
def StandardData : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    Entry T (Fintype.card T) (inner T).index

theorem Entry.checked {T : Type} [Group T] {o b : ℕ} (entry : Entry T o b) :
    OrderData o b ∧ GroupModel T o := by
  cases entry with
  | finite h =>
    obtain ⟨a,m⟩ := finite_bounds h
    exact ⟨a,.small m⟩
  | line q f p start size out sub =>
    obtain ⟨a,m⟩ := line_orders p start size out
    exact ⟨a,.linearUnitary q 2 p.field.two le_rfl m sub⟩
  | linear q f d tw p rank start size out sub =>
    obtain ⟨a,m⟩ := linear_orders p rank start size out
    exact ⟨a,.linearUnitary q d p.field.two (by omega) m sub⟩
  | symplectic q f t p rank size out sub =>
    obtain ⟨a,m⟩ := symp_orders p rank size out
    exact ⟨a,.symplectic q t p.field.two rank m sub⟩
  | orthogonal q f t minus p rank size out sub =>
    obtain ⟨a,m⟩ := orth_orders p rank size out
    exact ⟨a,.orthogonal q t p.field.two rank m sub⟩
  | exceptionalType q f e p size out sub =>
    obtain ⟨a,m⟩ := e.orders p size out
    exact ⟨a,.exceptionalType q p.field.two m sub⟩
  | smallRee q f p size out sub =>
    obtain ⟨a,m⟩ := rank_one_orders (by decide : 1≤3) p size out
    have hi := m.trans (Nat.pow_le_pow_right (show 0<q by have := p.field.two; omega)
      (by decide : 3+(3+1)≤249))
    exact ⟨a,.exceptionalType q p.field.two hi sub⟩
  | suzuki q f p size out sub =>
    obtain ⟨a,m⟩ := rank_one_orders (by decide : 1≤2) p size out
    exact ⟨a,.suzuki q p.field.two m sub⟩

theorem StandardData.kohl (data : StandardData) : Reference.Kohl := by
  intro T _ _ _ nonab
  rcases data T nonab with ⟨m,lo,⟨e⟩⟩|entry
  · obtain ⟨x,y,h⟩ := nonab
    exact alternating_outer ⟨x,y,fun eq => h eq⟩ lo e
  exact entry.checked.1.outer

theorem StandardData.degree (data : StandardData) : DegreeBound 16 := by
  intro T _ _ _ nonab B proper
  obtain ⟨u,v,ne⟩ := nonab
  rcases data T ⟨u,v,fun eq => ne eq⟩ with alt|entry
  · exact .inr alt
  exact .inl (entry.checked.2.degree proper)

end
end DFA.Verification
