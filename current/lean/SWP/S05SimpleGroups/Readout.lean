import SWP.S05SimpleGroups.ReadoutPair

/-! # Reading canonical labels in both model settings -/
namespace SWP.Readout
open SWP.PositiveWalk SWP.Sampling SWP.Counting
variable {n b a k r h l Q : Nat} {G : FinGroup n} {Y : Fin a → Fin n} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)} {Ω : Type} {P : Fin r → Ω → Prop} {o p : Fin r}
variable {C : Circuit a b Q} {i : Fin b} {π : Fin n → Fin (ord i)}

private theorem add (a p b k : Nat) :
    a*k+b+p*k = (a+p)*k+b := by
  rw [Nat.add_right_comm,Nat.add_mul]

private theorem next (a b k : Nat) : a*k+b+k = (a+1)*k+b := by
  rw [Nat.add_right_comm,Nat.succ_mul]

theorem stamp_eq (k) : stamp k = 3*k := by
  rw [stamp,← Nat.two_mul,Nat.add_comm,← Nat.succ_mul]

theorem pick_eq (k) : pickDepth k = 5*k+11 := by
  have h : price k = 2*k+6 := by
    rw [price,fair,Nat.add_assoc 4,← Nat.two_mul,Nat.add_comm 4]
  rw [pickDepth,h,stamp_eq,Nat.add_assoc (2*k),add]

theorem depth_eq (k) : depth k = 9*k+17 := by
  rw [depth,pick_eq,stamp_eq,Nat.add_assoc (5*k),next,Nat.add_assoc (_*k),
    Nat.add_assoc (_*k),add]

theorem order (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) :
    ∃ C : Circuit a b Q, C.Small (9*k+17) ∧ C.Reads M ∧ C.Canonical M := by
  obtain ⟨P⟩ := src.plan a
  obtain ⟨C,small,ok⟩ := P.circuit src bits fit
  rw [depth_eq] at small
  refine ⟨C,small,?_,fun _ _ _ _ _ _ _ _ _ _ _ l r iso =>
    l.canonical r iso.1.map_mul iso.2⟩
  intro n G Y model cover
  obtain ⟨o,hit⟩ := P.winner src bits fit model cover
  obtain ⟨π,h,_⟩ := ok.labels src cover hit
  exact ⟨_,π,h⟩

/-- Proposition 5.7. For Q ≤ 2^k and at most Q^r input positions.
The natural conclusion uses no order-model assumptions. -/
theorem labels (bits : Q ≤ 2^k) (fit : a ≤ Q^r) :
    (∃ C : Points.Circuit a Q, C.Small (93*(k*r)+48) ∧ C.Reads ∧ C.Canonical) ∧
    (Models M Q → ∃ C : Circuit a b Q, C.Small (9*(k+k*r)+17) ∧ C.Reads M ∧ C.Canonical M) := by
  refine ⟨Points.polynomial_list fit bits,fun src => ?_⟩
  have size := Nat.le_trans fit (Nat.pow_le_pow_left bits r)
  rw [← Nat.pow_mul] at size
  exact order src (Nat.le_trans bits (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k _)))
    (Nat.le_trans size (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (k*r) k)))

end SWP.Readout
