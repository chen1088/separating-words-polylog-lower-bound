import SWP.S08OrbitComparisons.Classical.ClassicalReader
import SWP.S03GroupWords.SimpleGroups.Integer

/-! # Choosing a single residue for positive and negative exponents -/

namespace SWP.ClassicalPowers
open SWP.PositiveWalk
open SWP.Affine (gp gp_add)
open SWP.Alt (Plain FixedCost value)
open SWP.Interval (power)
open SWP.ClassicalReader (Cap)
variable {a b c e f h k l m p q r s v w : Nat} {T : FinGroup m} {S : Fin a → Fin m}

def tick (T : FinGroup m) (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt⟩

def cycle (T : FinGroup m) : Nat → Fin m
  | 0 => ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) T.one.isLt⟩
  | k+1 => tick T (cycle T k)

def address (T : FinGroup m) : Int → Fin m
  | .ofNat k => cycle T k
  | .negSucc k => cycle T (m-(cycle T (k+1)).val)

theorem advance (T : FinGroup m) (i x) : gp T x (tick T i).val = gp T x (i.val+1) := by
  unfold tick
  by_cases e : i.val+1 < m
  · rw [dite_eq_left e]
  rw [dite_eq_right e,Nat.le_antisymm (show i.val+1 ≤ m from i.isLt) (Nat.le_of_not_gt e),Mixed.period]
  rfl

theorem cycle_value (T : FinGroup m) (k x) : gp T x (cycle T k).val = gp T x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cycle,advance,gp_add,ih,gp_add]

theorem address_value (T : FinGroup m) (z : Int) (x) :
    gp T x (address T z).val = power T x z := by
  cases z with
  | ofNat k => exact cycle_value _ _ _
  | negSucc k =>
    rw [address,cycle_value,power,← cycle_value T (k+1),Affine.gp_inv (Mixed.period T x)
      (Nat.le_of_lt (cycle T (k+1)).isLt)]

/-! ## Uniform power spellings as one integer-indexed family -/

def Uniform (T : FinGroup m) (k : Nat) :=
  ∃ w : Int → Plain m, ∀ z, (w z).length ≤ k ∧ ∀ x, value T x (w z) = power T x z

theorem Uniform.mono (h : Uniform T k) (b : k ≤ l) : Uniform T l := by
  obtain ⟨w,p⟩ := h
  exact ⟨w,fun z => ⟨Nat.le_trans (p z).1 b,(p z).2⟩⟩

theorem uniform (p : ∀ z, FixedCost T k (fun x => power T x z)) : Uniform T k := by
  let P := fun (i : Fin m) (w : Plain m) =>
    w.length ≤ k ∧ ∀ x, value T x w = gp T x i.val
  obtain ⟨f,h⟩ := CosetWords.finite_selection P (fun i => p (.ofNat i.val))
  exact ⟨fun z => f (address T z),fun z =>
    ⟨(h _).1,fun x => ((h _).2 x).trans (address_value T z x)⟩⟩

theorem cover_size (D : Fin s → Fin m → Prop) [dec : ∀ i, DecidablePred (D i)]
    (inj : ∀ i j, S i = S j → i = j) (cover : ∀ i, ∃ j, D j (S i)) :
    a ≤ Probability.sumFin s (fun j => coreCard (D j)) := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun i j => D j (S i)) cover
  let P := fun _ : Fin a => True
  have e := (Counting.fiber_count P f).trans (Counting.card_full (P:=P) (fun _ => trivial))
  apply Nat.le_trans (Nat.le_of_eq e.symm)
  apply Probability.sumFin_mono
  intro j
  apply Section.card_inj S _ (fun x y _ _ e => inj x y e)
  intro i hi
  rw [← hi.2]
  exact h i

def exponent (c v) := 37 * (1+(c+ClassicalReader.exponent c v))

theorem spell (hq : 2 ≤ q) (hr : 0 < r) {W : Mixed.Word a} (src : Integer.Source T S W)
    (labels : Cap q r c a) (reader : Cap q r (ClassicalReader.exponent c v) W.length) :
    Uniform T (q^(exponent c v*r)) := by
  apply uniform
  exact fun z => (Integer.polynomial src z).mono ((labels.add reader hr hq).pow 37)

end SWP.ClassicalPowers
