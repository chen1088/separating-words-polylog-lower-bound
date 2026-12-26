import SWP.S07OrbitRouting.Presentations.AdjacentPairRules

/-! # Inversion from the universal adjacent presentation

This layer starts from presentation data, including the defining universal
 property.  It derives an involutive automorphism by assigning `a_i` to its
inverse; it does not assume that inversion is already an automorphism.
-/

namespace SWP.AdjacentOpposite

open SWP.PositiveWalk SWP.AdjacentPairRules SWP.KernelTests
open SWP SWP.Counting SWP.Section

variable {n : Nat} {G : FinGroup n}

/-- The unextended relations, with the original zero-based `a₀ = 1`. -/
structure Relators (G : FinGroup n) (a : Nat -> Fin n) (k : Nat) : Prop where
  first : a 0 = G.one
  products : ∀ i j, i < k -> j < k -> i ≠ j ->
    mulPow G (G.mul (a i) (G.inv (a j))) (exponent i j) = G.one

/-- A finite model of the free adjacent presentation.  `surject` supplies a
map on the prescribed images while `map_*` records its group laws; all
ordinary relations on the target are explicitly included in `Relators`. -/
structure Universal (G : FinGroup n) (a : Nat -> Fin n) (k : Nat) : Prop where
  generate : ∀ g, ∃ w : SignedWord k, evalWord G (fun i => a i.val) w = g
  relations : Relators G a k
  surject : ∀ {m : Nat} (T : FinGroup m) (s : Nat -> Fin m),
    Relators T s k -> ∃ pi : Fin n -> Fin m,
      (∀ x y, pi (G.mul x y) = T.mul (pi x) (pi y)) ∧
      (∀ i, i < k -> pi (a i) = s i)

/-- The inverted assignment implements generator reversal. -/
def inverseAssignment (G : FinGroup n) (a : Nat -> Fin n) (i : Nat) : Fin n :=
  G.inv (a i)

theorem inverseAssignment_first {a : Nat -> Fin n} (R : Relators G a k) :
    inverseAssignment G a 0 = G.one := by
  unfold inverseAssignment
  rw [R.first, inv_one]

theorem conjugate_step (w v p : Fin n) :
    G.mul w (G.mul (G.mul (G.mul v w) p) (G.inv w)) =
      G.mul (G.mul w v) (SWP.conjugate G w p) := by
  unfold SWP.conjugate
  repeat rw [← G.mul_assoc]

/-- Commuting a power past the two ends of a conjugator. -/
theorem conjugate_mulPow (w v : Fin n) (m : Nat) :
    G.mul w (G.mul (mulPow G (G.mul v w) m) (G.inv w)) =
      mulPow G (G.mul w v) m := by
  induction m with
  | zero =>
      rw [mulPow, mulPow, G.one_mul, G.mul_inv]
  | succ m ih =>
      rw [mulPow, conjugate_step, SWP.conjugate,
        G.mul_assoc w (mulPow G (G.mul v w) m) (G.inv w), ih, mulPow]

theorem one_of_conjugate_mulPow {w v : Fin n} {m : Nat}
    (h : mulPow G (G.mul w v) m = G.one) :
    mulPow G (G.mul v w) m = G.one := by
  have hc := (conjugate_mulPow (G := G) w v m).trans h
  calc
    mulPow G (G.mul v w) m =
        G.mul (G.mul (G.inv w) w)
          (G.mul (mulPow G (G.mul v w) m) (G.mul (G.inv w) w)) := by
      rw [G.inv_mul, G.one_mul, G.mul_one]
    _ = G.mul (G.inv w)
          (G.mul (G.mul w (G.mul (mulPow G (G.mul v w) m) (G.inv w))) w) := by
      rw [G.mul_assoc, G.mul_assoc, G.mul_assoc]
    _ = G.mul (G.inv w) (G.mul G.one w) := congrArg
          (fun z => G.mul (G.inv w) (G.mul z w)) hc
    _ = G.one := by rw [G.one_mul, G.inv_mul]

theorem exponent_comm (i j : Nat) : exponent j i = exponent i j := by
  unfold exponent
  by_cases h : i+1 = j ∨ j+1 = i
  · rw [ite_eq_left h, ite_eq_left (h.elim Or.inr Or.inl)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hh.elim Or.inr Or.inl))]

theorem Relators.inverse {a : Nat -> Fin n} (R : Relators G a k) :
    Relators G (inverseAssignment G a) k where
  first := inverseAssignment_first R
  products i j hi hj hne := by
    have hs := R.products j i hj hi (Ne.symm hne)
    rw [exponent_comm i j] at hs
    unfold inverseAssignment
    change mulPow G (G.mul (G.inv (a i)) (G.inv (G.inv (a j))))
      (exponent i j) = G.one
    rw [inv_inv]
    exact one_of_conjugate_mulPow (w := a j) (v := G.inv (a i)) hs

set_option genInjectivity false in
/-- The universal property supplies the actual generator-reversal map.
It need not equal global inversion on an arbitrary product: global inversion
reverses multiplication order. -/
structure Twist (G : FinGroup n) (a : Nat -> Fin n) (k : Nat) where
  apply : Fin n -> Fin n
  mul : ∀ x y, apply (G.mul x y) = G.mul (apply x) (apply y)
  generators : ∀ i, i < k -> apply (a i) = G.inv (a i)
  square : ∀ x, apply (apply x) = x

theorem Twist.one (T : Twist G a k) : T.apply G.one = G.one :=
  Hom.one T.mul

/-- A prescribed assignment determines the action on every word. -/
theorem Universal.twist_word (U : Universal G a k) :
    ∃ phi : Fin n -> Fin n, Hom G G phi ∧
      (∀ i, i < k -> phi (a i) = G.inv (a i)) ∧
      (∀ w : SignedWord k,
        phi (phi (evalWord G (fun i => a i.val) w)) =
          evalWord G (fun i => a i.val) w) := by
  obtain ⟨phi,hm,ha⟩ := U.surject G (inverseAssignment G a) U.relations.inverse
  have hl (l : SignedLetter k) :
      phi (phi (evalLetter G (fun i => a i.val) l)) =
        evalLetter G (fun i => a i.val) l := by
    obtain ⟨i,s⟩ := l
    have hi : phi (a i.val) = G.inv (a i.val) := ha i.val i.isLt
    have hgi : phi (phi (a i.val)) = a i.val := by
      rw [hi, Hom.inv hm, hi, inv_inv]
    cases s with
    | true => exact hgi
    | false =>
        change phi (phi (G.inv (a i.val))) = G.inv (a i.val)
        rw [Hom.inv hm, Hom.inv hm, hgi]
  have hin (x : Fin n) : phi (phi (G.inv x)) =
      G.inv (phi (phi x)) := by rw [Hom.inv hm, Hom.inv hm]
  refine ⟨phi,hm,ha,?_⟩
  intro w
  induction w with
  | nil =>
      change phi (phi G.one) = G.one
      rw [Hom.one hm, Hom.one hm]
  | cons l w ih =>
      change phi (phi (G.mul (evalLetter G (fun i => a i.val) l)
        (evalWord G (fun i => a i.val) w))) =
        G.mul (evalLetter G (fun i => a i.val) l)
          (evalWord G (fun i => a i.val) w)
      rw [hm, hm, ih, hl]

/-- The generator-reversal homomorphic image extends to an involution on the
entire presented group, since its elements are finite signed words. -/
theorem Universal.involution (U : Universal G a k) : Nonempty (Twist G a k) := by
  obtain ⟨phi,hm,ha,word⟩ := U.twist_word
  have square (x : Fin n) : phi (phi x) = x := by
    obtain ⟨w,rfl⟩ := U.generate x
    exact word w
  exact ⟨⟨phi,hm,ha,square⟩⟩

/- Global inversion is deliberately not asserted.  `Twist` carries exactly
the homomorphic generator-reversal operation used by the semidirect product. -/

end SWP.AdjacentOpposite
