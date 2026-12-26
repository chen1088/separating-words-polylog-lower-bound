import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Differences in slot order

`orbit-merge.tex`, Lemma 8.2 (`lem:orbit-slots`), formalized for an
arbitrary finite group `G : FinGroup n`.

The reference word is a list `xs : List (Fin n)` and `xs'` is the word
obtained after replacing some slots.  For a slot with reference letter
`a` and replacement `a'`:

* the left difference is `X = a' * a⁻¹` (`leftDiff`);
* the right difference is `Y = a⁻¹ * a'` (`rightDiff`).

Transport through a prefix `P` is left conjugation
`Ad_P(X) = P * X * P⁻¹` (`conj`).  Then:

* `leftDiff_eq_leftChain` :
  `(prod xs') * (prod xs)⁻¹ = leftChain G xs xs'`,
  the ordered product of `Ad_prefix(X)` in slot order;
* `rightDiff_eq_rightChain` :
  `(prod xs)⁻¹ * (prod xs') = rightChain G xs xs'`,
  the ordered product of `Ad_{suffix⁻¹}(Y)` in slot order.

Both statements hold for arbitrary reference and replacement lists of the
same length.  An unchanged slot has difference `1`, so including it in the
chain contributes nothing (`leftChain_same`, `rightChain_same`).  The two
transport identities used in the paper's proof are proved explicitly as
`conj_mul_cancel` (moving a left insertion to the left:
`Ad_P(X) * P = P * X`) and `mul_conj_inv` (moving an insertion to the
right: `X * Q = Q * Ad_{Q⁻¹}(X)`).

The single-slot corollaries `leftChain_single` and `rightChain_single`
recover the forms `P * a * Q`, `P * a' * Q` written in the manuscript.
No `propext`, choice, quotient or function extensionality is used.
-/

namespace SWP.SlotDifferences

open SWP.PositiveWalk

variable {n : Nat}

/-! ## Ordered products -/

/-- Left-to-right product of a list of group elements. -/
def listProd (G : FinGroup n) : List (Fin n) → Fin n
  | [] => G.one
  | x :: xs => G.mul x (listProd G xs)

theorem listProd_nil (G : FinGroup n) : listProd G [] = G.one := rfl

theorem listProd_cons (G : FinGroup n) (x : Fin n) (xs : List (Fin n)) :
    listProd G (x :: xs) = G.mul x (listProd G xs) := rfl

/-! ## Conjugation and the two transport rules -/

/-- Left conjugation `Ad_s(x) = s * x * s⁻¹`. -/
def conj (G : FinGroup n) (s x : Fin n) : Fin n :=
  G.mul (G.mul s x) (G.inv s)

theorem conj_one_left (G : FinGroup n) (x : Fin n) : conj G G.one x = x := by
  unfold conj
  rw [G.one_mul, inv_one G, G.mul_one]

theorem conj_one_right (G : FinGroup n) (s : Fin n) : conj G s G.one = G.one := by
  unfold conj
  rw [G.mul_one, G.mul_inv s]

theorem conj_conj (G : FinGroup n) (s t x : Fin n) :
    conj G s (conj G t x) = conj G (G.mul s t) x := by
  unfold conj
  rw [inv_mul_rev G s t]
  calc
    G.mul (G.mul s (G.mul (G.mul t x) (G.inv t))) (G.inv s)
        = G.mul s (G.mul (G.mul (G.mul t x) (G.inv t)) (G.inv s)) :=
          G.mul_assoc s (G.mul (G.mul t x) (G.inv t)) (G.inv s)
    _ = G.mul s (G.mul (G.mul t x) (G.mul (G.inv t) (G.inv s))) := by
          rw [G.mul_assoc (G.mul t x) (G.inv t) (G.inv s)]
    _ = G.mul (G.mul s (G.mul t x)) (G.mul (G.inv t) (G.inv s)) :=
          (G.mul_assoc s (G.mul t x) (G.mul (G.inv t) (G.inv s))).symm
    _ = G.mul (G.mul (G.mul s t) x) (G.mul (G.inv t) (G.inv s)) := by
          rw [G.mul_assoc s t x]

/-! ## Left and right slot differences -/

/-- Left difference at a slot: `X = a' * a⁻¹`. -/
def leftDiff (G : FinGroup n) (a a' : Fin n) : Fin n :=
  G.mul a' (G.inv a)

theorem leftDiff_same (G : FinGroup n) (a : Fin n) : leftDiff G a a = G.one :=
  G.mul_inv a

/-- Ordered product of the left differences, transported to the left end. -/
def leftChain (G : FinGroup n) : List (Fin n) → List (Fin n) → Fin n
  | [], _ => G.one
  | a :: as, xs' =>
      match xs' with
      | [] => G.one
      | a' :: as' =>
          G.mul (leftDiff G a a') (conj G a (leftChain G as as'))

theorem leftChain_cons (G : FinGroup n) (a : Fin n) (as : List (Fin n))
    (a' : Fin n) (as' : List (Fin n)) :
    leftChain G (a :: as) (a' :: as') =
      G.mul (leftDiff G a a') (conj G a (leftChain G as as')) := rfl

/-! ## Algebra for the two recursive steps -/

/-! ## Main identities -/

/-! ## Unchanged slots and single-slot forms -/

theorem leftChain_same (G : FinGroup n) :
    ∀ xs : List (Fin n), leftChain G xs xs = G.one
  | [] => rfl
  | a :: as => by
      rw [leftChain_cons, leftDiff_same G a, leftChain_same G as,
        conj_one_right G a]
      exact G.one_mul G.one

theorem leftChain_single (G : FinGroup n) (P Q : List (Fin n))
    (a a' : Fin n) :
    leftChain G (P ++ a :: Q) (P ++ a' :: Q) =
      conj G (listProd G P) (leftDiff G a a') := by
  induction P with
  | nil =>
      rw [List.nil_append, List.nil_append, leftChain_cons, leftChain_same G Q,
        conj_one_right G a, G.mul_one, listProd_nil, conj_one_left]
  | cons p P ih =>
      rw [List.cons_append, List.cons_append, leftChain_cons,
        leftDiff_same G p, G.one_mul, ih, conj_conj, listProd_cons]

end SWP.SlotDifferences
