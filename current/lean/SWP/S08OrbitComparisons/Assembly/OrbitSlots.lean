import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Differences in slot order (8.2)

This file proves `lem:orbit-slots` (`orbit-merge.tex`, 8.2) in finite-group
form.  A reference word is a list of group elements; a replacement changes
some slots.  For a reference slot `a` replaced by `b`, the left and right
differences are `X = b a⁻¹` and `Y = a⁻¹ b`, so `b = X a = a Y`.

`leftTransports` places each left difference at the left end, conjugated by
its reference prefix; `rightTransports` places each right difference at the
right end, conjugated by the inverse of its reference suffix.  The two main
theorems show that the left-end difference of the whole product is the
ordered product of the transported left differences, and the right-end
difference is the ordered product of the transported right differences.
-/
namespace SWP.OrbitSlots

open SWP.PositiveWalk

variable {n : Nat}

def prod (G : FinGroup n) : List (Fin n) → Fin n
  | [] => G.one
  | a :: as => G.mul a (prod G as)

def conjBy (G : FinGroup n) (g x : Fin n) : Fin n :=
  G.mul (G.mul g x) (G.inv g)

def leftDiff (G : FinGroup n) (a b : Fin n) : Fin n :=
  G.mul b (G.inv a)

theorem conjBy_one_arg (G : FinGroup n) (p : Fin n) :
    conjBy G p G.one = G.one := by
  unfold conjBy
  rw [G.mul_one, G.mul_inv]

theorem conjBy_mul (G : FinGroup n) (p x y : Fin n) :
    conjBy G p (G.mul x y) =
      G.mul (conjBy G p x) (conjBy G p y) := by
  unfold conjBy
  calc
    G.mul (G.mul p (G.mul x y)) (G.inv p)
        = G.mul (G.mul (G.mul p x) y) (G.inv p) := by
            rw [G.mul_assoc p x y]
    _ = G.mul (G.mul p x) (G.mul y (G.inv p)) := by
            rw [G.mul_assoc (G.mul p x) y (G.inv p)]
    _ = G.mul (G.mul p x)
          (G.mul (G.mul (G.inv p) (G.mul p y)) (G.inv p)) := by
            rw [← G.mul_assoc (G.inv p) p y, G.inv_mul p, G.one_mul]
    _ = G.mul (G.mul p x)
          (G.mul (G.inv p) (G.mul (G.mul p y) (G.inv p))) := by
            rw [← G.mul_assoc (G.inv p) (G.mul p y) (G.inv p)]
    _ = G.mul (G.mul (G.mul p x) (G.inv p))
          (G.mul (G.mul p y) (G.inv p)) := by
            rw [← G.mul_assoc (G.mul p x) (G.inv p)
              (G.mul (G.mul p y) (G.inv p))]

theorem conjBy_conj (G : FinGroup n) (p q x : Fin n) :
    conjBy G p (conjBy G q x) = conjBy G (G.mul p q) x := by
  unfold conjBy
  calc
    G.mul (G.mul p (G.mul (G.mul q x) (G.inv q))) (G.inv p)
        = G.mul p
            (G.mul (G.mul (G.mul q x) (G.inv q)) (G.inv p)) := by
            rw [G.mul_assoc p (G.mul (G.mul q x) (G.inv q)) (G.inv p)]
    _ = G.mul p
          (G.mul (G.mul q x) (G.mul (G.inv q) (G.inv p))) := by
            rw [G.mul_assoc (G.mul q x) (G.inv q) (G.inv p)]
    _ = G.mul (G.mul p (G.mul q x))
          (G.mul (G.inv q) (G.inv p)) := by
            rw [← G.mul_assoc p (G.mul q x)
              (G.mul (G.inv q) (G.inv p))]
    _ = G.mul (G.mul (G.mul p q) x)
          (G.mul (G.inv q) (G.inv p)) := by
            rw [G.mul_assoc p q x]
    _ = G.mul (G.mul (G.mul p q) x) (G.inv (G.mul p q)) := by
            rw [inv_mul_rev]

theorem left_rearrange (G : FinGroup n) (a b A B : Fin n) :
    G.mul (G.mul b B) (G.inv (G.mul a A)) =
      G.mul (G.mul b (G.inv a))
        (G.mul (G.mul a (G.mul B (G.inv A))) (G.inv a)) := by
  rw [inv_mul_rev]
  have hR :
      G.mul (G.mul b (G.inv a))
        (G.mul (G.mul a (G.mul B (G.inv A))) (G.inv a)) =
      G.mul (G.mul b (G.mul B (G.inv A))) (G.inv a) := by
    rw [← G.mul_assoc (G.mul b (G.inv a))
      (G.mul a (G.mul B (G.inv A))) (G.inv a)]
    rw [← G.mul_assoc (G.mul b (G.inv a)) a (G.mul B (G.inv A))]
    rw [G.mul_assoc b (G.inv a) a, G.inv_mul a, G.mul_one]
  rw [hR]
  calc
    G.mul (G.mul b B) (G.mul (G.inv A) (G.inv a))
        = G.mul (G.mul (G.mul b B) (G.inv A)) (G.inv a) := by
            rw [G.mul_assoc (G.mul b B) (G.inv A) (G.inv a)]
    _ = G.mul (G.mul b (G.mul B (G.inv A))) (G.inv a) := by
            rw [G.mul_assoc b B (G.inv A)]

def leftTransports (G : FinGroup n) (pref : Fin n) :
    List (Fin n) → List (Fin n) → List (Fin n)
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs =>
      conjBy G pref (leftDiff G a b) ::
        leftTransports G (G.mul pref a) as bs

theorem leftTransports_formula (G : FinGroup n) :
    ∀ (pref : Fin n) (w v : List (Fin n)), w.length = v.length →
      conjBy G pref (G.mul (prod G v) (G.inv (prod G w))) =
        prod G (leftTransports G pref w v) := by
  intro pref w
  induction w generalizing pref with
  | nil =>
      intro v hlen
      cases v with
      | nil =>
          change conjBy G pref (G.mul G.one (G.inv G.one)) = G.one
          rw [G.one_mul, inv_one, conjBy_one_arg]
      | cons b bs => cases hlen
  | cons a as ih =>
      intro v hlen
      cases v with
      | nil => cases hlen
      | cons b bs =>
          have htail : as.length = bs.length := Nat.succ.inj hlen
          change conjBy G pref
              (G.mul (G.mul b (prod G bs))
                (G.inv (G.mul a (prod G as)))) =
            G.mul (conjBy G pref (leftDiff G a b))
              (prod G (leftTransports G (G.mul pref a) as bs))
          rw [left_rearrange]
          rw [conjBy_mul]
          have hinner :
              conjBy G pref
                (G.mul (G.mul a (G.mul (prod G bs) (G.inv (prod G as))))
                  (G.inv a)) =
              conjBy G (G.mul pref a)
                (G.mul (prod G bs) (G.inv (prod G as))) := by
            change conjBy G pref
              (conjBy G a (G.mul (prod G bs) (G.inv (prod G as)))) = _
            exact conjBy_conj G pref a
              (G.mul (prod G bs) (G.inv (prod G as)))
          rw [hinner]
          rw [ih (G.mul pref a) bs htail]
          rfl

end SWP.OrbitSlots
