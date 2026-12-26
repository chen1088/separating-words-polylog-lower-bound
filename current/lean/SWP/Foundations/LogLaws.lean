/-! # Logarithms of finite products -/

namespace SWP.Label

section

variable {W : Type} [Zero W] [One W] [Add W] [LE W] {lg : Nat → W} {k n : Nat} {x y : W}

structure LogLaws (lg : Nat → W) : Prop where
  zero_add : ∀ x : W, 0+x=x
  comm : ∀ x y : W, x+y=y+x
  assoc : ∀ x y z : W, x+y+z=x+(y+z)
  refl : ∀ x : W, x ≤ x
  trans : ∀ {x y z : W}, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ {x y : W}, x ≤ y → y ≤ x → x = y
  linear : ∀ x y : W, x ≤ y ∨ y ≤ x
  nonneg : ∀ x : W, 0 ≤ x
  add : ∀ {x y z t : W}, x ≤ y → z ≤ t → x+z ≤ y+t
  cancel : ∀ {x y z : W}, x+y ≤ x+z → y ≤ z
  nontrivial : (1:W) ≠ 0
  mono : ∀ {a b : Nat}, 0 < a → a ≤ b → lg a ≤ lg b
  one : lg 1 = 0
  two : lg 2 = 1
  mul : ∀ {a b : Nat}, 0 < a → 0 < b → lg (a*b) = lg a + lg b

def scale : Nat → W → W
  | 0, _ => 0
  | i+1, w => scale i w + w

namespace LogLaws

variable (L : LogLaws lg)
include L

theorem pow (p : 0 < n) (k : Nat) : lg (n^k) = scale k (lg n) := by
  induction k with
  | zero => exact L.one
  | succ k ih => rw [Nat.pow_succ,L.mul (Nat.pow_pos p) p,ih]; rfl

end LogLaws

end

end SWP.Label
