import SWP.S03GroupWords.Schreier.Quotients

/-!
# Kernel relation under an intertwining isomorphism (Lemma 3.6)

`periods.tex`, Corollary 3.6 (`cor:kernel-diameter`), retains one
epimorphism per kernel and notes that an isomorphism carrying one retained
list to another entry by entry would intertwine the two epimorphisms on
the group, contradicting distinctness of their kernels.

This module proves the algebraic kernel consequence: if a multiplicative
map `θ` between two finite group tables is injective and satisfies
`θ (π₁ x) = π₂ x` for every `x` in the common source group, then
`π₁ x = 1 ↔ π₂ x = 1`.  In particular the two kernels coincide.
-/

namespace SWP

open SWP.CosetWords SWP.PositiveWalk

theorem intertwine_kernel_eq {n m1 m2 : Nat}
    (G : FinGroup n) (Q1 : FinGroup m1) (Q2 : FinGroup m2)
    (pi1 : Fin n → Fin m1) (pi2 : Fin n → Fin m2)
    (h1 : ∀ x y, pi1 (G.mul x y) = Q1.mul (pi1 x) (pi1 y))
    (h2 : ∀ x y, pi2 (G.mul x y) = Q2.mul (pi2 x) (pi2 y))
    (theta : Fin m1 → Fin m2)
    (hinj : ∀ u v, theta u = theta v → u = v)
    (hinter : ∀ x : Fin n, theta (pi1 x) = pi2 x) :
    ∀ x : Fin n, pi1 x = Q1.one ↔ pi2 x = Q2.one := by
  have t_one : theta Q1.one = Q2.one := by
    have hx := hinter G.one
    rw [map_one G Q1 pi1 h1, map_one G Q2 pi2 h2] at hx
    exact hx
  intro x
  constructor
  · intro h
    rw [← hinter x, h, t_one]
  · intro h
    have hx : theta (pi1 x) = theta Q1.one := by
      rw [hinter x, h, t_one]
    exact hinj _ _ hx

end SWP
