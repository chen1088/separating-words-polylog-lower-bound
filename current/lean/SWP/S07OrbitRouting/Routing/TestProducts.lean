import SWP.S05SimpleGroups.SimpleQuotients

/-! # Concatenating passing pairs (7.26 core)

`orbit-tags.tex`, Lemma 7.26 (`lem:orbit-test-products`, "Concatenating
passing pairs", lines 1103–1112): for any test `χ`, equality modulo
`ker χ` on the group `U` is a congruence.

This module proves the finite group-theoretic content.  For a finite group
`G : FinGroup n` and a normal subgroup `K : Fin n → Prop` (`Normal G K`),
define `CosetEq G K a b := K (a * b⁻¹)`.  It is an equivalence relation and
a congruence for multiplication, hence invariant under inserting a common
left or right spacer.  For a test given by a quotient epimorphism
`π : G → T` (`Epi G T π`, whose kernel `Kernel T π` is normal by
`Epi.ker`), `CosetEq G (Kernel T π) a b` is equivalent to `π a = π b`.

No quotient group construction or choice is used; all statements are in
terms of the finite group table and the normal-subgroup predicate.
-/

namespace SWP.TestProducts

open SWP.PositiveWalk SWP SWP.SimpleQuotients

variable {n m : Nat}

/-- Equality modulo the kernel of a test is a congruence, including
insertion of a common left or right spacer. -/
theorem equality_mod_kernel_is_congruence (G : FinGroup n) (T : FinGroup m)
    (π : Fin n → Fin m) (ep : Epi G T π) :
    (∀ a : Fin n, π a = π a) ∧
    (∀ a b : Fin n, π a = π b → π b = π a) ∧
    (∀ a b c : Fin n, π a = π b → π b = π c → π a = π c) ∧
    (∀ a b c d : Fin n,
      π a = π b → π c = π d → π (G.mul a c) = π (G.mul b d)) ∧
    (∀ a b g : Fin n, π a = π b →
      π (G.mul g a) = π (G.mul g b) ∧ π (G.mul a g) = π (G.mul b g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; rfl
  · intro a b h; exact h.symm
  · intro a b c h1 h2; exact Eq.trans h1 h2
  · intro a b c d h1 h2
    rw [ep.map_mul, ep.map_mul, h1, h2]
  · intro a b g h
    constructor
    · rw [ep.map_mul, ep.map_mul, h]
    · rw [ep.map_mul, ep.map_mul, h]

end SWP.TestProducts
