import SWP.S02Identities.Requirements

/-! # Full finite transition-table enumeration and its size -/

namespace SWP

open SWP.Sweep SWP.Sampling

/-- Actual finite enumeration of all tables on `Fin N`, with their values on
`A` prescribed.  Values outside `A` are the identity, so duplicating entries of
`A` creates duplicate tables but does not affect coverage or length formulas. -/
def tableEnum {N : Nat} {Γ : Type} [DecidableEq Γ] :
    List Γ → List (Fin N → Γ → Fin N)
  | [] => [fun x _ => x]
  | a0 :: A =>
      Catalog.expand (tableEnum A) (fun old =>
        Catalog.expand (Catalog.vectors (Catalog.points N) N) (fun v =>
          [fun x a => if a = a0 then v x else old x a]))

/-- Every table agrees with an enumerated table on every named letter. -/
theorem tableEnum_cover {N : Nat} {Γ : Type} [DecidableEq Γ] :
    ∀ (A : List Γ) (t : Fin N → Γ → Fin N),
      ∃ u, u ∈ tableEnum A ∧
        ∀ x a, a ∈ A → u x a = t x a
  | [], t => by
      refine ⟨fun x _ => x, List.Mem.head [], ?_⟩
      intro x a ha
      cases ha
  | a0 :: A, t => by
      obtain ⟨old, hold, hagree⟩ := tableEnum_cover A t
      obtain ⟨v, hv, hvt⟩ := Catalog.vector (Catalog.point) (fun x => t x a0)
      refine ⟨fun x a => if a = a0 then v x else old x a, ?_, ?_⟩
      · apply Catalog.member hold
        exact Catalog.member hv (List.Mem.head [])
      · intro x a ha
        by_cases haa : a = a0
        · subst a
          change (if a0 = a0 then v x else old x a0) = t x a0
          rw [ite_eq_left rfl]
          exact hvt x
        · change (if a = a0 then v x else old x a) = t x a
          rw [ite_eq_right haa]
          apply hagree x a
          cases ha with
          | head => exact False.elim (haa rfl)
          | tail _ hmem => exact hmem

/-- If `A` covers the alphabet, there is pointwise agreement at every state
and every letter; equality of functions is unnecessary. -/
theorem tableEnum_total {N : Nat} {Γ : Type} [DecidableEq Γ]
    (A : List Γ) (coverA : ∀ a, a ∈ A) (t : Fin N → Γ → Fin N) :
    ∃ u, u ∈ tableEnum A ∧ ∀ x a, u x a = t x a := by
  obtain ⟨u, hu, hpoint⟩ := tableEnum_cover A t
  exact ⟨u, hu, fun x a => hpoint x a (coverA a)⟩

private theorem table_append_length {A : Type} :
    ∀ (u v : List A), (u ++ v).length = u.length + v.length
  | [], v => by
      change v.length = 0 + v.length
      exact (Nat.zero_add v.length).symm
  | a :: u, v => by
      change (u ++ v).length + 1 = u.length + 1 + v.length
      rw [table_append_length u v, Nat.succ_add]

private theorem table_expand_length {A B : Type} :
    ∀ (xs : List A) (f : A → List B) (m : Nat),
      (∀ x, x ∈ xs → (f x).length = m) →
      (Catalog.expand xs f).length = xs.length * m
  | [], _, m, _ => by
      change 0 = 0 * m
      rw [Nat.zero_mul]
  | x :: xs, f, m, h => by
      unfold Catalog.expand
      rw [table_append_length, h x (List.Mem.head _),
        table_expand_length xs f m (fun y hy => h y (List.Mem.tail _ hy))]
      calc
        m + xs.length * m = xs.length * m + m := Nat.add_comm _ _
        _ = (xs.length + 1) * m := (Nat.succ_mul xs.length m).symm

private theorem table_contribution_length {N : Nat} {Γ : Type} [DecidableEq Γ]
    (a0 : Γ) :
    ∀ olds : List (Fin N → Γ → Fin N),
      (Catalog.expand olds (fun old =>
        Catalog.expand (Catalog.vectors (Catalog.points N) N)
          (fun v => [fun x a => if a = a0 then v x else old x a]))).length =
      olds.length * (N ^ N) := by
  intro olds
  rw [table_expand_length olds _ (N ^ N)]
  intro old hold
  rw [table_expand_length (Catalog.vectors (Catalog.points N) N)
    (fun v => [fun x a => if a = a0 then v x else old x a]) 1 (fun _ _ => rfl), Nat.mul_one,
    catalog_vectors_length, catalog_points_length]

/-- Exact table-list length, including `N=0` (`N^N=1`) and the empty alphabet. -/
theorem tableEnum_length {N : Nat} {Γ : Type} [DecidableEq Γ] :
    ∀ A : List Γ, (tableEnum (N := N) A).length = (N ^ N) ^ A.length
  | [] => by
      change 1 = (N ^ N) ^ 0
      rw [Nat.pow_zero]
  | a0 :: A => by
      unfold tableEnum
      rw [table_contribution_length, tableEnum_length A]
      exact (Nat.pow_succ (N ^ N) A.length).symm

/-- Explicit polynomial stopping exponent depending only on N and the ground
alphabet size.  This is not an exponent depending on the stage alphabet. -/
def requirementExponent (N g : Nat) : Nat :=
  g * (N * N) + (N * N) + 2

end SWP
