import SWP.S02Identities.StageChain

/-!
# Transport between the diagonal pair table and `Fin (q*q)`

`codedTable` searches the explicit finite list of pairs.  On an encoded pair
it performs the diagonal transition and re-encodes the output; on a miss it
returns its input code.  The backward path lemma gives both an on-image
endpoint and the corresponding path on the original pair graph.
-/
namespace SWP

open SWP.Sweep SWP.ConcreteSweep SWP.Width SWP.Sampling

/-- First pair having a prescribed row-major code. -/
def findPair {q : Nat} (c : Fin (q * q)) :
    List (Fin q × Fin q) → Option (Fin q × Fin q)
  | [] => none
  | p :: tail => if (pairEncode p).val = c.val then some p else findPair c tail

theorem findPair_complete {q : Nat} (c : Fin (q * q))
    (xs : List (Fin q × Fin q)) {p : Fin q × Fin q}
    (hp : p ∈ xs) (hc : pairEncode p = c) :
    ∃ p', findPair c xs = some p' ∧ pairEncode p' = c := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
      change ∃ p', (if (pairEncode x).val = c.val then some x else findPair c xs) =
        some p' ∧ pairEncode p' = c
      by_cases hx : (pairEncode x).val = c.val
      · rw [ite_eq_left hx]
        exact ⟨x, rfl, Fin.ext hx⟩
      · rw [ite_eq_right hx]
        cases hp with
        | head => exact (hx (congrArg (fun z : Fin (q * q) => z.val) hc)).elim
        | tail _ hp => exact ih hp

/-- Extension of a diagonal pair table to the encoded finite state type.
The fallback on a code having no pair predecessor is the identity. -/
def codedTable {q : Nat} (t : Table (Fin q)) : Table (Fin (q * q)) :=
  fun c a =>
    match findPair c (allPairs (Catalog.points q)) with
    | some p => pairEncode (pairTable t p a)
    | none => c

/-- On a hit, the coding extension computes exactly the pair transition. -/
theorem codedTable_of_find {q : Nat} (t : Table (Fin q))
    (c : Fin (q * q)) (a : Letter) (p : Fin q × Fin q)
    (hp : findPair c (allPairs (Catalog.points q)) = some p) :
    codedTable t c a = pairEncode (pairTable t p a) := by
  unfold codedTable
  rw [hp]

/-- The pair encoding commutes with one diagonal transition. -/
theorem codedTable_pair {q : Nat} (t : Table (Fin q))
    (p : Fin q × Fin q) (a : Letter) :
    codedTable t (pairEncode p) a = pairEncode (pairTable t p a) := by
  have hp : p ∈ allPairs (Catalog.points q) :=
    (mem_allPairs (Catalog.points q) p).mpr ⟨Catalog.point p.1, Catalog.point p.2⟩
  obtain ⟨p', hfind, hcode⟩ := findPair_complete (pairEncode p) _ hp rfl
  have hpp : p' = p := pairEncode_injective p' p hcode
  have h := codedTable_of_find t (pairEncode p) a p' hfind
  rw [hpp] at h
  exact h

/-- Equality of encoded diagonal tables after any finite word. -/
theorem Act_codedTable_pair {q : Nat} (t : Table (Fin q)) :
    ∀ (p : Fin q × Fin q) (w : Word),
      Act (codedTable t) (pairEncode p) w =
        pairEncode (Act (pairTable t) p w)
  | p, [] => rfl
  | p, a :: w => by
      change Act (codedTable t) (codedTable t (pairEncode p) a) w =
        pairEncode (Act (pairTable t) (pairTable t p a) w)
      rw [codedTable_pair]
      exact Act_codedTable_pair t (pairTable t p a) w

/-- Forward transport of an arbitrary alphabet-graph path. -/
theorem codedTable_path_of_pair {q : Nat} (t : Table (Fin q)) {A : List Word}
    {p u : Fin q × Fin q} (h : Path (Edge (pairTable t) A) p u) :
    Path (Edge (codedTable t) A) (pairEncode p) (pairEncode u) := by
  induction h with
  | here => exact .here
  | @step u v path e ih =>
      obtain ⟨w, hw, rfl⟩ := e
      exact .step ih ⟨w, hw, (Act_codedTable_pair t u w).symm⟩

/-- Backward transport of one coded path.  At each step the starting vertex
is decoded, so every intermediate vertex remains in the encoded image. -/
theorem pair_path_of_codedTable {q : Nat} (t : Table (Fin q)) {A : List Word}
    {p : Fin q × Fin q} {z : Fin (q * q)}
    (h : Path (Edge (codedTable t) A) (pairEncode p) z) :
    ∃ u : Fin q × Fin q, z = pairEncode u ∧ Path (Edge (pairTable t) A) p u := by
  induction h with
  | here => exact ⟨p, rfl, .here⟩
  | @step x v path e ih =>
      obtain ⟨u, hx, hp⟩ := ih
      obtain ⟨w, hw, hv⟩ := e
      rw [hx] at hv
      refine ⟨Act (pairTable t) u w, ?_, Path.step hp ⟨w, hw, rfl⟩⟩
      exact hv.trans (Act_codedTable_pair t u w)

/-- Forward transport of strong connectedness. -/
theorem codedTable_together_of_pair {q : Nat} (t : Table (Fin q)) {A : List Word}
    {p u : Fin q × Fin q} (h : Together (Edge (pairTable t) A) p u) :
    Together (Edge (codedTable t) A) (pairEncode p) (pairEncode u) :=
  ⟨codedTable_path_of_pair t h.1, codedTable_path_of_pair t h.2⟩

/-- Backward transport of a coded closed component to a pair component. -/
theorem pair_closed_of_codedTable {q : Nat} (t : Table (Fin q)) {A : List Word}
    {p : Fin q × Fin q}
    (h : Closed (Edge (codedTable t) A) (pairEncode p)) :
    Closed (Edge (pairTable t) A) p := by
  intro u hu
  have hc := h (pairEncode u) (codedTable_path_of_pair t hu)
  obtain ⟨v, hv, huv⟩ := pair_path_of_codedTable t hc
  have he : p = v := pairEncode_injective p v hv
  rw [he]
  exact huv

/-- Transport the conclusion of `Width.complete_components` on a coded table
back to the original diagonal pair table. -/
theorem pair_complete_of_codedTable {q : Nat} (t : Table (Fin q)) {A : List Word}
    (hcomplete : ∀ s p : Fin (q * q),
      Together (Edge (codedTable t) A) s p → s ≠ p → Edge (codedTable t) A s p) :
    ∀ s p : Fin q × Fin q,
      Together (Edge (pairTable t) A) s p → s ≠ p → Edge (pairTable t) A s p := by
  intro s p hconn hne
  have hcne : pairEncode s ≠ pairEncode p := by
    intro he
    exact hne (pairEncode_injective s p he)
  obtain ⟨w, hw, hp⟩ := hcomplete (pairEncode s) (pairEncode p)
    (codedTable_together_of_pair t hconn) hcne
  refine ⟨w, hw, ?_⟩
  exact pairEncode_injective p (Act (pairTable t) s w)
    (hp.trans (Act_codedTable_pair t s w))

end SWP
