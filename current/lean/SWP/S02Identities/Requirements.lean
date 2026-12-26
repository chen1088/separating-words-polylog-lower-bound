import SWP.S02Identities.SamplingRequirements

/-! # Counting the finite sampling requirements -/

namespace SWP

open SWP.Sampling
open SWP.ConcreteSweep
open SWP.Sweep

private theorem length_append {A : Type} :
    ∀ (u v : List A), (u ++ v).length = u.length + v.length
  | [], v => by
      change v.length = 0 + v.length
      exact (Nat.zero_add v.length).symm
  | a :: u, v => by
      change (u ++ v).length + 1 = u.length + 1 + v.length
      rw [length_append u v, Nat.succ_add]

private theorem length_map {A B : Type} (f : A → B) :
    ∀ xs : List A, (xs.map f).length = xs.length
  | [] => rfl
  | x :: xs => by
      change (xs.map f).length + 1 = xs.length + 1
      rw [length_map f xs]

private theorem spread_length_const {A B : Type} :
    ∀ (xs : List A) (f : A → List B) (m : Nat),
      (∀ x, x ∈ xs → (f x).length = m) →
      (spread xs f).length = xs.length * m
  | [], _, m, _ => by
      change 0 = 0 * m
      rw [Nat.zero_mul]
  | x :: xs, f, m, h => by
      unfold spread
      rw [length_append, h x (List.Mem.head _),
        spread_length_const xs f m (fun y hy => h y (List.Mem.tail _ hy))]
      calc
        m + xs.length * m = xs.length * m + m := Nat.add_comm _ _
        _ = (xs.length + 1) * m := (Nat.succ_mul xs.length m).symm

/-- Exact number of ordered pairs in the actual enumeration. -/
theorem allPairs_length {V : Type} (allV : List V) :
    (allPairs allV).length = allV.length * allV.length := by
  unfold allPairs
  rw [spread_length_const allV (fun s => allV.map (fun q => (s, q))) allV.length]
  intro s hs
  exact length_map (fun q => (s, q)) allV

private theorem expand_length_const {A B : Type} :
    ∀ (xs : List A) (f : A → List B) (m : Nat),
      (∀ x, x ∈ xs → (f x).length = m) →
      (Catalog.expand xs f).length = xs.length * m
  | [], _, m, _ => by
      change 0 = 0 * m
      rw [Nat.zero_mul]
  | x :: xs, f, m, h => by
      unfold Catalog.expand
      rw [length_append, h x (List.Mem.head _),
        expand_length_const xs f m (fun y hy => h y (List.Mem.tail _ hy))]
      calc
        m + xs.length * m = xs.length * m + m := Nat.add_comm _ _
        _ = (xs.length + 1) * m := (Nat.succ_mul xs.length m).symm

/-- Exact length of `Catalog.points`. -/
theorem catalog_points_length : ∀ n : Nat, (Catalog.points n).length = n
  | 0 => rfl
  | n + 1 => by
      unfold Catalog.points
      change (Catalog.expand (Catalog.points n) (fun i => [Catalog.up i])).length + 1 = n + 1
      rw [expand_length_const (Catalog.points n) (fun i => [Catalog.up i]) 1
        (fun _ _ => rfl), catalog_points_length n, Nat.mul_one]

/-- Exact length of the pointwise function-vector enumeration. -/
theorem catalog_vectors_length {A : Type} (xs : List A) :
    ∀ n : Nat, (Catalog.vectors xs n).length = xs.length ^ n
  | 0 => by
      change 1 = xs.length ^ 0
      rw [Nat.pow_zero]
  | n + 1 => by
      unfold Catalog.vectors
      rw [expand_length_const (Catalog.vectors xs n)
        (fun v => Catalog.expand xs (fun a => [Catalog.snoc v a])) xs.length]
      · rw [catalog_vectors_length xs n]
        exact (Nat.pow_succ xs.length n).symm
      · intro v hv
        rw [expand_length_const xs (fun a => [Catalog.snoc v a]) 1
          (fun _ _ => rfl), Nat.mul_one]

end SWP
