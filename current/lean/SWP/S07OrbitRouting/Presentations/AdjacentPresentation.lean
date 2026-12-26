import SWP.S07OrbitRouting.Presentations.AdjacentAlternating

/-! # Lemma 7.12: completion of the alternating presentation

The generator numbering here is `a₀ = 1` and `k+2` alternatives.  The
factorial-half argument applies at every nontrivial adjacent-generator
stage.  The small degrees zero and one are handled separately in
`AdjacentDegrees.lean`: they use the trivial model, correctly forced by the
empty generating alphabet.
-/

namespace SWP.AdjacentPresentation

open SWP.PositiveWalk SWP.AdjacentOpposite SWP.AdjacentSemidirect
open SWP.AdjacentSorting SWP.AdjacentAlternating SWP.AdjacentPairRules
open SWP SWP.Counting SWP.Section
open SWP.Pure SWP.KernelTests

/-- A group isomorphism as forward and inverse maps. -/
structure Iso {n m : Nat} (G : FinGroup n) (T : FinGroup m)
    (map : Fin n → Fin m) : Prop where
  hom : ∀ x y, map (G.mul x y) = T.mul (map x) (map y)
  injective : ∀ x y, map x = map y → x = y
  surjective : ∀ y, ∃ x, map x = y

/-- Direct transport of signed words to a chosen image of the generators. -/
theorem map_model_word {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (M : Model k) {pi : Fin n → Fin M.size}
    (hom : ∀ x y, pi (G.mul x y) = M.group.mul (pi x) (pi y))
    (images : ∀ i : Fin (k+1), pi (a i.val) = M.generators i) :
    ∀ w : SignedWord (k+1),
      pi (evalWord G (fun i => a i.val) w) =
        evalWord M.group M.generators w := by
  intro w
  induction w with
  | nil => exact Hom.one hom
  | cons l w ih =>
      obtain ⟨i,s⟩ := l
      cases s with
      | true =>
          change pi (G.mul (a i.val) (evalWord G (fun i => a i.val) w)) =
            M.group.mul (M.generators i) (evalWord M.group M.generators w)
          rw [hom, images, ih]
      | false =>
          change pi (G.mul (G.inv (a i.val)) (evalWord G (fun i => a i.val) w)) =
            M.group.mul (M.group.inv (M.generators i))
              (evalWord M.group M.generators w)
          rw [hom, Hom.inv hom, images, ih]

/-- The universal map onto a constructed alternating model is explicit and
 surjective, with no surjectivity premise hidden in the model structure. -/
theorem onto_model {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a (k+1)) (M : Model k) :
    ∃ pi : Fin n → Fin M.size,
      (∀ x y, pi (G.mul x y) = M.group.mul (pi x) (pi y)) ∧
      (∀ i : Fin (k+1), pi (a i.val) = M.generators i) ∧
      ∀ y, ∃ x, pi x = y := by
  obtain ⟨pi,hom,hi⟩ := U.surject M.group (natGenerator M) (model_relators M)
  have images (i : Fin (k+1)) : pi (a i.val) = M.generators i := by
    have h := hi i.val i.isLt
    unfold natGenerator at h
    rw [dite_eq_left i.isLt] at h
    exact h
  have map_word := map_model_word M hom images
  refine ⟨pi,hom,images,?_⟩
  intro y
  obtain ⟨w,hw⟩ := model_generate M y
  exact ⟨evalWord G (fun i => a i.val) w, (map_word w).trans hw⟩

/-- The full factorial surge, restricted exactly to the presentation. -/
theorem presentation_upper {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a (k+1)) : 2*n ≤ period (k+2) := by
  obtain ⟨D⟩ := SWP.Gain.pairs n 2
  obtain ⟨V⟩ := U.involution
  exact original_twice_order_le D V (Nat.zero_lt_succ k) U

/-- A finite surjection gives the lower cardinality bound, constructively. -/
theorem lower_cardinality {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a (k+1)) (M : Model k) : M.size ≤ n := by
  obtain ⟨pi,hom,images,onto⟩ := onto_model U M
  obtain ⟨f,hf⟩ := CosetWords.finite_selection
    (fun y (x : Fin n) => pi x = y) onto
  have le := Section.card_inj (H := CosetWords.Whole) (B := CosetWords.Whole) f
    (fun _ _ => trivial)
    (fun x y _ _ e => (hf x).symm.trans ((congrArg pi e).trans (hf y)))
  rw [Counting.card_full (P := CosetWords.Whole) (fun _ => trivial),
    Counting.card_full (P := CosetWords.Whole) (fun _ => trivial)] at le
  exact le

/-- The presentation has no further quotient: its forward map is bijective. -/
theorem presentation_iso {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a (k+1)) (M : Model k)
    (hSize : M.size = Label.order (k+2)) :
    ∃ pi : Fin n → Fin M.size, Iso G M.group pi ∧
      (∀ i : Fin (k+1), pi (a i.val) = M.generators i) := by
  obtain ⟨pi,hom,images,onto⟩ := onto_model U M
  have hlo : n ≤ M.size := by
    have hu := presentation_upper U
    rw [← Label.order_factorial (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))), ← hSize] at hu
    exact Nat.le_of_mul_le_mul_left hu (by decide)
  have hi := lower_cardinality U M
  have hsize : n = M.size := Nat.le_antisymm hlo hi
  cases hsize
  obtain ⟨f,hf⟩ := CosetWords.finite_selection
    (fun y (x : Fin M.size) => pi x = y) onto
  have inj : ∀ x y, f x = f y → x = y := by
    intro x y e
    exact (hf x).symm.trans ((congrArg pi e).trans (hf y))
  have inverse (x : Fin M.size) : f (pi x) = x := by
    obtain ⟨z,hz⟩ := SWP.Natural.onto_of_inj inj x
    have e : z = pi x := (hf z).symm.trans (congrArg pi hz)
    calc f (pi x) = f z := congrArg f e.symm
      _ = x := hz
  have pi_inj : ∀ x y, pi x = pi y → x = y := by
    intro x y e
    rw [← inverse x, ← inverse y, e]
  exact ⟨pi,⟨hom,pi_inj,onto⟩,images⟩

/-- The completed presentation, using the alternating model's actual order. -/
theorem adjacent_presentation {n k : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a (k+1)) :
    ∃ M : Model k, ∃ pi : Fin n → Fin M.size, Iso G M.group pi ∧
      (∀ i : Fin (k+1), pi (a i.val) = M.generators i) := by
  obtain ⟨M⟩ := canonical k
  exact ⟨M,presentation_iso U M M.size_order⟩

end SWP.AdjacentPresentation
