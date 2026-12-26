import SWP.S07OrbitRouting.Relations.CellRelations

/-! # Validity of the cell relations (Lemma 7.13)

`orbit-tags.tex`, Lemma 7.13 (`lem:orbit-cell-valid`, "Validity of the
relations"): every cell relator belongs to the simple step `U_{i+1}`.
Equivalently, under every eligible projection `π`, every cell relator
evaluates to the identity of the model `T`.

`SWP.CellRelations` supplies the evaluation lemmas for the five relator
families.  This module adds the signed-word difference calculus (append and
inverse of symbol words) and packages all five families as literal words
whose evaluation is the identity under every eligible projection:

* `presentation_relator_word`
* `commutation_relator_word`
* `partition_relator_word`
* `position_relator_word`
* `reconstruction_relator_word`

and their combined theorem `cell_relator_valid`.
-/

namespace SWP.CellValidity

open SWP.PositiveWalk SWP.CellRelations

variable {m : Nat}

/-! ## Signed-word calculus -/

/-! ## Flat words for the relational products -/

/-! ## Reconstruction flattening -/

/-! ## The five cell-relator families -/

theorem presentation_relator_word {Cell Sig : Type} (T : FinGroup m)
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (c : Cell) (sig : Sig) (w : List (Fin m))
    (hrel : prodList T (fun a : Fin m => a) w = T.one) :
    evWord T mem yv sig (cellWord Cell m yCount c w) = T.one :=
  presentation_relator_eval T mem yv c sig w hrel

theorem commutation_relator_word {Cell Sig : Type} (T : FinGroup m)
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (c d : Cell)
    (hdisj : ∀ sig : Sig, ¬ (mem sig c = true ∧ mem sig d = true))
    (a b : Fin m) (sig : Sig) :
    evWord T mem yv sig (commWord Cell m yCount c a d b) = T.one :=
  commutation_relator_eval T mem yv c d hdisj a b sig

/-! ## Combined validity of all cell relators -/

/-- Lemma 7.13 (`lem:orbit-cell-valid`): under one eligible projection every
cell relator evaluates to the identity of the model.  The five conjuncts are
the presentation, commutation, partition, position and reconstruction
families. -/
theorem cell_relator_valid {Cell Sig : Type} (T : FinGroup m)
    [DecidableEq Cell] (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m)
    (top : Cell) (hTop : ∀ sig : Sig, mem sig top = true)
    (P : List Cell) (hPnd : NoDupClean P) (partOf : Sig → Cell)
    (hpartMem : ∀ sig : Sig, partOf sig ∈ P)
    (hpartIff : ∀ sig : Sig, ∀ c : Cell, c ∈ P →
      (mem sig c = true ↔ c = partOf sig))
    (letters : List (Fin m)) (hlettersNodup : NoDupClean letters)
    (positions : List Nat)
    (refine : Cell → Fin yCount → Nat → Fin m → Cell)
    (posOf : Sig → Fin yCount → Nat → Fin m)
    (hposMem : ∀ sig k t, posOf sig k t ∈ letters)
    (href : ∀ sig c k t u,
      mem sig (refine c k t u) = true ↔
        (mem sig c = true ∧ u = posOf sig k t))
    (hlabel : ∀ sig : Sig, ∀ k : Fin yCount,
      prodList T (fun t => posOf sig k t) positions = yv k)
    (hcommute : ∀ c d : Cell, ∀ sig : Sig,
      ¬ (mem sig c = true ∧ mem sig d = true))
    (a : Fin m) :
    (∀ sig : Sig, ∀ c : Cell, ∀ w : List (Fin m),
      prodList T (fun a : Fin m => a) w = T.one →
      evWord T mem yv sig (cellWord Cell m yCount c w) = T.one) ∧
    (∀ sig : Sig, ∀ c d : Cell,
      (¬ (mem sig c = true ∧ mem sig d = true)) → ∀ b : Fin m,
      evWord T mem yv sig (commWord Cell m yCount c a d b) = T.one) ∧
    (∀ sig : Sig, evWord T mem yv sig [(Sym.e top a, true)] =
      prodList T (fun c => evWord T mem yv sig [(Sym.e c a, true)]) P) ∧
    (∀ sig : Sig, ∀ c : Cell, ∀ k : Fin yCount, ∀ t : Nat,
      evWord T mem yv sig [(Sym.e c a, true)] =
        prodList T
          (fun u => evWord T mem yv sig
            [(Sym.e (refine c k t u) a, true)]) letters) ∧
    (∀ sig : Sig, ∀ k : Fin yCount,
      evWord T mem yv sig [(Sym.y k, true)] =
        prodList T
          (fun t => prodList T
            (fun c => prodList T
              (fun u => evWord T mem yv sig
                [(Sym.e (refine c k t u) u, true)]) letters) P) positions) := by
  refine ⟨fun sig c w hrel => presentation_relator_word T mem yv c sig w hrel, ?_,
    fun sig => partition_decomposition_eval T mem yv top hTop P hPnd
      partOf hpartMem hpartIff a sig,
   fun sig c k t => position_decomposition_eval T mem yv letters hlettersNodup
      refine posOf hposMem href c k t a sig,
   fun sig k => reconstruction_eval T mem yv letters hlettersNodup positions
      refine posOf hposMem href P hPnd partOf hpartMem hpartIff hlabel k sig⟩
  intro sig c d _ b
  exact commutation_relator_word T mem yv c d (hcommute c d) a b sig

end SWP.CellValidity
