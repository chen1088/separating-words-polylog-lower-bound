import SWP.S02Identities.StageChain

/-! # A common polynomial for all ground alphabet sizes

All constants are chosen before the number of states q and the number
of ground letters g. The bounds do not involve the preceding stage size.
-/
namespace SWP.Exact
open SWP.Growth SWP.Probability

private def Bounded (f : Nat → Nat → Nat) :=
  ∃ p, IsPoly p ∧ ∀ q g, f q g ≤ p (q+g+1)

private theorem number (n : Nat) : Bounded (fun _ _ => n) :=
  ⟨_,isPoly_const n,fun _ _ => Nat.le_refl _⟩

private theorem states : Bounded (fun q _ => q) :=
  ⟨_,isPoly_id,fun _ _ => Nat.le_succ_of_le (Nat.le_add_right _ _)⟩

private theorem letters : Bounded (fun _ g => g) :=
  ⟨_,isPoly_id,fun _ _ => Nat.le_succ_of_le (Nat.le_add_left _ _)⟩

private theorem Bounded.add {f k : Nat → Nat → Nat} (h : Bounded f) (l : Bounded k) :
    Bounded (fun q g => f q g + k q g) := by
  obtain ⟨_,hp,a⟩ := h
  obtain ⟨_,hr,b⟩ := l
  exact ⟨_,isPoly_add hp hr,fun q g => Nat.add_le_add (a q g) (b q g)⟩

private theorem Bounded.mul {f k : Nat → Nat → Nat} (h : Bounded f) (l : Bounded k) :
    Bounded (fun q g => f q g * k q g) := by
  obtain ⟨_,hp,a⟩ := h
  obtain ⟨_,hr,b⟩ := l
  exact ⟨_,isPoly_mul hp hr,fun q g => Nat.mul_le_mul (a q g) (b q g)⟩

private theorem Bounded.pow {f : Nat → Nat → Nat} (h : Bounded f) (n : Nat) :
    Bounded (fun q g => (f q g)^n) := by
  induction n with
  | zero => exact number 1
  | succ n ih =>
    obtain ⟨p,hp,le⟩ := ih.mul h
    refine ⟨p,hp,fun q g => ?_⟩
    change (f q g)^(n+1) ≤ _
    rw [Nat.pow_succ]
    exact le _ _

theorem polynomial_stages : ∃ d c : Nat, ∀ q g : Nat,
    stageMoveBound (q*q) g + stageAlphabetBound (q*q) g +
      stageLengthBound (q*q) g + stageGrowthFactor (q*q) g ≤ PolyBound d c (q+g+1) := by
  have N := states.mul states
  have N₂ := N.mul N
  have M : Bounded (fun q g => stageMoveBound (q*q) g) :=
    ((number 16).mul N₂).mul (((letters.mul N₂).add N₂).add (number 2))
  have A : Bounded (fun q g => stageAlphabetBound (q*q) g) :=
    (letters.add (number 1)).add (((M.add (number 1)).mul M).mul N)
  have L : Bounded (fun q g => stageLengthBound (q*q) g) :=
    (((number 32768).mul (N.pow 4)).mul (A.pow 3)).pow 2
  have P : Bounded (fun q g => stageGrowthFactor (q*q) g) :=
    (number 1).add (((((number 2).mul N).mul M).add (number 1)).mul L)
  obtain ⟨p,⟨d,c,hp⟩,le⟩ := ((M.add A).add L).add P
  exact ⟨d,c,fun q g => Nat.le_trans (le q g) (hp _)⟩

end SWP.Exact
