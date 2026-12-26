import SWP.S03GroupWords.Walk.Quadratic

/-! # Quadratic potential of the lazy walk -/

namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Square of the constructive unsigned difference; unlike integer arithmetic,
this value is always nonnegative and needs no subtraction side conditions. -/
def squareDifference (a b : Nat) : Nat := ndist a b * ndist a b

theorem squareDifference_add_product (a b : Nat) :
    squareDifference a b + 2*(a*b) = a*a+b*b := by
  unfold squareDifference ndist
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    ring

/-- The extra letter makes the walk lazy by adding a step at the identity. -/
def lazyGenerator {n a : Nat} (G : FinGroup n) (S : Fin a → Fin n) :
    Fin (a+1) → Fin n := fun i =>
  if hi : i.val < a then S ⟨i.val,hi⟩ else G.one

theorem lazyGenerator_last {n a : Nat} (G : FinGroup n) (S : Fin a → Fin n) :
    lazyGenerator G S (Fin.last a) = G.one := by
  unfold lazyGenerator Fin.last
  split
  · rename_i h
    exact False.elim ((Nat.lt_irrefl a) h)
  · rfl

theorem lazyGenerator_castSucc {n a : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) : lazyGenerator G S i.castSucc = S i := by
  unfold lazyGenerator Fin.castSucc
  split
  · rename_i h
    exact congrArg S (Fin.ext rfl)
  · rename_i h
    exact False.elim (h i.isLt)

theorem sumFin_lazyTranslate {n a : Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (p : Fin n → Nat) (g : Fin n) :
    sumFin (a+1) (fun s => translate G (lazyGenerator G S s) p g) =
      stepNum G S p g := by
  rw [sumFin_succ]
  calc
    (sumFin a (fun i => translate G (lazyGenerator G S i.castSucc) p g) +
        translate G (lazyGenerator G S (Fin.last a)) p g) =
      sumFin a (fun i => translate G (S i) p g) + p g := by
        rw [sumFin_congr (fun i => by rw [lazyGenerator_castSucc]),
          lazyGenerator_last, translate_one_apply]
    _ = stepNum G S p g := by rw [stepNum, Nat.add_comm]

end SWP
