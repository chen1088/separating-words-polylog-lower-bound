import SWP.S03GroupWords.Permutations.Actions
import SWP.S03GroupWords.SimpleGroups.KernelWords

/-! # Sums over two disjoint parts of an action -/

namespace SWP.Batch

open SWP.PositiveWalk
open SWP.Support (Action)
variable {n m a b : Nat} {G : FinGroup n} {J : FinGroup m} {x : Fin a} {g h : Fin n}

section

namespace Sum

variable {i j : Nat}

def left (b : Nat) (x : Fin a) : Fin (a+b) :=
  ⟨x.val,Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩

def right (a : Nat) (x : Fin b) : Fin (a+b) :=
  ⟨a+x.val,Nat.add_lt_add_left x.isLt a⟩

theorem rest {x : Fin (a+b)} (h : ¬x.val < a) : x.val-a < b := by
  apply Nat.lt_of_not_le
  intro bad
  have e := Nat.add_le_add_left bad a
  rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at e
  exact Nat.not_le_of_gt x.isLt e

theorem parts (x : Fin (a+b)) : (∃ i, x = left b i) ∨ ∃ j, x = right a j := by
  by_cases h : x.val < a
  · exact .inl ⟨⟨x.val,h⟩,rfl⟩
  · exact .inr ⟨⟨x.val-a,rest h⟩,Fin.ext
      (Nat.add_sub_of_le (Nat.le_of_not_lt h)).symm⟩

end Sum

end

section

def along (D : Action G a) (f : Fin m → Fin n) (hom : KernelTests.Hom J G f) : Action J a where
  act g := D.act (f g)
  one i := by rw [hom.one,D.one]
  mul g h i := by rw [hom,D.mul]

end

end SWP.Batch
