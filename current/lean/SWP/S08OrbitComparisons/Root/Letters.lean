import SWP.S08OrbitComparisons.Assembly.LeafWordsPack
import SWP.S08OrbitComparisons.Root.Dictionary

/-! # Original source letters for the root inversion alphabet

The local-action dictionary alone need not generate the original group.
This module adjoins both original letters, proves signed generation, and
re-indexes the old words without lengthening them.
-/
namespace SWP.RootLetters

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.AltInvert (Dictionary val)

variable {n r : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {K : Nat}

/-- Explicit finite constructors avoid the nonconstructive `OfNat` instance. -/
def zero : Fin 2 := ⟨0,Nat.zero_lt_succ 1⟩
def one : Fin 2 := ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

def enlarge (W : Dictionary 2 r) (i : Fin (r+1+1)) : PositiveWord 2 :=
  if h : i.val < r then W ⟨i.val,h⟩ else if i.val = r then [zero] else [one]

theorem old_word (W : Dictionary 2 r) (i : Fin r) :
    enlarge W (i.castSucc.castSucc) = W i := by
  unfold enlarge
  rw [dite_eq_left (by exact i.isLt)]
  exact congrArg W (Fin.ext rfl)

theorem first_word (W : Dictionary 2 r) :
    enlarge W (Fin.last r).castSucc = [zero] := by
  have less : ¬(Fin.last r).castSucc.val < r := by
    change ¬r < r
    exact Nat.lt_irrefl r
  have same : (Fin.last r).castSucc.val = r := rfl
  unfold enlarge
  rw [dite_eq_right less,ite_eq_left same]

theorem second_word (W : Dictionary 2 r) :
    enlarge W (Fin.last (r+1)) = [one] := by
  have same : (Fin.last (r+1)).val ≠ r := by
    change r+1 ≠ r
    exact Nat.ne_of_gt (Nat.lt_succ_self r)
  unfold enlarge
  rw [dite_eq_right (by
    change ¬r+1 < r
    exact fun h => Nat.lt_irrefl r (Nat.lt_trans (Nat.lt_succ_self r) h)),
    ite_eq_right same]

theorem old_value (W : Dictionary 2 r) (i : Fin r) :
    val G gen (enlarge W) (i.castSucc.castSucc) = val G gen W i := by
  unfold val
  rw [old_word]

def generatorIndex (r : Nat) (i : Fin 2) : Fin (r+1+1) :=
  if i.val = 0 then (Fin.last r).castSucc else Fin.last (r+1)

theorem generator_value (W : Dictionary 2 r) (i : Fin 2) :
    val G gen (enlarge W) (generatorIndex r i) = gen i := by
  by_cases first : i.val = 0
  · calc
      val G gen (enlarge W) (generatorIndex r i) =
          val G gen (enlarge W) (Fin.last r).castSucc := by
        unfold generatorIndex
        rw [ite_eq_left first]
      _ = gen zero := by
        unfold val
        rw [first_word]
        exact G.mul_one _
      _ = gen i := congrArg gen (Fin.ext first).symm
  · have second : i.val = 1 := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt)
      (Nat.pos_of_ne_zero first)
    calc
      val G gen (enlarge W) (generatorIndex r i) =
          val G gen (enlarge W) (Fin.last (r+1)) := by
        unfold generatorIndex
        rw [ite_eq_right first]
      _ = gen one := by
        unfold val
        rw [second_word]
        exact G.mul_one _
      _ = gen i := congrArg gen (Fin.ext second).symm

/-- Explicitly spelling the two original letters repairs the generation
failure of an arbitrary evaluated local-action dictionary. -/
theorem signed_generate (j : Reduce.Separating G gen K) (W : Dictionary 2 r) :
    CosetWords.SignedGenerates G (val G gen (enlarge W)) := by
  intro g
  obtain ⟨w,rfl⟩ := j.generated g
  let word := w.map (fun l => (generatorIndex r l.1,l.2))
  refine ⟨word,?_⟩
  dsimp only [word]
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    cases b with
    | true =>
      change G.mul (val G gen (enlarge W) (generatorIndex r i)) _ = G.mul (gen i) _
      rw [generator_value,ih]
    | false =>
      change G.mul (G.inv (val G gen (enlarge W) (generatorIndex r i))) _ =
        G.mul (G.inv (gen i)) _
      rw [generator_value,ih]

theorem positive (W : Dictionary 2 r) (nonzero : ∀ i, 0 < (W i).length) :
    ∀ i, 0 < (enlarge W i).length := by
  intro i
  rcases Coord.split i with rfl | ⟨j,rfl⟩
  · rw [second_word]
    exact Nat.zero_lt_succ 0
  rcases Coord.split j with rfl | ⟨k,rfl⟩
  · rw [first_word]
    exact Nat.zero_lt_succ 0
  rw [old_word]
  exact nonzero k

/-- Explicit padding letters at the two appended one-letter entries. -/
theorem apart (W : Dictionary 2 r) :
    LeafWords.Apart (enlarge W) (Fin.last r).castSucc (Fin.last (r+1)) := by
  refine ⟨zero,one,[],[],first_word W,second_word W,?_⟩
  intro eq
  have valueEq := congrArg Fin.val eq
  exact Nat.noConfusion valueEq

end SWP.RootLetters
