import DFA.Transfer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.MinMax

/-!
# Exhaustive search for a pair at a prescribed length
-/

/-! A finite search for the least state count separating an equal-length
pair. Only the proof of completeness uses arbitrary state types. -/
namespace DFA.Search
open Function
variable {k m n : ℕ} {u v : Word}

/-- On identical words this test always succeeds. -/
def agrees (k : ℕ) (u v : Word) : Bool :=
  decide (∀ t : Table (Fin k), ∀ x, run t x u = run t x v)

theorem agrees_iff : agrees k u v = true ↔ TransformationLaw k u v := by
  rw [agrees,decide_eq_true_eq]
  refine ⟨?_,fun h => h _ (Fintype.card_fin k).le⟩
  intro ok E _ small t x
  letI : Nonempty E := ⟨x⟩
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (small.trans_eq (Fintype.card_fin k).symm)
  let f : Table (Fin k) := fun a j => e (t a (invFun e j))
  have comp (w : Word) (y : E) : run f (e y) w = e (run t y w) := by
    induction w generalizing y with
    | nil => rfl
    | cons b w ih =>
      rw [run_cons,run_cons]
      change run f (e (t b (invFun e (e y)))) w = _
      rw [leftInverse_invFun e.injective y,ih]
  apply e.injective
  rw [← comp,← comp,ok f]

lemma down (h : TransformationLaw k u v) (le : m≤k) : TransformationLaw m u v :=
  fun E _ ok => h E (ok.trans le)

/-- Stop at the first separating size. If all tests pass, return the upper endpoint. -/
def first (u v : Word) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel+1 => if agrees start u v then first u v (start+1) fuel else start

lemma start_le (u v : Word) (i d : ℕ) : i ≤ first u v i d := by
  induction d generalizing i with
  | zero => exact le_rfl
  | succ d ih =>
    rw [first]
    split
    · exact (Nat.le_succ i).trans (ih _)
    · exact le_rfl

lemma first_iff {i d : ℕ} (l : i≤k) (r : k<i+d) :
    k < first u v i d ↔ TransformationLaw k u v := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [first]
    split
    next h =>
      obtain rfl | lt := l.eq_or_lt
      · exact iff_of_true (start_le _ _ _ _) (agrees_iff.mp h)
      · exact ih lt (by omega)
    next h =>
      exact iff_of_false (by omega) (fun law => h (agrees_iff.mpr (down law l)))

def price (u v : Word) : ℕ := first u v 0 (2*(u.length+1)+1)

open Classical

lemma separates (n : ℕ) : ¬Hard (separationNumber n) n :=
  Nat.find_spec (separates_all n)

lemma cap (n : ℕ) : separationNumber n ≤ 2*(n+1) :=
  Nat.find_min' (separates_all n) (trie_bound n)

lemma hard_of_law (ne : u≠v) (a : u.length=n) (b : v.length=n)
    (law : TransformationLaw k u v) : Hard k n := by
  refine ⟨u,v,ne,a,b,?_⟩
  intro E _ small t x final
  rw [law E small]

lemma price_le (ne : u≠v) (a : u.length=n) (b : v.length=n) :
    price u v ≤ separationNumber n := by
  by_contra! high
  have h := first_iff (u:=u) (v:=v) (d:=2*(u.length+1)+1) (Nat.zero_le (separationNumber n))
    (by have := cap n; omega)
  exact separates n (hard_of_law ne a b (h.mp high))

theorem price_iff (ne : u≠v) (a : u.length=v.length) :
    k < price u v ↔ TransformationLaw k u v := by
  by_cases h : k≤2*(u.length+1)
  · exact first_iff (Nat.zero_le k) (by omega)
  have endAt := (price_le ne rfl a.symm).trans (cap _)
  refine iff_of_false (by omega) ?_
  intro law
  exact trie_bound u.length (hard_of_law ne rfl a.symm (down law (by omega)))

theorem price_minimal (ne : u≠v) (a : u.length=v.length) :
    IsLeast {k : ℕ | ¬ TransformationLaw k u v} (price u v) := by
  refine ⟨fun h => (lt_irrefl _) ((price_iff ne a).mpr h),?_⟩
  intro k h
  exact le_of_not_gt (fun lt => h ((price_iff ne a).mp lt))

end DFA.Search

/-! Search over equal-length pairs using only their least separating state counts. -/
namespace DFA.Search
variable {n k : ℕ} {u v : Word}

/-- Lexicographic order, false before true. -/
def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

lemma mem_words : u ∈ words n ↔ u.length=n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    cases u with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

def pairs (n : ℕ) : List (Word × Word) :=
  (words n ×ˢ words n).filter (fun p => p.1 != p.2)

lemma mem_pairs : (u,v) ∈ pairs n ↔ u≠v ∧ u.length=n ∧ v.length=n := by
  simp only [pairs,List.mem_filter,List.mem_product,mem_words,bne_iff_ne]
  tauto

lemma exists_pair (h : 0<n) : pairs n ≠ [] := by
  have d : List.replicate n false ≠ List.replicate n true := by
    simp [List.replicate_inj,h.ne']
  have m := mem_pairs.mpr ⟨d,List.length_replicate,List.length_replicate⟩
  exact List.ne_nil_of_mem m

def value (p : Word × Word) : ℕ := price p.1 p.2

def worst (n : ℕ) : Word × Word :=
  ((pairs n).argmax value).getD ([],[])

lemma worst_mem (pos : 0<n) : worst n ∈ (pairs n).argmax value := by
  have ne : (pairs n).argmax value ≠ none := mt List.argmax_eq_none.mp (exists_pair pos)
  unfold worst
  cases t : (pairs n).argmax value with
  | none => contradiction
  | some p => rfl

theorem worst_valid (h : 0<n) :
    (worst n).1≠(worst n).2 ∧ (worst n).1.length=n ∧ (worst n).2.length=n :=
  mem_pairs.mp (List.argmax_mem (worst_mem h))

theorem worst_value (h : 0<n) : value (worst n)=separationNumber n := by
  obtain ⟨ne,a,b⟩ := worst_valid h
  apply le_antisymm (price_le ne a b)
  by_contra! small
  obtain ⟨u,v,d,lu,lv,law⟩ := separation_iff.mp small
  have hard : TransformationLaw (value (worst n)) u v := by
    intro E _ le t x
    exact (law E le t x {run t x v}).mpr (Set.mem_singleton _)
  exact (Nat.not_lt_of_ge (List.le_of_mem_argmax
    (mem_pairs.mpr ⟨d,lu,lv⟩) (worst_mem h))) ((price_iff d (lu.trans lv.symm)).mpr hard)

theorem worst_law (h : 0<n) (small : k < separationNumber n) :
    TransformationLaw k (worst n).1 (worst n).2 := by
  obtain ⟨ne,a,b⟩ := worst_valid h
  rw [← worst_value h] at small
  exact (price_iff ne (a.trans b.symm)).mp small

end DFA.Search
