import SWP.Foundations.Words

/-! Finite enumerations with pointwise coverage: no equality of functions. -/
namespace SWP.Catalog
variable {A B : Type}

private theorem left {a : A} {s : List A} (h : a ∈ s) (t : List A) : a ∈ s ++ t := by
  induction h with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail b ih

private theorem right {a : A} {t : List A} (s : List A) (h : a ∈ t) : a ∈ s ++ t := by
  induction s with
  | nil => exact h
  | cons b _ ih => exact List.Mem.tail b ih

def expand (xs : List A) (f : A → List B) : List B :=
  match xs with
  | [] => []
  | x :: tail => f x ++ expand tail f

theorem member {xs : List A} {x : A} {f : A → List B} {y : B}
    (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ expand xs f := by
  induction hx with
  | head => exact left hy _
  | tail b _ ih => exact right (f b) ih

def up {n : Nat} (p : Fin n) : Fin (n+1) := ⟨p.val, Nat.le_succ_of_le p.isLt⟩

def points : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => ⟨n, Nat.lt_succ_self n⟩ :: expand (points n) (fun i => [up i])

theorem point {n : Nat} (i : Fin n) : i ∈ points n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ i.isLt).elim
  | succ n ih =>
    rw [points]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl e =>
      have ei : i = ⟨n,Nat.lt_succ_self n⟩ := Fin.ext e
      rw [ei]
      exact List.Mem.head _
    | inr h =>
      apply List.Mem.tail
      exact member (f := fun i : Fin n => [up i]) (ih ⟨i.val,h⟩) (List.Mem.head [])

def snoc {n : Nat} (v : Fin n → A) (a : A) (i : Fin (n+1)) : A :=
  if hi : i.val < n then v ⟨i.val,hi⟩ else a

def vectors (xs : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [fun i => (Nat.not_lt_zero _ i.isLt).elim]
  | n+1 => expand (vectors xs n) fun v => expand xs fun a => [snoc v a]

theorem vector {xs : List A} (cover : ∀ a, a ∈ xs) {n : Nat} (u : Fin n → A) :
    ∃ v, v ∈ vectors xs n ∧ ∀ i, v i = u i := by
  induction n with
  | zero =>
    rw [vectors]
    exact ⟨_, List.Mem.head [], fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  | succ n ih =>
    let last := (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1))
    obtain ⟨v,hv,eq⟩ := ih (fun i => u (up i))
    refine ⟨snoc v (u last), ?_, ?_⟩
    · rw [vectors]
      apply member hv
      exact member (f := fun a => [snoc v a]) (cover (u last)) (List.Mem.head [])
    · intro i
      unfold snoc
      by_cases h : i.val < n
      · rw [dite_eq_left h]
        exact eq ⟨i.val,h⟩
      · rw [dite_eq_right h]
        exact congrArg u (Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_lt_succ i.isLt)))

theorem agree_run {k : Nat} {s t : Table (Fin k)} (h : ∀ i a, s i a = t i a)
    (p : Fin k) (w : Word) : run s p w = run t p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => rw [run, run, h, ih]
end SWP.Catalog
