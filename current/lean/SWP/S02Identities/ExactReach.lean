import SWP.S02Identities.Width

/-! # Reachability and strong components on finite graphs

Use the intermediate-vertex recurrence for transitive closure. The proof
of completeness shows transitivity at every processed vertex, so no bound
on the length of a given path has to be assumed.
-/
namespace SWP.Exact
open SWP.Width
variable {V : Type} {E : V → V → Prop} {s t : V}

def via (E : V → V → Prop) : List V → V → V → Prop
  | [], x, y => One E x y
  | p::ps, x, y => via E ps x y ∨ (via E ps x p ∧ via E ps p y)

theorem via_path {ps : List V} (h : via E ps s t) : Path E s t := by
  induction ps generalizing s t with
  | nil => exact One.path h
  | cons p ps ih =>
    rcases h with old | ⟨left,right⟩
    · exact ih old
    · exact (ih left).trans (ih right)

theorem via_one (ps : List V) (h : One E s t) : via E ps s t := by
  induction ps with
  | nil => exact h
  | cons _ _ ih => exact .inl ih

theorem via_trans {ps : List V} {z : V} (hz : z ∈ ps)
    (a : via E ps s z) (b : via E ps z t) : via E ps s t := by
  induction ps generalizing s t with
  | nil => cases hz
  | cons p ps ih =>
    cases hz with
    | head =>
      right
      exact ⟨a.elim (fun h => h) (fun h => h.1),b.elim (fun h => h) (fun h => h.2)⟩
    | tail _ hz =>
      rcases a with left | ⟨l₁,l₂⟩ <;> rcases b with right | ⟨r₁,r₂⟩
      · exact .inl (ih hz left right)
      · exact .inr ⟨ih hz left r₁,r₂⟩
      · exact .inr ⟨l₁,ih hz l₂ right⟩
      · exact .inr ⟨l₁,r₂⟩

theorem via_iff {ps : List V} (all : ∀ x, x ∈ ps) : via E ps s t ↔ Path E s t := by
  refine ⟨via_path,?_⟩
  intro h
  induction h with
  | here => exact via_one ps (.inl rfl)
  | step _ edge ih => exact via_trans (all _) ih (via_one ps (.inr edge))

@[instance_reducible] def via_dec (E : V → V → Prop) [DecidableEq V] [DecidableRel E] :
    (ps : List V) → DecidableRel (via E ps)
  | [], x, y => inferInstanceAs (Decidable (x = y ∨ E x y))
  | p::ps, x, y => by
      letI : DecidableRel (via E ps) := via_dec E ps
      exact inferInstanceAs (Decidable (via E ps x y ∨ (via E ps x p ∧ via E ps p y)))

def path_dec (E : V → V → Prop) [DecidableEq V] [DecidableRel E]
    (ps : List V) (all : ∀ x, x ∈ ps) (s t : V) : Decidable (Path E s t) :=
  match via_dec E ps s t with
  | .isTrue h => .isTrue (via_path h)
  | .isFalse h => .isFalse fun path => h ((via_iff all).mpr path)

private def all_list {A : Type} (P : A → Prop) (test : DecidablePred P) :
    (xs : List A) → Decidable (∀ x ∈ xs, P x)
  | [] => .isTrue fun _ h => by cases h
  | x::xs =>
    match test x, all_list P test xs with
    | .isFalse h, _ => .isFalse fun a => h (a x (.head _))
    | .isTrue _, .isFalse h => .isFalse fun a => h (fun y hy => a y (.tail x hy))
    | .isTrue hx, .isTrue hs => .isTrue fun y hy => by
      cases hy with
      | head => exact hx
      | tail _ hm => exact hs _ hm

def all_fin {n : Nat} (P : Fin n → Prop) (test : DecidablePred P) : Decidable (∀ i, P i) :=
  match all_list P test (Catalog.points n) with
  | .isTrue h => .isTrue fun i => h i (Catalog.point _)
  | .isFalse h => .isFalse fun a => h (fun i _ => a i)

def separated_dec {m n : Nat} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (f : Fin m → Fin n) : Decidable (Separated E f) := by
  letI : DecidableRel (Path E) := path_dec E (Catalog.points n) (@Catalog.point n)
  letI : DecidableRel (One E) := fun x y => inferInstanceAs (Decidable (x = y ∨ E x y))
  letI : Decidable (∀ i j, Together E (f i) (f j)) :=
    all_fin _ fun i => all_fin _ fun j => inferInstanceAs
      (Decidable (Path E (f i) (f j) ∧ Path E (f j) (f i)))
  letI : Decidable (∀ i j, One E (f i) (f j) → One E (f j) (f i) → i = j) :=
    all_fin _ fun _ => all_fin _ fun _ => inferInstance
  unfold Separated
  infer_instance

end SWP.Exact
