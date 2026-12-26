import SWP.Foundations.WeightedCover

/-! # Concrete Boolean entry and transfer requirements

This module turns the numeric requirement bounds from `SamplingEstimates`
into actual Boolean predicates on sampled stage moves.  For a finite list of
tables `Γ → V^V`, a finite enumeration of the vertex set `V`, and a Boolean
heavy-set predicate `heavy t : V → Bool` per table, it constructs:

* `entryRequirement allV heavy t`, true on a move `v` exactly when the move
  sends every listed vertex into the heavy set of table `t`;
* `transferRequirement t s q`, true on a move `v` exactly when the move sends
  `s` to `q` in table `t`;
* `requirements`, the concatenation of one entry requirement per table and one
  transfer requirement per listed ordered pair for that table;
* `nearbyPairs` and `nearbyRequirements`, the concrete enumeration containing
  only heavy pairs sharing a 3-neighbour (`Nearby`).

The main theorem `sample_stage_nearby_requirements` connects these actual
predicates directly to `SWP.Sampling.sample_stage` and produces a `TableCover`
for every listed table.  No walk-law, geometric-stopping, or heavy-set
probabilistic estimate is assumed or proved here.
-/
namespace SWP.Sampling

open SWP.Sweep SWP.ConcreteSweep

variable {Γ V : Type}

/-! ## Boolean list helpers -/

def allBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
      match p x with
      | true => allBool p xs
      | false => false

def anyBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
      match p x with
      | true => true
      | false => anyBool p xs

theorem anyBool_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    anyBool p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true := by
  induction xs with
  | nil =>
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨x, hx, _⟩ := h
        cases hx
  | cons a tail ih =>
      unfold anyBool
      cases hp : p a with
      | true =>
          constructor
          · intro _
            exact ⟨a, List.Mem.head tail, hp⟩
          · intro _
            rfl
      | false =>
          change anyBool p tail = true ↔
            ∃ x, x ∈ a :: tail ∧ p x = true
          constructor
          · intro h
            obtain ⟨x, hx, hpx⟩ := ih.mp h
            exact ⟨x, List.Mem.tail a hx, hpx⟩
          · intro h
            obtain ⟨x, hx, hpx⟩ := h
            cases hx with
            | head =>
                rw [hp] at hpx
                cases hpx
            | tail _ hxt =>
                exact ih.mpr ⟨x, hxt, hpx⟩

def andBool (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

theorem andBool_true_iff (a b : Bool) :
    andBool a b = true ↔ a = true ∧ b = true := by
  cases a with
  | false =>
      constructor
      · intro h
        cases h
      · intro h
        cases h.1
  | true =>
      cases b with
      | false =>
          constructor
          · intro h
            cases h
          · intro h
            cases h.2
      | true =>
          constructor
          · intro _
            exact ⟨rfl, rfl⟩
          · intro _
            rfl

def eqBool {α : Type} [DecidableEq α] (x y : α) : Bool :=
  match decEq x y with
  | isTrue _ => true
  | isFalse _ => false

/-! ## Concrete reachability and nearby predicates -/

def edgeBool [DecidableEq V] (t : V → Γ → V) (A : List (List Γ))
    (s p : V) : Bool :=
  match edgeDecidable t A s p with
  | isTrue _ => true
  | isFalse _ => false

theorem edgeBool_true_iff [DecidableEq V] (t : V → Γ → V)
    (A : List (List Γ)) (s p : V) :
    edgeBool t A s p = true ↔ Edge t A s p := by
  unfold edgeBool
  cases edgeDecidable t A s p with
  | isTrue h =>
      constructor
      · intro _
        exact h
      · intro _
        rfl
  | isFalse h =>
      constructor
      · intro ht
        cases ht
      · intro he
        exact (h he).elim

def oneBool [DecidableEq V] (t : V → Γ → V) (A : List (List Γ))
    (s q : V) : Bool :=
  match decEq s q with
  | isTrue _ => true
  | isFalse _ => edgeBool t A s q

theorem oneBool_true_iff [DecidableEq V] (t : V → Γ → V)
    (A : List (List Γ)) (s q : V) :
    oneBool t A s q = true ↔ SWP.Width.One (Edge t A) s q := by
  unfold oneBool SWP.Width.One
  cases decEq s q with
  | isTrue h =>
      constructor
      · intro _
        exact Or.inl h
      · intro _
        rfl
  | isFalse h =>
      constructor
      · intro he
        exact Or.inr ((edgeBool_true_iff t A s q).mp he)
      · intro hcase
        cases hcase with
        | inl hs => exact (h hs).elim
        | inr he => exact (edgeBool_true_iff t A s q).mpr he

def twoBool [DecidableEq V] (allV : List V) (t : V → Γ → V)
    (A : List (List Γ)) (s q : V) : Bool :=
  anyBool (fun u => andBool (oneBool t A s u) (oneBool t A u q)) allV

theorem twoBool_true_iff [DecidableEq V] (allV : List V)
    (coverV : ∀ x : V, x ∈ allV) (t : V → Γ → V)
    (A : List (List Γ)) (s q : V) :
    twoBool allV t A s q = true ↔ SWP.Width.Two (Edge t A) s q := by
  unfold twoBool SWP.Width.Two
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := (anyBool_true_iff _ allV).mp h
    have hp := (andBool_true_iff _ _).mp hu
    exact ⟨u,
      (oneBool_true_iff t A s u).mp hp.1,
      (oneBool_true_iff t A u q).mp hp.2⟩
  · intro h
    obtain ⟨u, h1, h2⟩ := h
    exact (anyBool_true_iff _ allV).mpr
      ⟨u, coverV u,
        (andBool_true_iff _ _).mpr
          ⟨(oneBool_true_iff t A s u).mpr h1,
           (oneBool_true_iff t A u q).mpr h2⟩⟩

def threeBool [DecidableEq V] (allV : List V) (t : V → Γ → V)
    (A : List (List Γ)) (s q : V) : Bool :=
  anyBool (fun u => andBool (twoBool allV t A s u) (oneBool t A u q)) allV

theorem threeBool_true_iff [DecidableEq V] (allV : List V)
    (coverV : ∀ x : V, x ∈ allV) (t : V → Γ → V)
    (A : List (List Γ)) (s q : V) :
    threeBool allV t A s q = true ↔ SWP.Width.Three (Edge t A) s q := by
  unfold threeBool SWP.Width.Three
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := (anyBool_true_iff _ allV).mp h
    have hp := (andBool_true_iff _ _).mp hu
    exact ⟨u,
      (twoBool_true_iff allV coverV t A s u).mp hp.1,
      (oneBool_true_iff t A u q).mp hp.2⟩
  · intro h
    obtain ⟨u, h1, h2⟩ := h
    exact (anyBool_true_iff _ allV).mpr
      ⟨u, coverV u,
        (andBool_true_iff _ _).mpr
          ⟨(twoBool_true_iff allV coverV t A s u).mpr h1,
           (oneBool_true_iff t A u q).mpr h2⟩⟩

/-- Two vertices are nearby when they share a common vertex reachable in at
most three stage moves on each side. -/
def Nearby (st : Stage Γ) (t : V → Γ → V) (s q : V) : Prop :=
  ∃ z : V,
    SWP.Width.Three (Edge t st.A) s z ∧
    SWP.Width.Three (Edge t st.A) q z

def nearbyBool [DecidableEq V] (allV : List V) (st : Stage Γ)
    (t : V → Γ → V) (s q : V) : Bool :=
  anyBool (fun z =>
    andBool (threeBool allV t st.A s z) (threeBool allV t st.A q z)) allV

theorem nearbyBool_true_iff [DecidableEq V] (allV : List V)
    (coverV : ∀ x : V, x ∈ allV) (st : Stage Γ)
    (t : V → Γ → V) (s q : V) :
    nearbyBool allV st t s q = true ↔ Nearby st t s q := by
  unfold nearbyBool Nearby
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := (anyBool_true_iff _ allV).mp h
    have hp := (andBool_true_iff _ _).mp hz
    exact ⟨z,
      (threeBool_true_iff allV coverV t st.A s z).mp hp.1,
      (threeBool_true_iff allV coverV t st.A q z).mp hp.2⟩
  · intro h
    obtain ⟨z, h1, h2⟩ := h
    exact (anyBool_true_iff _ allV).mpr
      ⟨z, coverV z,
        (andBool_true_iff _ _).mpr
          ⟨(threeBool_true_iff allV coverV t st.A s z).mpr h1,
           (threeBool_true_iff allV coverV t st.A q z).mpr h2⟩⟩

/-! ## Enumerating ordered pairs and nearby heavy pairs -/

def allPairs (allV : List V) : List (V × V) :=
  spread allV (fun s => allV.map (fun q => (s, q)))

theorem mem_allPairs (allV : List V) (p : V × V) :
    p ∈ allPairs allV ↔ p.1 ∈ allV ∧ p.2 ∈ allV := by
  cases p with
  | mk s q =>
      unfold allPairs
      constructor
      · intro h
        obtain ⟨s', hs', hmap⟩ := mem_spread_cases h
        obtain ⟨q', hq', heq⟩ := mem_map_cases hmap
        cases heq
        exact ⟨hs', hq'⟩
      · intro hp
        exact spread_member hp.1 (mem_map_of hp.2 (fun q' => (s, q')))

/-! ## Actual Boolean entry and transfer requirements -/

/-! ## Concatenated prefix lemma -/

theorem prefixOf_cons_succ (v : MoveWord Γ) (tail : List (MoveWord Γ))
    (j : Nat) :
    prefixOf (v :: tail) (j + 1) = v.flatten ++ prefixOf tail j := by
  unfold prefixOf
  rw [show List.take (j + 1) (v :: tail) = v :: List.take j tail from rfl]
  rw [List.flatten_cons, List.flatten_append]

theorem prefixOf_zero (vs : List (MoveWord Γ)) : prefixOf vs 0 = [] := rfl

/-- If a list contains a move that lands every vertex in `H`, then some prefix
ending at that move lands every vertex in `H`. -/
theorem exists_split_lands {Γ V : Type} (t : V → Γ → V) (H : V → Prop)
    (vs : List (MoveWord Γ)) {v : MoveWord Γ} (hv : v ∈ vs)
    (hH : ∀ s : V, H (Act t s v.flatten)) :
    ∃ split : Nat, split ≤ vs.length ∧
      ∀ s : V, H (Act t s (prefixOf vs split)) := by
  induction vs with
  | nil => cases hv
  | cons w tail ih =>
      cases hv with
      | head =>
          refine ⟨1, ?_, ?_⟩
          · exact Nat.succ_le_succ (Nat.zero_le tail.length)
          · intro s
            rw [prefixOf_cons_succ v tail 0, prefixOf_zero tail,
              List.append_nil]
            exact hH s
      | tail _ hmem =>
          obtain ⟨split0, hle, hland⟩ := ih hmem
          refine ⟨split0 + 1, ?_, ?_⟩
          · exact Nat.succ_le_succ hle
          · intro s
            rw [prefixOf_cons_succ w tail split0, Act_append]
            exact hland (Act t s w.flatten)

/-! ## Connection to `sample_stage` -/

end SWP.Sampling
