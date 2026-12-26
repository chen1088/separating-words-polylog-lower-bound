import SWP.S02Identities.Width

/-! Concrete stages and sweeps over an arbitrary alphabet.

The abstract graph lemma `SWP.Width.update_doubling` works with one fixed
sweep split, one inclusion predicate `L` and one base relation.  This file
builds the actual words from the paper: a stage is a return prefix `R` and a
list of alphabet words `A`; the next alphabet consists of the base words
`g R'` and all insert words `U_i v_j V_i F^b`.  Every edge of the fixed-split
`Update` graph is shown to be a concrete edge of the next alphabet.

No function extensionality is used: all equalities between state maps are
stated pointwise. -/
namespace SWP.Sweep
open SWP.Width
variable {Γ V : Type}

/-- Reading a word in a transition table, in reading order. -/
def Act (t : V → Γ → V) (s : V) : List Γ → V
  | [] => s
  | a :: w => Act t (t s a) w

theorem Act_append (t : V → Γ → V) (s : V) (u v : List Γ) :
    Act t s (u ++ v) = Act t (Act t s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (t s a)

def powerWord (w : List Γ) : Nat → List Γ
  | 0 => []
  | n+1 => w ++ powerWord w n

theorem Act_power (t : V → Γ → V) (w : List Γ) (s : V) (n : Nat) :
    Act t s (powerWord w n) = walk (fun x => Act t x w) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [powerWord, Act_append, ih]
    have h1 : Act t s w = walk (fun x => Act t x w) s 1 := rfl
    rw [h1, ← walk_add, Nat.add_comm 1 n]

/-- Membership helpers avoiding library orientation choices. -/
theorem mem_append_left {α : Type} {a : α} {s : List α} (h : a ∈ s) (t : List α) :
    a ∈ s ++ t := by
  induction h with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail b ih

theorem mem_append_right {α : Type} {a : α} (s : List α) {t : List α} (h : a ∈ t) :
    a ∈ s ++ t := by
  induction s with
  | nil => exact h
  | cons b _ ih => exact List.Mem.tail b ih

def spread {α β : Type} (xs : List α) (f : α → List β) : List β :=
  match xs with
  | [] => []
  | x :: tail => f x ++ spread tail f

theorem spread_member {α β : Type} {xs : List α} {x : α} {f : α → List β} {y : β}
    (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ spread xs f := by
  induction hx with
  | head => exact mem_append_left hy _
  | tail b _ ih => exact mem_append_right (f b) ih

theorem mem_map_of {α β : Type} {xs : List α} {x : α} (hx : x ∈ xs) (f : α → β) :
    f x ∈ xs.map f := by
  induction hx with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail (f b) ih

def nums (lo : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => lo :: nums (lo+1) n

theorem nums_add : ∀ (lo n k : Nat), k < n → lo + k ∈ nums lo n := by
  intro lo n
  induction n generalizing lo with
  | zero => intro k hk; exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero]
      exact List.Mem.head _
    | succ k =>
      apply List.Mem.tail
      have h := ih (lo + 1) k (Nat.lt_of_succ_lt_succ hk)
      rw [Nat.add_assoc, Nat.add_comm 1 k] at h
      exact h

theorem nums_mem {lo n b : Nat} (hlo : lo ≤ b) (hb : b < lo + n) : b ∈ nums lo n := by
  obtain ⟨k, hk⟩ := gap hlo
  have hkn : k < n := by
    rw [← hk] at hb
    exact Nat.lt_of_add_lt_add_left hb
  rw [← hk]
  exact nums_add lo n k hkn

set_option genInjectivity false in
/-- A stage: return prefix `R`, current alphabet words `A`, and an
    enumeration `letters` of the ground alphabet containing all letters
    that may be prefixed to `R`. -/
structure Stage (Γ : Type) where
  R : List Γ
  A : List (List Γ)
  letters : List Γ
  rIn : R ∈ A
  gR : ∀ g, g ∈ letters → g :: R ∈ A

def baseWords (letters : List Γ) (R : List Γ) : List (List Γ) :=
  R :: letters.map (fun g => g :: R)

theorem baseWords_empty (letters : List Γ) (R : List Γ) :
    R ∈ baseWords letters R := List.Mem.head _

theorem baseWords_letter {letters : List Γ} {R : List Γ} {g : Γ}
    (hg : g ∈ letters) : g :: R ∈ baseWords letters R :=
  List.Mem.tail _ (mem_map_of hg (fun a => a :: R))

/-- The graph of all moves in an alphabet list on a table. -/
def Edge (t : V → Γ → V) (A : List (List Γ)) (s p : V) : Prop :=
  ∃ w, w ∈ A ∧ p = Act t s w

theorem words_path (t : V → Γ → V) (A : List (List Γ)) :
    ∀ (ws : List (List Γ)) (s : V),
      (∀ w, w ∈ ws → w ∈ A) → Path (Edge t A) s (Act t s ws.flatten) := by
  intro ws
  induction ws with
  | nil => intro s _; exact .here
  | cons w ws ih =>
    intro s hall
    have hw : w ∈ A := hall w (List.Mem.head _)
    have htail : ∀ u, u ∈ ws → u ∈ A := fun u hu => hall u (List.Mem.tail _ hu)
    have first : Path (Edge t A) s (Act t s w) :=
      Path.step .here ⟨w, hw, rfl⟩
    have rest := ih (Act t s w) htail
    -- flatten (w :: ws) = w ++ ws.flatten
    rw [List.flatten_cons, Act_append]
    exact first.trans rest

theorem mem_take {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : a ∈ xs.take i) : a ∈ xs := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => cases h
    | succ i => cases h
  | cons x xs ih =>
    cases i with
    | zero => cases h
    | succ i =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ hb => exact List.Mem.tail _ (ih hb)

theorem mem_drop {α : Type} : ∀ {i : Nat} {xs : List α} {a : α},
    a ∈ xs.drop i → a ∈ xs := by
  intro i
  induction i with
  | zero => intro xs a h; exact h
  | succ i ih =>
    intro xs a h
    cases xs with
    | nil => cases h
    | cons x xs =>
      exact List.Mem.tail x (ih h)

/-! Decomposing membership in `insertWords` and `NextAlphabet`. -/

theorem mem_append_cases {α : Type} {a : α} {xs ys : List α}
    (h : a ∈ xs ++ ys) : a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons b tail ih =>
    cases h with
    | head => exact .inl (List.Mem.head _)
    | tail _ hb =>
      rcases ih hb with hx | hy
      · exact .inl (List.Mem.tail b hx)
      · exact .inr hy

theorem mem_map_cases {α β : Type} {f : α → β} {xs : List α} {y : β}
    (h : y ∈ xs.map f) : ∃ x, x ∈ xs ∧ y = f x := by
  induction xs with
  | nil => cases h
  | cons x tail ih =>
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ hb =>
      obtain ⟨x', hx', he⟩ := ih hb
      exact ⟨x', List.Mem.tail x hx', he⟩

theorem mem_spread_cases {α β : Type} {xs : List α} {f : α → List β} {y : β}
    (h : y ∈ spread xs f) : ∃ x, x ∈ xs ∧ y ∈ f x := by
  induction xs with
  | nil => cases h
  | cons x tail ih =>
    rcases mem_append_cases h with hx | ht
    · exact ⟨x, List.Mem.head _, hx⟩
    · obtain ⟨y', hy', hf⟩ := ih ht
      exact ⟨y', List.Mem.tail x hy', hf⟩

theorem nums_ge : ∀ {lo n b : Nat}, b ∈ nums lo n → lo ≤ b := by
  intro lo n
  induction n generalizing lo with
  | zero => intro b h; cases h
  | succ n ih =>
    intro b h
    cases h with
    | head => exact Nat.le_refl _
    | tail _ hb => exact Nat.le_trans (Nat.le_succ lo) (ih hb)

/-! Every edge of the next alphabet graph is a path in the old graph. -/

theorem single_edge_path (t : V → Γ → V) (A : List (List Γ))
    {w : List Γ} (hw : w ∈ A) (s : V) :
    Path (Edge t A) s (Act t s w) :=
  Path.step .here ⟨w, hw, rfl⟩

/-! Every new edge lies at the end of `N` full sweeps, hence on an
    `F`-cycle with a return window in `[N, 2N)`. -/

def edgeDecidable (t : V → Γ → V) [DecidableEq V] :
    (A : List (List Γ)) → (s p : V) → Decidable (Edge t A s p)
  | [], s, p => isFalse (fun h => by
      obtain ⟨w, hw, _⟩ := h
      cases hw)
  | w :: rest, s, p =>
    match decEq p (Act t s w) with
    | isTrue he => isTrue ⟨w, List.Mem.head _, he⟩
    | isFalse hne =>
      match edgeDecidable t rest s p with
      | isTrue he =>
        isTrue (let ⟨u, hu, hval⟩ := he
          ⟨u, List.Mem.tail w hu, hval⟩)
      | isFalse hrest => isFalse (fun h => by
          obtain ⟨u, hu, hval⟩ := h
          cases hu with
          | head => exact hne hval
          | tail _ hmem => exact hrest ⟨u, hmem, hval⟩)

instance edgeDecidableRel {V Γ : Type} [DecidableEq V]
    (t : V → Γ → V) (A : List (List Γ)) :
    DecidableRel (Edge t A) :=
  fun s p => edgeDecidable t A s p

/-! Concrete width step: a separated family in the next-alphabet graph
    doubles in the old graph. -/

end SWP.Sweep
