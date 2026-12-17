import DFA.LocalMoves
import Mathlib.Data.Nat.Log

/-!
# A common return word from the pair automaton
-/

namespace DFA
noncomputable section
open Finset
open Classical

variable {E : Type} {t : Table E} {S C : Finset E}
  {x y : E} {u : Word}

def out (t : Table E) (S : Finset E) (u : Word) := S.image fun x => run t x u

lemma mem_out : y ∈ out t S u ↔ ∃ x ∈ S, run t x u = y := mem_image

lemma belongs (t : Table E) (u : Word) (h : x ∈ S) : run t x u ∈ out t S u :=
  mem_out.mpr ⟨x,h,rfl⟩

lemma out_mono (t : Table E) (u : Word) (h : S ⊆ C) : out t S u ⊆ out t C u :=
  Finset.image_mono _ h

def Onto (t : Table E) (G : Finset Word) (S : Finset E) :=
  ∀ w ∈ G, out t S w = S

end
end DFA

/-!
Return to the original binary tables. A finite self-map of a set is a
permutation exactly when it acts onto that set. The same W must work
on all the tables and for each of the three indicated words.
-/
namespace DFA
noncomputable section
open Finset
open Classical

def Regularizes {E : Type} [Fintype E] (t : Table E) (W : Word) :=
  Onto t (marks W) (out t univ W)

def Universal (k : ℕ) (W : Word) :=
  ∀ (E : Type) [Fintype E], Fintype.card E ≤ k → ∀ t : Table E, Regularizes t W

variable {E D : Type} [Fintype E] [Fintype D] {t : Table E} {A : Finset Word}
  {W w : Word} {k r : ℕ}

lemma ends_in (t : Table E) (S : Finset E) (h : w ∈ marks W) :
    out t S w ⊆ out t univ W := by
  rcases mem_marks.mp h with rfl|⟨a,rfl⟩
  · exact out_mono _ _ (subset_univ _)
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_out.mp hy
    exact belongs t W (mem_univ (t a x))

/-- Each state carries the position of a second run on the same input. -/
def pairTable {E : Type} (t : Table E) : Table (E × E) :=
  fun a z => (t a z.1, t a z.2)

omit [Fintype E] in
lemma run_pairTable (t : Table E) (x y : E) (u : Word) :
    run (pairTable t) (x,y) u = (run t x u, run t y u) := by
  induction u generalizing x y with
  | nil => rfl
  | cons a u ih => exact ih (t a x) (t a y)

/- A pair in a closed component can always return. A merged pair cannot
    return to two distinct states. -/
omit [Fintype E] in
lemma pair_never_merges {x y : E} (h : Inside (pairTable t) A (x,y))
    (b : Built (acts A) w) (e : run t x w = run t y w) : x = y := by
  obtain ⟨C,hC,hxy⟩ := h
  obtain ⟨u,_,ret⟩ := hC.edge _ (hC.keep b hxy) _ hxy
  rw [run_pairTable,run_pairTable,e] at ret
  exact (congrArg Prod.fst ret).symm.trans (congrArg Prod.snd ret)

/-- All pairs of output states need to be in closed components. They can
    lie in different components, and we do not choose a common start. -/
lemma pair_regularizes
    (into : ∀ x y, Inside (pairTable t) A (run (pairTable t) (x,y) W))
    (built : ∀ w ∈ marks W, Built (acts A) w) : Regularizes t W := by
  intro w hw
  have inj : Set.InjOn (fun z => run t z w) ↑(out t univ W) := by
    intro x hx y hy eq
    obtain ⟨s,_,rfl⟩ := mem_out.mp hx
    obtain ⟨z,_,rfl⟩ := mem_out.mp hy
    have h := into s z
    rw [run_pairTable] at h
    exact pair_never_merges h (built _ hw) eq
  exact eq_of_subset_of_card_le (ends_in _ _ hw) (card_image_of_injOn inj).ge

def fullCost (k r : ℕ) :=
  (1 + exitCost (k^2) (capacityPlus (k^2))) * level (k^2) ^ (2*r)

theorem fixed_degree [Nonempty E] (hk : 0 < k) (he : Fintype.card E ≤ k) (hr : k ≤ 2^r) :
    ∃ W : Word, W ≠ [] ∧ W.length ≤ fullCost k r ∧
      ∀ t : Table E, Regularizes t W := by
  have he' : Fintype.card (E × E) ≤ k^2 := by
    rw [Fintype.card_prod, pow_two]
    exact Nat.mul_le_mul he he
  have hr' : k^2 ≤ 2^(2*r) := by
    rw [Nat.mul_comm 2 r, pow_mul]
    exact Nat.pow_le_pow_left hr 2
  obtain ⟨R,A,ma,_,sz,sh,h⟩ := alphabet (Nat.pow_pos hk) he' hr'
  obtain ⟨B,ne,built,len,into⟩ := enter_all he' ma sz sh h
  refine ⟨R++B,by simp [ne],?_,?_⟩
  · rw [List.length_append,fullCost,add_mul,one_mul]
    exact Nat.add_le_add (sh _ ma.1) len
  · intro t
    apply pair_regularizes (A:=A)
    · intro x y
      rw [run_append]
      exact into _ _
    · intro w hw
      rcases mem_marks.mp hw with rfl|⟨a,rfl⟩
      · exact .cat (.letter ma.1) built
      · exact Built.cat (u:=a::R) (.letter (ma.2 a)) built

/-- Extend both generators along an embedding; unused points are fixed. -/
def extendTable (i : E ↪ D) (t : Table E) : Table D :=
  fun a => Function.extend i (fun x => i (t a x)) id

omit [Fintype E] [Fintype D] in
lemma run_extend (i : E ↪ D) (t : Table E) (x : E) (u : Word) :
    run (extendTable i t) (i x) u = i (run t x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [run_cons,extendTable,i.injective.extend_apply]
    exact ih _

lemma restrict_regularizer (i : E ↪ D) (h : Regularizes (extendTable i t) W) :
    Regularizes t W := by
  intro w hw
  let S := out t univ W
  let R := out (extendTable i t) univ W
  have sub (x : E) (hx : x ∈ S) : i x ∈ R := by
    obtain ⟨y,_,rfl⟩ := mem_out.mp hx
    rw [← run_extend i]
    exact belongs _ _ (mem_univ _)
  have inj : Set.InjOn (fun z => run (extendTable i t) z w) ↑R := by
    apply Finset.card_image_iff.mp
    exact congrArg Finset.card (h w hw)
  have small : Set.InjOn (fun z => run t z w) ↑S := by
    intro x hx y hy eq
    apply i.injective
    apply inj (sub x hx) (sub y hy)
    simp only [run_extend,eq]
  exact eq_of_subset_of_card_le (ends_in _ _ hw) (card_image_of_injOn small).ge

theorem regularizer_explicit (hk : 0 < k) (hr : k ≤ 2^r) :
    ∃ W : Word, W ≠ [] ∧ W.length ≤ fullCost k r ∧ Universal k W := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨W,ne,len,reg⟩ := fixed_degree (E:=Fin k) hk (by simp) hr
  refine ⟨W,ne,len,?_⟩
  intro E fe he t
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card (Fin k) by simpa using he)
  exact restrict_regularizer i (reg _)

end
end DFA
