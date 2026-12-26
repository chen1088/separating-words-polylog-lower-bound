import SWP.S02Identities.ExactGrowth
import SWP.S02Identities.ExactReach
import SWP.S02Identities.ExactRounds
import SWP.S02Identities.PairTransport

/-! # Full sweeps at the manuscript's exact depth

Each constructor records an actual simultaneous covering list. This is
stronger than the existence of a chain of relations. In particular a
different list cannot be substituted after choosing the transition table.
-/

namespace SWP.Exact

section
open SWP.Width SWP.Sweep SWP.ConcreteSweep SWP.Probability SWP.Growth
variable {Γ : Type} {q i : Nat} {letters : List Γ} {st : Stage Γ}

inductive History (q : Nat) (letters : List Γ) : Nat → Stage Γ → Prop
  | start : History q letters 0 (initialStage letters)
  | update {i : Nat} {st : Stage Γ} (before : History q letters i st)
      (sl : SweepList st) (count : sl.moves.length = stageMoveBound (q*q) letters.length)
      (short : ∀ v ∈ sl.moves, v.length ≤ stageLengthBound (q*q) letters.length)
      (common : ∀ t : StopLaw.IndexedTable (q*q) Γ, StopLaw.GoodAt st sl t) :
      History q letters (i+1) (nextStageFull (q*q) st sl.moves)

theorem History.letters_eq (h : History q letters i st) : st.letters = letters := by
  induction h with
  | start => rfl
  | update _ _ _ _ _ ih => exact ih

theorem History.size (h : History q letters i st) :
    st.A.length ≤ stageAlphabetBound (q*q) letters.length := by
  cases h with
  | start =>
    change (letters.map (fun a => [a])).length + 1 ≤ _
    rw [List.length_map]
    exact Nat.le_add_right _ _
  | update before sl count _ _ =>
    rw [full_stage_size,count,before.letters_eq]
    exact Nat.le_refl _

theorem length_positive (hq : 1 ≤ q) (g : Nat) : 1 ≤ stageLengthBound (q*q) g := by
  have hn : 0 < q*q := Nat.mul_pos hq hq
  have hk : 0 < stageAlphabetBound (q*q) g := Nat.lt_of_lt_of_le (Nat.succ_pos g)
    (Nat.le_add_right _ _)
  exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)) (Nat.pow_pos hk))

theorem History.lengths (h : History q letters i st) (hq : 1 ≤ q) :
    ∀ w ∈ st.A, w.length ≤ stageGrowthFactor (q*q) letters.length ^ i := by
  induction h with
  | start => exact initialStage_word_length _
  | @update i st before sl count short _ ih =>
    have pos : 0 < stageGrowthFactor (q*q) letters.length := Nat.le_add_right 1 _
    intro w hw
    have le := nextStageFull_word_length _ _ q st sl (Nat.pow_pos pos)
      (length_positive hq letters.length) ih short w hw
    rw [count] at le
    rw [Nat.pow_succ,Nat.mul_comm]
    exact le

theorem History.chain (h : History q letters i st)
    (t : StopLaw.IndexedTable (q*q) Γ) :
    Chain (Edge t (initialStage letters).A) i (Edge t st.A) := by
  induction h with
  | start => exact .start
  | @update i st before sl count short common ih =>
    obtain ⟨cov,_⟩ := common t
    exact .next ih (concrete_doubles_full t st sl _ (fun x => x) (fun _ _ e => e) cov)

theorem extend [DecidableEq Γ] (hq : 1 ≤ q) (all : ∀ g, g ∈ letters)
    (h : History q letters i st) :
    ∃ sl : SweepList st, History q letters (i+1) (nextStageFull (q*q) st sl.moves) := by
  have full : ∀ g, g ∈ st.letters := by rw [h.letters_eq]; exact all
  obtain ⟨sl,count,short,common⟩ := StopLaw.common_list (q*q) (Nat.mul_pos hq hq) st full
  rw [h.letters_eq] at count
  exact ⟨sl,.update h sl count (fun v hv => Nat.le_trans (short _ hv)
    (horizon_le_stageLengthBound h.size)) common⟩

theorem histories [DecidableEq Γ] (hq : 1 ≤ q) (all : ∀ g, g ∈ letters) (i : Nat) :
    ∃ st, History q letters i st := by
  induction i with
  | zero => exact ⟨_,.start⟩
  | succ i ih =>
    obtain ⟨st,old⟩ := ih
    obtain ⟨sl,next⟩ := extend hq all old
    exact ⟨_,next⟩

/-- Every such sequence succeeds at the exact depth, for every table. -/
theorem History.complete (hist : History q letters (updates q) st)
    (t : StopLaw.IndexedTable (q*q) Γ) :
    ∀ s p, Together (Edge t st.A) s p → s ≠ p → Edge t st.A s p :=
  complete_components (fun x => x) (fun _ _ e => e) (hist.chain t) (enough q)

/-- Lemma 2.9 on an arbitrary finite ground alphabet, enumerated by letters.
The depth is characterized by exact_updates, with the same stage for all tables. -/
theorem exact_sweeps [DecidableEq Γ] (hq : 1 ≤ q) (all : ∀ g, g ∈ letters) :
    ∃ st : Stage Γ, History q letters (updates q) st ∧ st.letters = letters ∧
      st.A.length ≤ stageAlphabetBound (q*q) letters.length ∧
      (∀ w ∈ st.A, w.length ≤ stageGrowthFactor (q*q) letters.length ^ updates q) ∧
      ∀ t : StopLaw.IndexedTable (q*q) Γ, ∀ s p,
        Together (Edge t st.A) s p → s ≠ p → Edge t st.A s p := by
  obtain ⟨st,hist⟩ := histories hq all (updates q)
  exact ⟨st,hist,hist.letters_eq,hist.size,hist.lengths hq,hist.complete⟩

end

section
open SWP.Width SWP.Sweep SWP.ConcreteSweep SWP.Probability
variable {m n q : Nat} {Γ : Type}

/-! ## The numerical width of a sweep graph

Finite enumeration is used only to certify the actual maximum. The update
argument uses the project's constructive doubling of each separated family.
-/

private def some_list {A : Type} (P : A → Prop) (test : DecidablePred P) :
    (xs : List A) → Decidable (∃ x, x ∈ xs ∧ P x)
  | [] => .isFalse fun ⟨_,h,_⟩ => by cases h
  | x::xs =>
    match test x, some_list P test xs with
    | .isTrue h, _ => .isTrue ⟨x,.head _,h⟩
    | .isFalse _, .isTrue h => .isTrue (by obtain ⟨y,hy,hp⟩ := h; exact ⟨y,.tail _ hy,hp⟩)
    | .isFalse hx, .isFalse hs => .isFalse fun ⟨y,hy,hp⟩ => by
      cases hy with
      | head => exact hx hp
      | tail _ hm => exact hs ⟨y,hm,hp⟩

theorem separated_agree {E : Fin n → Fin n → Prop} {u v : Fin m → Fin n}
    (hu : Separated E u) (agree : ∀ i, v i = u i) : Separated E v := by
  constructor
  · intro i j; rw [agree,agree]; exact hu.1 i j
  · intro i j; rw [agree,agree]; exact hu.2 i j

def wide_dec (E : Fin n → Fin n → Prop) [DecidableRel E] (m : Nat) :
    Decidable (Wide E m) :=
  match some_list (Separated E) (separated_dec E) (Catalog.vectors (Catalog.points n) m) with
  | .isTrue h => .isTrue (by obtain ⟨u,_,hu⟩ := h; exact ⟨u,hu⟩)
  | .isFalse h => .isFalse fun ⟨u,hu⟩ => by
    obtain ⟨v,hv,e⟩ := Catalog.vector (@Catalog.point n) u
    exact h ⟨v,hv,separated_agree hu e⟩

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

private def best (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => if test (j+1) then j+1 else best test j

private theorem best_spec (j : Nat) :
    Wide E (best (fun i => @decide (Wide E i) (wide_dec E i)) j) ∧
    ∀ m, m ≤ j → Wide E m → m ≤ best (fun i => @decide (Wide E i) (wide_dec E i)) j := by
  induction j with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ h _ => h⟩
  | succ j ih =>
    rw [best]
    cases he : wide_dec E (j+1) with
    | isTrue w => exact ⟨w,fun _ h _ => h⟩
    | isFalse nw =>
      refine ⟨ih.1,?_⟩
      intro m le hm
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst m; exact (nw hm).elim
      · exact ih.2 _ (Nat.le_of_lt_succ lt) hm

def width := best (fun i => @decide (Wide E i) (wide_dec E i)) n

theorem width_spec : Wide E (width E) ∧ ∀ m, Wide E m → m ≤ width E :=
  ⟨(best_spec E n).1,fun m hm => (best_spec E n).2 m
    (Nat.le_of_not_gt fun gt => no_excess (fun x => x) (fun _ _ e => e) gt hm) hm⟩

theorem halves (D : Fin n → Fin n → Prop) [DecidableRel D] (step : Doubles E D)
    (h : 2 ≤ width D) : 2 * width D ≤ width E := by
  rw [Nat.two_mul]
  exact (width_spec E).2 _ (step _ h (width_spec D).1)

/-- Lemma 2.8 for each actual full update, using precisely the cover
available at that table. No bound on an alphabet is required here. -/
theorem halving_width (t : StopLaw.IndexedTable n Γ) (st : Stage Γ) (sl : SweepList st)
    (cov : TableCover t st sl n) (h : 2 ≤ width (Edge t (nextStageFull n st sl.moves).A)) :
    2 * width (Edge t (nextStageFull n st sl.moves).A) ≤ width (Edge t st.A) :=
  halves _ _ (concrete_doubles_full t st sl n (fun x => x) (fun _ _ e => e) cov) h

end

section
open SWP.Width SWP.Sweep SWP.ConcreteSweep SWP.Probability SWP.Growth
variable {Γ V : Type} {n q : Nat} {letters : List Γ} {st : Stage Γ}

/-! ## Complete components for arbitrary numbered vertex sets

The stage is fixed before the numbering, the vertices or the transition
table. A left inverse of the numbering suffices. In particular a table on
q² vertices need not have a particular product representation.
-/

section
variable (encode : V → Fin n) (decode : Fin n → V) (left : ∀ x, decode (encode x) = x)
  (t : V → Γ → V)

include left

end

/-- One polynomial before both dimensions, with no bound on their ratio. -/
theorem uniform_complete_stages : ∃ d c : Nat, ∀ q g : Nat, 1 ≤ q →
    ∃ st : Stage (Fin g), History q (Catalog.points g) (updates q) st ∧
      st.A.length ≤ PolyBound d c (q+g+1) ∧
      (∀ w ∈ st.A, w.length ≤ (PolyBound d c (q+g+1)) ^ updates q) ∧
      ∀ t : StopLaw.IndexedTable (q*q) (Fin g), ∀ s p,
        Together (Edge t st.A) s p → s ≠ p → Edge t st.A s p := by
  obtain ⟨d,c,poly⟩ := polynomial_stages
  refine ⟨d,c,?_⟩
  intro q g hq
  obtain ⟨st,hist,_,size,words,complete⟩ := exact_sweeps hq (@Catalog.point g)
  rw [catalog_points_length] at size words
  refine ⟨st,hist,Nat.le_trans size (Nat.le_trans ?_ (poly q g)),?_,complete⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · intro w hw
    exact Nat.le_trans (words w hw)
      (Nat.pow_le_pow_left (Nat.le_trans (Nat.le_add_left _ _) (poly q g)) _)

end

end SWP.Exact
