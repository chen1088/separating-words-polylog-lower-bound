import SWP.S02Identities.CommonReturn
import SWP.S02Identities.SweepRep

/-!
# Concrete sweep representation and width-halving instantiation

This module starts from an explicit finite covering list of words
`v_1, ..., v_M` over the current stage alphabet `st.A`.  It expands each
word into a binary word over the original alphabet, forms the full
successor alphabet

`R' = R ++ F^(N)`, with `F = v_1 ... v_M` expanded,

and proves that the corresponding `Edge` graphs satisfy the abstract
`Doubles` relation.  The abstract hypotheses of `update_doubling` are
instantiated from the concrete sweep: every split `i` and every inserted
move `j` is accounted for, every new edge is a path of old edges, and
every new edge lies at the end of `N` full sweeps.  Iterating the step
produces a `Chain` usable by `complete_components`.
-/

namespace SWP.ConcreteSweep

open SWP.Width
open SWP.Sweep

variable {Γ V : Type}

/-! ## 1. Stage-level expanded sweep data -/

/-- A move word is a list of words over the original alphabet `Γ`. -/
abbrev MoveWord (Γ : Type) := List (List Γ)

/-- The expansion of a list of stage moves into a word over `Γ`. -/
def sweepOf (vs : List (MoveWord Γ)) : List Γ := (vs.flatten).flatten

/-- Prefix of the sweep before the `i`-th gap, expanded to `Γ`. -/
def prefixOf (vs : List (MoveWord Γ)) (i : Nat) : List Γ :=
  ((vs.take i).flatten).flatten

/-- Suffix of the sweep after the `i`-th gap, expanded to `Γ`. -/
def suffixOf (vs : List (MoveWord Γ)) (i : Nat) : List Γ :=
  ((vs.drop i).flatten).flatten

set_option genInjectivity false in
/-- A finite covering list at a stage, together with the requirement that
    every constituent word belongs to the stage alphabet. -/
structure SweepList (st : Stage Γ) where
  moves : List (MoveWord Γ)
  movesInA : ∀ v, v ∈ moves → ∀ w, w ∈ v → w ∈ st.A

theorem flatten_movesInA {A : List (List Γ)} {vs : List (MoveWord Γ)}
    (h : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ A) (w) (hw : w ∈ vs.flatten) : w ∈ A := by
  obtain ⟨v,hv,t⟩ := List.mem_flatten.mp hw
  exact h v hv w t

/-- Exact split identity for every gap index `i`. -/
theorem sweep_split (vs : List (MoveWord Γ)) (i : Nat) :
    prefixOf vs i ++ suffixOf vs i = sweepOf vs := by
  unfold prefixOf suffixOf sweepOf
  rw [← List.flatten_append, ← List.flatten_append, List.take_append_drop]

/-! ## 3. All inserted moves of the successor alphabet -/

/-- The inserted words of the full successor alphabet.  The outer index
    ranges over all gaps `0, ..., M`; the middle index over all moves
    `v_1, ..., v_M`; the inner index over `b` with `N ≤ b < 2N`. -/
def insertWordsMoves (N : Nat) (vs : List (MoveWord Γ)) : List (List Γ) :=
  spread (nums 0 (vs.length + 1)) fun i =>
    spread vs fun v =>
      (nums N N).map fun b =>
        prefixOf vs i ++ v.flatten ++ suffixOf vs i ++
          powerWord (sweepOf vs) b

theorem insertWordsMoves_mem {N : Nat} {vs : List (MoveWord Γ)}
    {i : Nat} {v : MoveWord Γ} {b : Nat}
    (hi : i < vs.length + 1) (hv : v ∈ vs) (hb : b ∈ nums N N) :
    prefixOf vs i ++ v.flatten ++ suffixOf vs i ++
        powerWord (sweepOf vs) b ∈ insertWordsMoves N vs := by
  unfold insertWordsMoves
  have hi_mem : i ∈ nums 0 (vs.length + 1) := by
    apply nums_mem
    · exact Nat.zero_le i
    · rw [Nat.zero_add]
      exact hi
  refine spread_member (xs := nums 0 (vs.length + 1)) hi_mem ?_
  refine spread_member (xs := vs) hv ?_
  exact mem_map_of hb
    (fun b => prefixOf vs i ++ v.flatten ++ suffixOf vs i ++
      powerWord (sweepOf vs) b)

theorem insertWordsMoves_cases {N : Nat} {vs : List (MoveWord Γ)}
    {w : List Γ} (h : w ∈ insertWordsMoves N vs) :
    ∃ (i : Nat) (v : MoveWord Γ) (b : Nat),
      i ∈ nums 0 (vs.length + 1) ∧ v ∈ vs ∧ b ∈ nums N N ∧
        w = prefixOf vs i ++ v.flatten ++ suffixOf vs i ++
              powerWord (sweepOf vs) b := by
  unfold insertWordsMoves at h
  obtain ⟨i, hi, hw⟩ := mem_spread_cases h
  obtain ⟨v, hv, hwb⟩ := mem_spread_cases hw
  obtain ⟨b, hb, he⟩ := mem_map_cases hwb
  exact ⟨i, v, b, hi, hv, hb, he⟩

/-- The full successor alphabet: the two base shapes `R'` and `gR'`,
    together with every inserted split/move/sweep word. -/
def nextAlphabetFull (N : Nat) (st : Stage Γ)
    (vs : List (MoveWord Γ)) : List (List Γ) :=
  baseWords st.letters (st.R ++ powerWord (sweepOf vs) N) ++
    insertWordsMoves N vs

theorem nextFull_rIn (N : Nat) (st : Stage Γ) (vs : List (MoveWord Γ)) :
    (st.R ++ powerWord (sweepOf vs) N) ∈ nextAlphabetFull N st vs := by
  unfold nextAlphabetFull
  exact mem_append_left (baseWords_empty _ _) _

theorem nextFull_gR (N : Nat) (st : Stage Γ) (vs : List (MoveWord Γ))
    {g : Γ} (hg : g ∈ st.letters) :
    g :: (st.R ++ powerWord (sweepOf vs) N) ∈
      nextAlphabetFull N st vs := by
  unfold nextAlphabetFull
  exact mem_append_left
    (baseWords_letter (R := st.R ++ powerWord (sweepOf vs) N) hg) _

/-- The successor stage with the full alphabet and `R' = R F^N`. -/
def nextStageFull (N : Nat) (st : Stage Γ)
    (vs : List (MoveWord Γ)) : Stage Γ :=
  { R := st.R ++ powerWord (sweepOf vs) N
    A := nextAlphabetFull N st vs
    letters := st.letters
    rIn := nextFull_rIn N st vs
    gR := fun _ hg => nextFull_gR N st vs hg }

/-! ## 4. Every successor letter expands into old paths -/

theorem nextFull_word_path (t : V → Γ → V) (st : Stage Γ) (N : Nat)
    (vs : List (MoveWord Γ))
    (hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A)
    {w : List Γ} (hw : w ∈ nextAlphabetFull N st vs) (s : V) :
    Path (Edge t st.A) s (Act t s w) := by
  unfold nextAlphabetFull at hw
  rcases mem_append_cases hw with hbase | hins
  · unfold baseWords at hbase
    cases hbase with
    | head =>
      rw [Act_append, Act_power]
      exact (single_edge_path t st.A st.rIn s).trans
        (Path.iterate (fun x => Act t x (sweepOf vs))
          (fun x => words_path t st.A vs.flatten x (flatten_movesInA hvi))
          (Act t s st.R) N)
    | tail _ hmem =>
      obtain ⟨g, hg, he⟩ := mem_map_cases hmem
      have hcons : g :: (st.R ++ powerWord (sweepOf vs) N) =
          (g :: st.R) ++ powerWord (sweepOf vs) N := rfl
      rw [he, hcons, Act_append, Act_power]
      exact (single_edge_path t st.A (st.gR g hg) s).trans
        (Path.iterate (fun x => Act t x (sweepOf vs))
          (fun x => words_path t st.A vs.flatten x (flatten_movesInA hvi))
          (Act t s (g :: st.R)) N)
  · obtain ⟨i, v, b, hi, hv, hb, he⟩ := insertWordsMoves_cases hins
    rw [he, Act_append, Act_append, Act_append, Act_power]
    have h1 : Path (Edge t st.A) s (Act t s (prefixOf vs i)) :=
      words_path t st.A (vs.take i).flatten s
        (flatten_movesInA (fun u hu => hvi u (mem_take hu)))
    have h2 : Path (Edge t st.A) (Act t s (prefixOf vs i))
        (Act t (Act t s (prefixOf vs i)) v.flatten) :=
      words_path t st.A v (Act t s (prefixOf vs i)) (hvi v hv)
    have h3 : Path (Edge t st.A)
        (Act t (Act t s (prefixOf vs i)) v.flatten)
        (Act t (Act t (Act t s (prefixOf vs i)) v.flatten)
          (suffixOf vs i)) :=
      words_path t st.A (vs.drop i).flatten
        (Act t (Act t s (prefixOf vs i)) v.flatten)
        (flatten_movesInA (fun u hu => hvi u (mem_drop hu)))
    have h4 : Path (Edge t st.A)
        (Act t (Act t (Act t s (prefixOf vs i)) v.flatten)
          (suffixOf vs i))
        (walk (fun x => Act t x (sweepOf vs))
          (Act t (Act t (Act t s (prefixOf vs i)) v.flatten)
            (suffixOf vs i)) b) :=
      Path.iterate (fun x => Act t x (sweepOf vs))
        (fun x => words_path t st.A vs.flatten x (flatten_movesInA hvi))
        (Act t (Act t (Act t s (prefixOf vs i)) v.flatten)
          (suffixOf vs i)) b
    exact ((h1.trans h2).trans h3).trans h4

theorem nextFull_edge_path (t : V → Γ → V) (st : Stage Γ) (N : Nat)
    (vs : List (MoveWord Γ))
    (hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A)
    {s p : V} (e : Edge t (nextAlphabetFull N st vs) s p) :
    Path (Edge t st.A) s p := by
  obtain ⟨w, hw, hp⟩ := e
  rw [hp]
  exact nextFull_word_path t st N vs hvi hw s

/-! ## 5. Every successor edge ends in `N` full sweeps, and hence has a
       return window in `[N, 2N)`. -/

theorem nextFull_ends (t : V → Γ → V) (st : Stage Γ) (N : Nat)
    (vs : List (MoveWord Γ))
    {u p : V} (e : Edge t (nextAlphabetFull N st vs) u p) :
    ∃ q, walk (fun x => Act t x (sweepOf vs)) q N = p := by
  obtain ⟨w, hw, hp⟩ := e
  rw [hp]
  unfold nextAlphabetFull at hw
  rcases mem_append_cases hw with hbase | hins
  · unfold baseWords at hbase
    cases hbase with
    | head =>
      rw [Act_append, Act_power]
      exact ⟨Act t u st.R, rfl⟩
    | tail _ hmem =>
      obtain ⟨g, hg, he⟩ := mem_map_cases hmem
      have hcons : g :: (st.R ++ powerWord (sweepOf vs) N) =
          (g :: st.R) ++ powerWord (sweepOf vs) N := rfl
      rw [he, hcons, Act_append, Act_power]
      exact ⟨Act t u (g :: st.R), rfl⟩
  · obtain ⟨i, v, b, hi, hv, hb, he⟩ := insertWordsMoves_cases hins
    have hge : N ≤ b := nums_ge hb
    obtain ⟨d, hd⟩ := gap hge
    rw [he, ← hd, Act_append, Act_append, Act_append, Act_power]
    refine ⟨walk (fun x => Act t x (sweepOf vs))
      (Act t (Act t (Act t u (prefixOf vs i)) v.flatten)
        (suffixOf vs i)) d, ?_⟩
    rw [← walk_add, Nat.add_comm d N]

theorem nextFull_window (t : V → Γ → V) (st : Stage Γ) (N : Nat)
    (vs : List (MoveWord Γ))
    (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    {u p : V} (e : Edge t (nextAlphabetFull N st vs) u p) :
    ∃ b, N ≤ b ∧ b < N + N ∧
      walk (fun x => Act t x (sweepOf vs))
        (Act t p (sweepOf vs)) b = p := by
  obtain ⟨q, hq⟩ := nextFull_ends t st N vs e
  obtain ⟨b, lo, hi, he⟩ :=
    return_window label faithful (fun x => Act t x (sweepOf vs)) q
  rw [hq] at he
  exact ⟨b, lo, hi, he⟩

/-! ## 6. Concrete abstract-update accounting for every split and every
       inserted move -/

/-- Action of a split prefix. -/
def prefixAct (t : V → Γ → V) (vs : List (MoveWord Γ)) (i : Nat) : V → V :=
  fun x => Act t x (prefixOf vs i)

/-- Action of a split suffix. -/
def suffixAct (t : V → Γ → V) (vs : List (MoveWord Γ)) (i : Nat) : V → V :=
  fun x => Act t x (suffixOf vs i)

/-- Action of the complete sweep. -/
def sweepAct (t : V → Γ → V) (vs : List (MoveWord Γ)) : V → V :=
  fun x => Act t x (sweepOf vs)

theorem prefixAct_path (t : V → Γ → V) (st : Stage Γ)
    (vs : List (MoveWord Γ))
    (hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A) (i : Nat) (s : V) :
    Path (Edge t st.A) s (prefixAct t vs i s) :=
  words_path t st.A (vs.take i).flatten s
    (flatten_movesInA (fun u hu => hvi u (mem_take hu)))

theorem suffixAct_path (t : V → Γ → V) (st : Stage Γ)
    (vs : List (MoveWord Γ))
    (hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A) (i : Nat) (s : V) :
    Path (Edge t st.A) s (suffixAct t vs i s) :=
  words_path t st.A (vs.drop i).flatten s
    (flatten_movesInA (fun u hu => hvi u (mem_drop hu)))

theorem sweepAct_eq_suffix_prefix (t : V → Γ → V)
    (vs : List (MoveWord Γ)) (i : Nat) :
    ∀ x, suffixAct t vs i (prefixAct t vs i x) = sweepAct t vs x := by
  intro x
  unfold suffixAct prefixAct sweepAct
  rw [← sweep_split vs i, Act_append]

theorem walk_congr {Q : Type} {f g : Q → Q}
    (h : ∀ x, f x = g x) : ∀ p n, walk f p n = walk g p n := by
  intro p n
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change f (walk f p n) = g (walk g p n)
    rw [ih p, h (walk g p n)]

set_option genInjectivity false in
/-- Explicit data needed at one table: a split index, the heavy set, and
    the covering-list property that a factor sends any two heavy vertices
    sharing a 3-neighbour to each other. -/
structure TableCover (t : V → Γ → V) (st : Stage Γ)
    (sl : SweepList st) (N : Nat) where
  split : Nat
  hsplit : split ≤ sl.moves.length
  H : V → Prop
  heavy : ∀ s, H (Act t s (prefixOf sl.moves split))
  cover : ∀ s q z, H s → H q →
    Three (Edge t st.A) s z → Three (Edge t st.A) q z →
    ∃ v, v ∈ sl.moves ∧ Act t s v.flatten = q

/-- Reindexing a separated family from `Fin m × Bool` to `Fin (m + m)`. -/
private theorem anotherFull {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    ∃ j : Fin m, i ≠ j := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm⟩, ?_⟩
    intro eq
    have q : i.val = 1 := congrArg (fun t : Fin m => t.val) eq
    rw [h0] at q
    cases q
  · exact ⟨⟨0, Nat.le_trans (Nat.le_succ 1) hm⟩,
      fun eq => h0 (congrArg (fun t : Fin m => t.val) eq)⟩

private def unionOffsetFull : Nat → Nat → Nat
  | 0, b => b
  | a+1, b => unionOffsetFull a b.pred

private theorem unionRestoreFull {a b : Nat} (h : a ≤ b) :
    a + unionOffsetFull a b = b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero a h).elim
    | succ b =>
      change a.succ + unionOffsetFull a b = b.succ
      rw [Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

private theorem unionOffsetLtFull {m i : Nat} (hi : i < m + m)
    (h : ¬ i < m) : unionOffsetFull m i < m := by
  have e := unionRestoreFull (Nat.le_of_not_lt h)
  cases Nat.lt_or_ge (unionOffsetFull m i) m with
  | inl lt => exact lt
  | inr ge =>
    have le := Nat.add_le_add_left ge m
    rw [e] at le
    exact (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le hi)).elim

private def unionSplitFull (m : Nat) (i : Fin (m + m)) : Fin m × Bool :=
  if h : i.val < m then (⟨i.val, h⟩, false)
  else (⟨unionOffsetFull m i.val, unionOffsetLtFull i.isLt h⟩, true)

private def unionDecodeFull (m : Nat) (p : Fin m × Bool) : Nat :=
  if p.2 then m + p.1.val else p.1.val

private theorem unionRecoverFull (m : Nat) (i : Fin (m + m)) :
    unionDecodeFull m (unionSplitFull m i) = i.val := by
  unfold unionSplitFull
  by_cases h : i.val < m
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]; exact unionRestoreFull (Nat.le_of_not_lt h)

private theorem reindexWideFull {m : Nat} {E : V → V → Prop}
    {F : Fin m × Bool → V} (h : Separated E F) : Wide E (m + m) := by
  refine ⟨fun i => F (unionSplitFull m i), fun i j => h.1 _ _, ?_⟩
  intro i j a b
  have e := congrArg (unionDecodeFull m)
    (h.2 (unionSplitFull m i) (unionSplitFull m j) a b)
  rw [unionRecoverFull, unionRecoverFull] at e
  exact Fin.ext e

/-- One concrete width-doubling step for the full successor alphabet. -/
theorem concrete_doubles_full [DecidableEq V]
    (t : V → Γ → V) (st : Stage Γ) (sl : SweepList st) (N : Nat)
    (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    (cov : TableCover t st sl N) :
    Doubles (Edge t st.A) (Edge t (nextAlphabetFull N st sl.moves)) := by
  intro m hm w
  obtain ⟨f, sep⟩ := w
  let vs := sl.moves
  let i := cov.split
  have hi : i ≤ vs.length := cov.hsplit
  have hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A := sl.movesInA
  have hheavy : ∀ s, cov.H (prefixAct t vs i s) :=
    fun s => cov.heavy s
  let L : (V → V) → Prop := fun v =>
    ∃ vf, vf ∈ vs ∧ ∀ x, v x = Act t x vf.flatten
  have hcover : ∀ s q z, cov.H s → cov.H q →
      Three (Edge t st.A) s z → Three (Edge t st.A) q z →
      ∃ v, L v ∧ v s = q := by
    intro s q z hs hq h3s h3q
    obtain ⟨vf, hvf, hsend⟩ := cov.cover s q z hs hq h3s h3q
    refine ⟨fun x => Act t x vf.flatten, ?_, hsend⟩
    exact ⟨vf, hvf, fun x => rfl⟩
  have hinsert : ∀ s v b, L v → N ≤ b → b < N + N →
      Edge t (nextAlphabetFull N st vs) s
        (walk (fun p => suffixAct t vs i (prefixAct t vs i p))
          (suffixAct t vs i (v (prefixAct t vs i s))) b) := by
    intro s v b hv lo hhi
    obtain ⟨vf, hvf, hveq⟩ := hv
    have hveq_s : v (prefixAct t vs i s) =
        Act t s (prefixOf vs i ++ vf.flatten) := by
      rw [hveq (prefixAct t vs i s)]
      unfold prefixAct
      rw [Act_append]
    have hbase : suffixAct t vs i (v (prefixAct t vs i s)) =
        Act t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i) := by
      unfold suffixAct
      rw [hveq_s]
      exact (Act_append t s (prefixOf vs i ++ vf.flatten)
        (suffixOf vs i)).symm
    have hmem : prefixOf vs i ++ vf.flatten ++ suffixOf vs i ++
        powerWord (sweepOf vs) b ∈ insertWordsMoves N vs :=
      insertWordsMoves_mem (Nat.lt_succ_of_le hi) hvf (nums_mem lo hhi)
    refine ⟨prefixOf vs i ++ vf.flatten ++ suffixOf vs i ++
        powerWord (sweepOf vs) b,
      mem_append_right (baseWords st.letters
        (st.R ++ powerWord (sweepOf vs) N)) hmem, ?_⟩
    have h1 : walk (fun p => suffixAct t vs i (prefixAct t vs i p))
        (suffixAct t vs i (v (prefixAct t vs i s))) b =
        walk (sweepAct t vs)
          (suffixAct t vs i (v (prefixAct t vs i s))) b :=
      walk_congr (fun p => sweepAct_eq_suffix_prefix t vs i p) _ b
    have h2 : walk (sweepAct t vs)
        (suffixAct t vs i (v (prefixAct t vs i s))) b =
        walk (sweepAct t vs)
          (Act t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i)) b := by
      rw [hbase]
    have h3 : walk (sweepAct t vs)
        (Act t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i)) b =
        Act t (Act t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i))
          (powerWord (sweepOf vs) b) := by
      unfold sweepAct
      rw [← Act_power]
    have h4 : Act t (Act t s
          (prefixOf vs i ++ vf.flatten ++ suffixOf vs i))
          (powerWord (sweepOf vs) b) =
        Act t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i ++
          powerWord (sweepOf vs) b) :=
      (Act_append t s (prefixOf vs i ++ vf.flatten ++ suffixOf vs i)
        (powerWord (sweepOf vs) b)).symm
    rw [h1, h2, h3, h4]
  have hwindow : ∀ u p, Edge t (nextAlphabetFull N st vs) u p →
      ∃ b, N ≤ b ∧ b < N + N ∧
        walk (fun x => suffixAct t vs i (prefixAct t vs i x))
          (suffixAct t vs i (prefixAct t vs i p)) b = p := by
    intro u p e
    obtain ⟨b, lo, hhi, he⟩ := nextFull_window t st N vs label faithful e
    have hEq : suffixAct t vs i (prefixAct t vs i p) =
        sweepAct t vs p := sweepAct_eq_suffix_prefix t vs i p
    have hwalkEq : walk (fun x => suffixAct t vs i (prefixAct t vs i x))
        (sweepAct t vs p) b = walk (sweepAct t vs) (sweepAct t vs p) b :=
      walk_congr (fun x => sweepAct_eq_suffix_prefix t vs i x) _ b
    refine ⟨b, lo, hhi, ?_⟩
    rw [hEq, hwalkEq]
    exact he
  have result := sweep_doubling (E := Edge t st.A)
    (D := Edge t (nextAlphabetFull N st vs))
    (Catalog.points m) (@Catalog.point m) (anotherFull hm) f sep
    (prefixAct t vs i) (suffixAct t vs i) cov.H L N
    (fun s q e => nextFull_edge_path t st N vs hvi e)
    (fun s => prefixAct_path t st vs hvi i s)
    (fun s => suffixAct_path t st vs hvi i s)
    hheavy hcover hinsert hwindow
  obtain ⟨Fam, hFam⟩ := result
  exact reindexWideFull hFam

/-! ## 7. Initial stage and iteration chain -/

/-- The initial stage: `R = []` and `A = [] :: { [g] | g ∈ letters }`. -/
def initialStage (letters : List Γ) : Stage Γ :=
  { R := []
    A := [] :: letters.map (fun g => [g])
    letters := letters
    rIn := List.Mem.head _
    gR := fun _ hg =>
      List.Mem.tail _ (mem_map_of hg (fun a => [a])) }

/-! ## 8. Final covering factor and heavy-vertex condition -/

/-- If the final covering-list factor hits the heavy set and heavy
    vertices satisfy the local return condition, the entire final sweep
    lands in closed components. -/
theorem final_sweep_concrete [DecidableEq V]
    (t : V → Γ → V) (st : Stage Γ) (N r : Nat)
    (E : V → V → Prop)
    (chain : Chain E r (Edge t st.A))
    (label : V → Fin N) (faithful : ∀ x y, label x = label y → x = y)
    (enough : N < twos r 2)
    (sl : SweepList st) (cov : TableCover t st sl N)
    (back : ∀ x, cov.H x → ∀ z, Two (Edge t st.A) x z →
      Path (Edge t st.A) z x)
    (pre : V → V) (p : V) :
    Closed (Edge t st.A) (sweepAct t sl.moves (pre p)) := by
  have htail : ∀ x, Path (Edge t st.A) x
      (suffixAct t sl.moves cov.split x) :=
    fun x => suffixAct_path t st sl.moves sl.movesInA cov.split x
  have hhits : ∀ x, cov.H (prefixAct t sl.moves cov.split x) :=
    fun x => cov.heavy x
  have hclosed := final_sweep (D := Edge t st.A)
    label faithful chain enough cov.H back
    pre (prefixAct t sl.moves cov.split)
    (suffixAct t sl.moves cov.split) hhits htail p
  have hEq : suffixAct t sl.moves cov.split
      (prefixAct t sl.moves cov.split (pre p)) =
      sweepAct t sl.moves (pre p) :=
    sweepAct_eq_suffix_prefix t sl.moves cov.split (pre p)
  rw [← hEq]
  exact hclosed

/-! ## 9. Diagonal action and common-return connection -/

/-- The product table for the diagonal action on ordered pairs of states. -/
def pairTable {Q : Type} (t : Table Q) : Table (Q × Q) :=
  fun pq a => (t pq.1 a, t pq.2 a)

/-- On the product table, `Act` is the diagonal `pairRun`, coordinatewise. -/
theorem Act_pairTable {Q : Type} (t : Table Q) :
    ∀ (pq : Q × Q) (w : Word),
      Act (pairTable t) pq w = pairRun t pq w := by
  intro pq w
  induction w generalizing pq with
  | nil => rfl
  | cons a w ih =>
    change Act (pairTable t) (pairTable t pq a) w =
      pairRun t (pairTable t pq a) w
    exact ih (pairTable t pq a)

/-- Three `Act` applications combine into the action of three appended words. -/
theorem Act_three (t : V → Γ → V) (s : V) (a b c : List Γ) :
    Act t (Act t (Act t s a) b) c = Act t s (a ++ (b ++ c)) := by
  rw [← Act_append t (Act t s a) b c, ← Act_append t s a (b ++ c)]

/-- A path in the concrete `Edge` graph is realized by a binary word. -/
theorem path_to_word {Q : Type} (t : Table Q) (A : List Word) :
    ∀ {a b : Q}, Path (Edge t A) a b → ∃ z : Word, Act t a z = b := by
  intro a b h
  induction h with
  | here => exact ⟨[], rfl⟩
  | @step u v _ e ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, _hw, rfl⟩ := e
    refine ⟨z ++ w, ?_⟩
    rw [Act_append, hz]

/-- The full concrete sweep is a path in the current alphabet graph. -/
theorem sweepAct_path (t : V → Γ → V) (st : Stage Γ)
    (vs : List (MoveWord Γ))
    (hvi : ∀ v, v ∈ vs → ∀ w, w ∈ v → w ∈ st.A) (s : V) :
    Path (Edge t st.A) s (sweepAct t vs s) := by
  unfold sweepAct sweepOf
  exact words_path t st.A vs.flatten s (flatten_movesInA hvi)

/-- For a short move `g`, the base word `gR` is in the stage alphabet. -/
theorem short_prefix_mem {st : Stage Letter}
    (hx : Letter.x ∈ st.letters) (hy : Letter.y ∈ st.letters)
    {g : Word} (hg : ShortMove g) : g ++ st.R ∈ st.A := by
  rcases hg with h | h | h
  · rw [h]
    exact st.rIn
  · rw [h]
    exact st.gR Letter.x hx
  · rw [h]
    exact st.gR Letter.y hy

/-- Closure after `W = R F a0 R` for every pair gives diagonal pair closure
    for every short move `gW`. -/
theorem closed_word_to_closedPair {t : Table (Fin k)} (st : Stage Letter)
    (sl : SweepList st) (a0 : Letter) (ha0 : a0 ∈ st.letters)
    (hx : Letter.x ∈ st.letters) (hy : Letter.y ∈ st.letters)
    (W : Word)
    (hW : W = st.R ++ (sweepOf sl.moves ++ (a0 :: st.R)))
    (hclosed : ∀ x : Fin k × Fin k,
      Closed (Edge (pairTable t) st.A)
        (Act (pairTable t) x W)) :
    ∀ p q : Fin k,
      ClosedPair t
        (fun w => ∃ g, ShortMove g ∧ w = g ++ W)
        (run t p W, run t q W) := by
  intro p q w hw
  obtain ⟨g, hg, rfl⟩ := hw
  let s : Fin k × Fin k := (run t p W, run t q W)
  have hs : s = Act (pairTable t) (p, q) W :=
    (Act_pairTable t (p, q) W).symm
  have hcs : Closed (Edge (pairTable t) st.A) s := by
    rw [hs]
    exact hclosed (p, q)
  let R := st.R
  let F := sweepOf sl.moves
  have hpre : g ++ R ∈ st.A :=
    short_prefix_mem hx hy hg
  have hpost : a0 :: R ∈ st.A :=
    st.gR a0 ha0
  let y1 : Fin k × Fin k := Act (pairTable t) s (g ++ R)
  let y2 : Fin k × Fin k := Act (pairTable t) y1 F
  let y3 : Fin k × Fin k := Act (pairTable t) y2 (a0 :: R)
  have p1 : Path (Edge (pairTable t) st.A) s y1 :=
    Path.step .here ⟨g ++ R, hpre, rfl⟩
  have p2 : Path (Edge (pairTable t) st.A) y1 y2 :=
    sweepAct_path (pairTable t) st sl.moves sl.movesInA y1
  have p3 : Path (Edge (pairTable t) st.A) y2 y3 :=
    Path.step .here ⟨a0 :: R, hpost, rfl⟩
  have ptotal : Path (Edge (pairTable t) st.A) s y3 :=
    p1.trans (p2.trans p3)
  have hword : (g ++ R) ++ (F ++ (a0 :: R)) =
      g ++ (R ++ (F ++ (a0 :: R))) :=
    List.append_assoc g R (F ++ (a0 :: R))
  have htarget : y3 = Act (pairTable t) s (g ++ W) := by
    have h3 := Act_three (pairTable t) s (g ++ R) F (a0 :: R)
    rw [hword] at h3
    rw [hW]
    exact h3
  have ptotal' : Path (Edge (pairTable t) st.A) s
      (Act (pairTable t) s (g ++ W)) := by
    rw [← htarget]
    exact ptotal
  have hback : Path (Edge (pairTable t) st.A)
      (Act (pairTable t) s (g ++ W)) s :=
    hcs _ ptotal'
  obtain ⟨z, hz⟩ := path_to_word (pairTable t) st.A hback
  refine ⟨z, ?_⟩
  have hz' := hz
  rw [Act_pairTable t (Act (pairTable t) s (g ++ W)) z,
      Act_pairTable t s (g ++ W)] at hz'
  exact hz'

/-- Diagonal pair closure for every short move yields the common-return
    injectivity and surjectivity clauses at a fixed table. -/
theorem closedPair_table_return {k : Nat} (t : Table (Fin k)) (W : Word)
    (hcp : ∀ p q : Fin k,
      ClosedPair t (fun w => ∃ g, ShortMove g ∧ w = g ++ W)
        (run t p W, run t q W)) :
    ∀ g : Word, ShortMove g →
      (∀ p q, InImage t W p → InImage t W q →
        run t p (g ++ W) = run t q (g ++ W) → p = q) ∧
      (∀ q, InImage t W q →
        ∃ p, InImage t W p ∧ run t p (g ++ W) = q) := by
  intro g hg
  have hinj : ∀ p q, InImage t W p → InImage t W q →
      run t p (g ++ W) = run t q (g ++ W) → p = q := by
    rintro p q ⟨i, rfl⟩ ⟨j, rfl⟩ e
    exact no_collapse (hcp i j) ⟨g, hg, rfl⟩ e
  have hfwd : ∀ p, InImage t W p →
      InImage t W (run t p (g ++ W)) := by
    rintro p ⟨i, rfl⟩
    refine ⟨run t i (W ++ g), ?_⟩
    have hlist : (W ++ g) ++ W = W ++ (g ++ W) :=
      List.append_assoc W g W
    rw [← run_append, ← run_append, hlist]
  refine ⟨hinj, ?_⟩
  exact onto_image (InImage t W) (fun p => run t p (g ++ W)) hfwd hinj

end SWP.ConcreteSweep
