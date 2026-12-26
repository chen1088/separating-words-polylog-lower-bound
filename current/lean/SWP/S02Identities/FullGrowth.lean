import SWP.S02Identities.ConcreteSweep
import SWP.S02Identities.GrowthStage

namespace SWP.ConcreteSweep
open SWP.Sweep SWP.Growth
variable {Γ : Type}

/-- Count the actual insertions, including both boundary splits. Repeated
    word values remain separate entries; thus this also bounds distinct words. -/
theorem insertWordsMoves_length (N : Nat) (vs : List (MoveWord Γ)) :
    (insertWordsMoves N vs).length = (vs.length + 1) * vs.length * N := by
  unfold insertWordsMoves
  rw [Nat.mul_assoc]
  refine (spread_length_all _ _ (vs.length * N) ?_).trans ?_
  · intro i _
    apply spread_length_all
    intro v _
    rw [List.length_map, nums_length]
  · rw [nums_length]

/-- The size recurrence in lem:complete-components, for the actual full
    update built from words in the stage alphabet (not single entries). -/
theorem full_stage_size (N : Nat) (st : Stage Γ) (sl : SweepList st) :
    (nextStageFull N st sl.moves).A.length =
      st.letters.length + 1 + (sl.moves.length + 1) * sl.moves.length * N := by
  change (nextAlphabetFull N st sl.moves).length = _
  unfold nextAlphabetFull
  rw [List.length_append, baseWords_length, insertWordsMoves_length]

/-! ## Expanded word-length recurrence -/

theorem powerWord_length (w : List Γ) : ∀ n : Nat,
    (powerWord w n).length = n * w.length
  | 0 => by
      change ([] : List Γ).length = 0 * w.length
      rw [List.length_nil, Nat.zero_mul]
  | n + 1 => by
      rw [powerWord, List.length_append, powerWord_length w n,
        Nat.succ_mul, Nat.add_comm]

theorem nums_lt_upper : ∀ {lo n b : Nat}, b ∈ nums lo n → b < lo + n := by
  intro lo n
  induction n generalizing lo with
  | zero =>
      intro b hb
      cases hb
  | succ n ih =>
      intro b hb
      cases hb with
      | head =>
          rw [Nat.add_succ]
          exact Nat.lt_of_le_of_lt (Nat.le_add_right lo n)
            (Nat.lt_succ_self (lo + n))
      | tail _ hb =>
          have h' := ih hb
          rw [Nat.add_assoc, Nat.add_comm 1 n] at h'
          exact h'

theorem mem_flatten_cases {α : Type} {x : α} {xs : List (List α)}
    (h : x ∈ xs.flatten) : ∃ ys, ys ∈ xs ∧ x ∈ ys := by
  induction xs with
  | nil => cases h
  | cons ys tail ih =>
      change x ∈ ys ++ tail.flatten at h
      rcases mem_append_cases h with hy | ht
      · exact ⟨ys, List.Mem.head _, hy⟩
      · obtain ⟨zs, hz, hx⟩ := ih ht
        exact ⟨zs, List.Mem.tail ys hz, hx⟩

theorem flatten_length_le {α : Type} (L : Nat) (xs : List (List α))
    (h : ∀ w, w ∈ xs → w.length ≤ L) :
    xs.flatten.length ≤ xs.length * L := by
  induction xs with
  | nil =>
      change 0 ≤ ([] : List (List α)).length * L
      rw [List.length_nil, Nat.zero_mul]
  | cons w tail ih =>
      change (w ++ tail.flatten).length ≤ (w :: tail).length * L
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      have hw : w.length ≤ L := h w (List.Mem.head _)
      have htail : tail.flatten.length ≤ tail.length * L :=
        ih (fun y hy => h y (List.Mem.tail w hy))
      have hsum := Nat.add_le_add hw htail
      exact Nat.le_trans hsum
        (Nat.le_of_eq (Nat.add_comm L (tail.length * L)))

theorem sweepOf_length_le (vs : List (MoveWord Γ)) (L ell : Nat)
    (hwords : ∀ v, v ∈ vs → ∀ w, w ∈ v → w.length ≤ L)
    (hmoves : ∀ v, v ∈ vs → v.length ≤ ell) :
    (sweepOf vs).length ≤ vs.length * (ell * L) := by
  unfold sweepOf
  have hf1 : ∀ w, w ∈ vs.flatten → w.length ≤ L := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := mem_flatten_cases hw
    exact hwords v hv w hwv
  have h1 : (vs.flatten.flatten).length ≤ (vs.flatten).length * L :=
    flatten_length_le L vs.flatten hf1
  have h2 : (vs.flatten).length ≤ vs.length * ell :=
    flatten_length_le ell vs hmoves
  have h3 : (vs.flatten).length * L ≤ (vs.length * ell) * L :=
    Nat.mul_le_mul_right L h2
  have h4 : (vs.length * ell) * L = vs.length * (ell * L) :=
    Nat.mul_assoc vs.length ell L
  exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.le_of_eq h4))

theorem nextStageFull_word_length
    (L ell q : Nat) (st : Stage Γ) (sl : SweepList st)
    (hL : 1 ≤ L) (hell : 1 ≤ ell)
    (hA : ∀ w, w ∈ st.A → w.length ≤ L)
    (hmoves : ∀ v, v ∈ sl.moves → v.length ≤ ell) :
    ∀ w, w ∈ (nextStageFull (q * q) st sl.moves).A →
      w.length ≤ WordGrowthBound L sl.moves.length ell q := by
  intro w hw
  change w ∈ nextAlphabetFull (q * q) st sl.moves at hw
  have hsw : (sweepOf sl.moves).length ≤ sl.moves.length * (ell * L) :=
    sweepOf_length_le sl.moves L ell
      (fun v hv u hu => hA u (sl.movesInA v hv u hu)) hmoves
  have hsw' : (sweepOf sl.moves).length ≤ sl.moves.length * ell * L := by
    rw [Nat.mul_assoc sl.moves.length ell L]
    exact hsw
  unfold nextAlphabetFull at hw
  rcases mem_append_cases hw with hbase | hins
  · unfold baseWords at hbase
    have hRlen : st.R.length ≤ L := hA st.R st.rIn
    have hpowLen : (powerWord (sweepOf sl.moves) (q * q)).length =
        (q * q) * (sweepOf sl.moves).length := powerWord_length _ _
    have hbaseLen : (st.R ++ powerWord (sweepOf sl.moves) (q * q)).length ≤
        L + (q * q) * (sl.moves.length * ell * L) := by
      rw [List.length_append, hpowLen]
      have hmul := Nat.mul_le_mul_left (q * q) hsw'
      exact Nat.add_le_add hRlen hmul
    cases hbase with
    | head =>
        exact Nat.le_trans
          (Nat.le_trans hbaseLen (Nat.le_add_left
            (L + (q * q) * (sl.moves.length * ell * L)) 1))
          (base_absorb (L := L) (M := sl.moves.length) (ell := ell) (q := q)
            hL hell)
    | tail _ hmap =>
        obtain ⟨g, _hg, he⟩ := mem_map_cases hmap
        have hcons := Nat.add_le_add_left hbaseLen 1
        rw [he]
        rw [List.length_cons,
          Nat.add_comm (st.R ++ powerWord (sweepOf sl.moves) (q * q)).length 1]
        exact Nat.le_trans hcons
          (base_absorb (L := L) (M := sl.moves.length) (ell := ell) (q := q)
            hL hell)
  · obtain ⟨i, v, b, hi, hv, hb, he⟩ := insertWordsMoves_cases hins
    have hvwords : ∀ u, u ∈ v → u.length ≤ L :=
      fun u hu => hA u (sl.movesInA v hv u hu)
    have hvflat : (v.flatten).length ≤ ell * L := by
      have h1 : (v.flatten).length ≤ v.length * L :=
        flatten_length_le L v hvwords
      exact Nat.le_trans h1 (Nat.mul_le_mul_right L (hmoves v hv))
    have hsplitLen : (prefixOf sl.moves i).length + (suffixOf sl.moves i).length =
        (sweepOf sl.moves).length := by
      rw [← List.length_append (as:=prefixOf sl.moves i) (bs:=suffixOf sl.moves i),
        sweep_split sl.moves i]
    have hreorder :
        ((prefixOf sl.moves i).length + (v.flatten).length) +
            (suffixOf sl.moves i).length =
          (sweepOf sl.moves).length + (v.flatten).length := by
      rw [Nat.add_assoc, Nat.add_comm (v.flatten).length (suffixOf sl.moves i).length,
        ← Nat.add_assoc]
      rw [hsplitLen]
    have hwlen : w.length =
        (sweepOf sl.moves).length + (v.flatten).length +
          b * (sweepOf sl.moves).length := by
      rw [he, List.length_append, List.length_append, List.length_append]
      rw [hreorder, powerWord_length]
    have hsumBound :
        (sweepOf sl.moves).length + (v.flatten).length +
            b * (sweepOf sl.moves).length ≤
          sl.moves.length * ell * L + ell * L +
            b * (sl.moves.length * ell * L) :=
      Nat.add_le_add (Nat.add_le_add hsw' hvflat)
        (Nat.mul_le_mul_left b hsw')
    have hbLt : b < 2 * (q * q) := by
      have hlt := nums_lt_upper hb
      rw [Nat.two_mul]
      exact hlt
    have htargetEq :
        (sl.moves.length + 1 + b * sl.moves.length) * ell * L =
          sl.moves.length * ell * L + ell * L +
            b * (sl.moves.length * ell * L) := by
      let M := sl.moves.length
      change (M + 1 + b * M) * ell * L =
        M * ell * L + ell * L + b * (M * ell * L)
      calc
        (M + 1 + b * M) * ell * L
            = ((M * ell) + ell + b * (M * ell)) * L := by
                rw [Nat.add_mul (M + 1) (b * M) ell,
                  Nat.add_mul M 1 ell, Nat.one_mul, Nat.mul_assoc b M ell]
        _ = (M * ell * L + ell * L) + (b * (M * ell)) * L := by
                rw [Nat.add_mul (M * ell + ell) (b * (M * ell)) L,
                  Nat.add_mul (M * ell) ell L]
        _ = M * ell * L + ell * L + b * (M * ell * L) := by
                rw [Nat.mul_assoc b (M * ell) L]
    have hinsert : w.length ≤
        (sl.moves.length + 1 + b * sl.moves.length) * ell * L := by
      rw [hwlen]
      exact Nat.le_trans hsumBound (Nat.le_of_eq htargetEq.symm)
    have hres := word_length_growth_bound L sl.moves.length ell q b 0 w.length
      hL hell hbLt (Nat.zero_le _) hinsert
    exact hres

theorem initialStage_word_length (letters : List Γ) :
    ∀ w, w ∈ (initialStage letters).A → w.length ≤ 1 := by
  intro w hw
  change w ∈ ([] : List Γ) :: letters.map (fun g => [g]) at hw
  cases hw with
  | head => exact Nat.zero_le 1
  | tail _ hmap =>
      obtain ⟨g, _hg, he⟩ := mem_map_cases hmap
      rw [he]
      exact Nat.le_refl 1

end SWP.ConcreteSweep
