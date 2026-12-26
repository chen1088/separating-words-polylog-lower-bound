import SWP.S07OrbitRouting.Presentations.AdjacentSemidirect
import SWP.S03GroupWords.Permutations.AlternatingTable
import SWP.S07OrbitRouting.Presentations.ThreeCycleWidth

/-! # Adjacent spellings of an even permutation

This layer constructs signed adjacent words under the same right-action
composition convention as `gen`/`genInv`.  The subsequent parity step pairs
an even list of proper adjacent swaps rather than invoking generation of the
alternating group as an external theorem.
-/

namespace SWP.AdjacentSorting

open SWP.PositiveWalk SWP.AdjacentRelations SWP.ThreeCycleWidth
open SWP.Support

/-- Use `p` as a harmless default outside the valid range. -/
def pos {d : Nat} (p : Fin d) (i : Nat) : Fin d :=
  if hi : i < d then ⟨i,hi⟩ else p

theorem pos_spec {d : Nat} (p : Fin d) {i : Nat} (hi : i < d) :
    pos p i = ⟨i,hi⟩ := by unfold pos; exact dite_eq_left hi

theorem pos_val {d : Nat} (p : Fin d) {i : Nat} (hi : i < d) :
    (pos p i).val = i := by rw [pos_spec p hi]

theorem pos_inj {d : Nat} {p : Fin d} {i : Nat} (hi : i < d) (h : p.val < i) :
    p ≠ pos p i := by
  intro e
  have hv := congrArg Fin.val e
  rw [pos_val p hi] at hv
  exact Nat.ne_of_lt h hv

theorem pos_ne_of_lt {d : Nat} {p : Fin d} {i j : Nat}
    (hi : i < d) (hj : j < d) (h : i < j) : pos p i ≠ pos p j := by
  intro e
  have hv := congrArg Fin.val e
  rw [pos_val p hi, pos_val p hj] at hv
  exact Nat.ne_of_lt h hv

/-- Conjugating `(p,q)(p,r)(p,q)` gives `(q,r)`. -/
theorem conjugation_rule {α : Type} [DecidableEq α] (p q r : α)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x : α) :
    swap p q (swap p r (swap p q x)) = swap q r x := by
  have hqp : q ≠ p := fun e => hpq e.symm
  have hrp : r ≠ p := fun e => hpr e.symm
  have hrq : r ≠ q := fun e => hqr e.symm
  by_cases hp : x = p
  · subst x
    rw [swap_left, swap_other p r q hqp hqr, swap_right p q hpq,
      swap_other q r p hpq hpr]
  · by_cases hq : x = q
    · subst x
      rw [swap_right p q hpq, swap_left p r,
        swap_other p q r hrp hrq, swap_left q r]
    · by_cases hr : x = r
      · subst x
        rw [swap_other p q r hrp hrq, swap_right p r hpr,
          swap_left p q, swap_right q r hqr]
      · rw [swap_other p q x hp hq, swap_other p r x hp hr,
          swap_other p q x hp hq, swap_other q r x hq hr]

theorem gap_of_ne {p q : Nat} (hp : p < q+1) (hne : ¬p+1 = q+1) :
    p+1 ≤ q := by
  have hlt : p < q := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp)
    (fun he => hne (congrArg (fun t => t+1) he))
  exact Nat.succ_le_of_lt hlt

/-- An ordered transposition is repeatedly conjugated by its next adjacent
transposition.  This is a direct recursive word, not a sorting axiom. -/
def adjacentWord {d : Nat} (p : Fin d) : Nat → List (Fin d × Fin d)
  | 0 => []
  | q+1 =>
      if q+1 ≤ p.val then []
      else if p.val+1 = q+1 then [(p,pos p (q+1))]
      else [(pos p q,pos p (q+1))] ++ adjacentWord p q ++
        [(pos p q,pos p (q+1))]

theorem adjacentWord_apply {d : Nat} (p : Fin d) : ∀ (q : Nat),
    p.val < q → q < d → ∀ x, pairApply (adjacentWord p q) x = swap p (pos p q) x := by
  intro q
  induction q with
  | zero => intro hp hq x; exact False.elim (Nat.not_lt_zero _ hp)
  | succ q ih =>
      intro hp hq x
      rw [adjacentWord.eq_2 p q]
      by_cases hle : q+1 ≤ p.val
      · exact False.elim ((Nat.not_le_of_gt hp) hle)
      · rw [ite_eq_right hle]
        by_cases hadj : p.val+1 = q+1
        · rw [ite_eq_left hadj]
          rfl
        · rw [ite_eq_right hadj]
          have hpp : p.val+1 ≤ q := gap_of_ne hp hadj
          have hpl : p.val < q := Nat.lt_of_succ_le hpp
          have hqold : q < d := Nat.lt_trans (Nat.lt_succ_self q) hq
          rw [pairApply_append]
          change swap (pos p q) (pos p (q+1)) (pairApply (adjacentWord p q)
              (swap (pos p q) (pos p (q+1)) x)) = swap p (pos p (q+1)) x
          rw [ih hpl hqold]
          have hc := conjugation_rule (pos p q) (pos p (q+1)) p
            (pos_ne_of_lt hqold hq (Nat.lt_succ_self q))
            (pos_inj hqold hpl).symm
            (pos_inj hq (Nat.lt_trans hpl (Nat.lt_succ_self q))).symm x
          rw [ThreeCycleWidth.swap_commute p (pos p q)]
          rw [hc]
          exact ThreeCycleWidth.swap_commute (pos p (q+1)) p x

theorem adjacentWord_local {d : Nat} (p : Fin d) :
    ∀ q (_hp : p.val < q) (_hq : q < d) r s,
      (r,s) ∈ adjacentWord p q → r.val+1 = s.val := by
  intro q
  induction q with
  | zero => intro hp hq; exact False.elim (Nat.not_lt_zero _ hp)
  | succ q ih =>
      intro hp hq r s hm
      have hqold : q < d := Nat.lt_trans (Nat.lt_succ_self q) hq
      rw [adjacentWord.eq_2 p q] at hm
      by_cases hle : q+1 ≤ p.val
      · rw [ite_eq_left hle] at hm
        nomatch hm
      · rw [ite_eq_right hle] at hm
        by_cases hadj : p.val+1 = q+1
        · rw [ite_eq_left hadj] at hm
          cases hm with
          | head =>
              change p.val+1 = (pos p (q+1)).val
              rw [pos_val p hq]
              exact hadj
          | tail _ ht => nomatch ht
        · rw [ite_eq_right hadj] at hm
          change (r,s) ∈ (pos p q,pos p (q+1)) ::
            (adjacentWord p q ++ [(pos p q,pos p (q+1))]) at hm
          cases hm with
          | head =>
              change (pos p q).val+1 = (pos p (q+1)).val
              rw [pos_val p hqold, pos_val p hq]
          | tail _ ht =>
              rcases List.mem_append.mp ht with hm' | tail
              · have hpp : p.val+1 ≤ q := gap_of_ne hp hadj
                exact ih (Nat.lt_of_succ_le hpp) hqold r s hm'
              · cases tail with
                | head =>
                    change (pos p q).val+1 = (pos p (q+1)).val
                    rw [pos_val p hqold, pos_val p hq]
                | tail _ ht => nomatch ht

open SWP

theorem adjacentWord_odd {d : Nat} (p : Fin d) : ∀ q,
    p.val < q → q < d → ∃ k, (adjacentWord p q).length = 2*k+1 := by
  intro q
  induction q with
  | zero => intro hp hq; exact False.elim (Nat.not_lt_zero _ hp)
  | succ q ih =>
      intro hp hq
      rw [adjacentWord.eq_2 p q]
      by_cases hle : q+1 ≤ p.val
      · exact False.elim ((Nat.not_le_of_gt hp) hle)
      · rw [ite_eq_right hle]
        by_cases hadj : p.val+1 = q+1
        · rw [ite_eq_left hadj]
          exact ⟨0,rfl⟩
        · rw [ite_eq_right hadj]
          obtain ⟨k,hk⟩ := ih (Nat.lt_of_succ_le (gap_of_ne hp hadj))
            (Nat.lt_trans (Nat.lt_succ_self q) hq)
          refine ⟨k+1,?_⟩
          rw [List.length_append, List.length_append, hk]
          change (1 + ((2*k+1) + 1)) = 2*(k+1)+1
          rw [Nat.mul_succ]
          calc
            1 + (2*k+1+1) = (2*k+1+1)+1 := Nat.add_comm _ _
            _ = 2*k+(1+1)+1 := congrArg (fun t => t+1) (Nat.add_assoc (2*k) 1 1)
            _ = 2*k+2+1 := by rw [show (1:Nat)+1 = 2 from rfl]

/-- Orient an arbitrary proper transposition before applying the bubble word. -/
def bubble {d : Nat} (q : Fin d × Fin d) : List (Fin d × Fin d) :=
  if q.1.val < q.2.val then adjacentWord q.1 q.2.val
  else adjacentWord q.2 q.1.val

theorem bubble_local {d : Nat} {q : Fin d × Fin d}
    (hq : q.1 ≠ q.2) : ∀ r ∈ bubble q, r.1.val+1 = r.2.val := by
  obtain ⟨a,b⟩ := q
  change a ≠ b at hq
  have hne : a.val ≠ b.val := fun e => hq (Fin.ext e)
  unfold bubble
  dsimp only
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab]
    rintro ⟨r,s⟩ hm
    exact adjacentWord_local a b.val hab b.isLt r s hm
  · have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hab)
      (fun e => hne e.symm)
    rw [ite_eq_right hab]
    rintro ⟨r,s⟩ hm
    exact adjacentWord_local b a.val hba a.isLt r s hm

theorem bubble_odd {d : Nat} {q : Fin d × Fin d}
    (hq : q.1 ≠ q.2) : ∃ k, (bubble q).length = 2*k+1 := by
  obtain ⟨a,b⟩ := q
  change a ≠ b at hq
  have hne : a.val ≠ b.val := fun e => hq (Fin.ext e)
  unfold bubble
  dsimp only
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab]
    exact adjacentWord_odd a b.val hab b.isLt
  · have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hab)
      (fun e => hne e.symm)
    rw [ite_eq_right hab]
    exact adjacentWord_odd b a.val hba a.isLt

theorem bubble_apply {d : Nat} {q : Fin d × Fin d}
    (hq : q.1 ≠ q.2) (x : Fin d) :
    pairApply (bubble q) x = swap q.1 q.2 x := by
  obtain ⟨a,b⟩ := q
  change a ≠ b at hq
  have hne : a.val ≠ b.val := fun e => hq (Fin.ext e)
  unfold bubble
  dsimp only
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab]
    rw [adjacentWord_apply a b.val hab b.isLt, pos_spec a b.isLt]
  · have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hab)
      (fun e => hne e.symm)
    rw [ite_eq_right hab]
    rw [adjacentWord_apply b a.val hba a.isLt, pos_spec b a.isLt]
    exact ThreeCycleWidth.swap_commute b a x

/-- Bubble every transposition in a list. -/
def bubbleAll {d : Nat} : List (Fin d × Fin d) -> List (Fin d × Fin d)
  | [] => []
  | q :: qs => bubble q ++ bubbleAll qs

theorem bubbleAll_local {d : Nat} {qs : List (Fin d × Fin d)}
    (proper : ∀ q ∈ qs, q.1 ≠ q.2) : ∀ r ∈ bubbleAll qs, r.1.val+1 = r.2.val := by
  induction qs with
  | nil => intros _ h; nomatch h
  | cons q qs ih =>
      intro r hr
      rw [bubbleAll] at hr
      rcases List.mem_append.mp hr with hfirst | htail
      · exact bubble_local (proper q (List.Mem.head _)) r hfirst
      · exact ih (fun z hz => proper z (List.Mem.tail q hz)) r htail

theorem bubbleAll_apply {d : Nat} {qs : List (Fin d × Fin d)}
    (proper : ∀ q ∈ qs, q.1 ≠ q.2) (x : Fin d) :
    pairApply (bubbleAll qs) x = pairApply qs x := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      rw [bubbleAll, pairApply_append]
      change pairApply (bubble q) (pairApply (bubbleAll qs) x) =
        swap q.1 q.2 (pairApply qs x)
      rw [bubble_apply (proper q (List.Mem.head _))]
      rw [ih (fun z hz => proper z (List.Mem.tail q hz))]

theorem bubbleAll_paired {d : Nat} {qs : List (Fin d × Fin d)}
    (proper : ∀ q ∈ qs, q.1 ≠ q.2) (hp : Paired qs) : Paired (bubbleAll qs) := by
  have even_of_odd' {u v w : List (Fin d × Fin d)} {a b c : Nat}
      (hu : u.length = 2*a+1) (hv : v.length = 2*b+1) (hw : w.length = 2*c) :
      ∃ k, (u ++ v ++ w).length = 2*k := by
    refine ⟨a+b+1+c,?_⟩
    rw [List.length_append, List.length_append, hu, hv, hw]
    calc
      (2*a+1)+(2*b+1)+2*c = ((2*a+1)+(2*b+1))+2*c := rfl
      _ = ((2*a+2*b)+(1+1))+2*c := by
        rw [Nat.add_add_add_comm (2*a) 1 (2*b) 1]
      _ = (2*a+2*b)+(2+2*c) := Nat.add_assoc (2*a+2*b) 2 (2*c)
      _ = 2*(a+b)+2*(c+1) := by
        rw [Nat.mul_add 2 a b, Nat.mul_add 2 c 1, Nat.add_comm 2 (2*c)]
      _ = 2*(a+b+c+1) := (Nat.mul_add 2 (a+b) (c+1)).symm
      _ = 2*(a+b+1+c) := congrArg (fun t => 2*t) (Nat.add_right_comm (a+b) c 1)
  induction hp with
  | nil => exact Paired.nil
  | cons a b qs hp ih =>
      obtain ⟨ka,ha⟩ := bubble_odd (proper a (List.Mem.head _))
      obtain ⟨kb,hb⟩ := bubble_odd (proper b (List.Mem.tail a (List.Mem.head _)))
      rw [bubbleAll.eq_def]
      dsimp only
      rw [bubbleAll.eq_def]
      dsimp only
      rw [← List.append_assoc]
      obtain ⟨kc,hkc⟩ := paired_length (bubbleAll qs)
        (ih (fun z hz => proper z (List.Mem.tail a (List.Mem.tail b hz))))
      obtain ⟨k,hk⟩ := even_of_odd' (u := bubble a) (v := bubble b)
        (w := bubbleAll qs) ha hb
        hkc
      exact paired_of_even _ k hk

def adjacentIndices {d : Nat} {q : Fin (d+2) × Fin (d+2)}
    (h : q.1.val+1 = q.2.val) : Fin (d+1) :=⟨q.1.val,Nat.lt_of_succ_le (Nat.le_trans (Nat.le_of_eq h) (Nat.le_pred_of_lt q.2.isLt))⟩

theorem adjacent_product {d : Nat} (i j : Fin (d+1)) (x : Fin (d+2)) :
    powF (compF (gen d i) (genInv d j)) 1 x =
      swap (finPos d i) (finNext d i) (swap (finPos d j) (finNext d j) x) := by
  unfold gen genInv compF powF
  change swap (finPos d i) (finNext d i)
    (swap (finP0 d) (finP1 d)
      (swap (finP0 d) (finP1 d) (swap (finPos d j) (finNext d j) x))) = _
  rw [swap_invol (finP0 d) (finP1 d)]

end SWP.AdjacentSorting
