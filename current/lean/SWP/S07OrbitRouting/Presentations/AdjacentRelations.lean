import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Adjacent-generator relations for alternating models (7.12 relations core)

`orbit-tags.tex`, Lemma 7.12 (`lem:orbit-presentation`, "A presentation
for alternating models", lines 446–460).  The generators are
`a_i = (i i+1)(1 2)` for `1 ≤ i < d`, with relations
`a_1 = 1` and `(a_i a_j^{-1})^{m_ij} = 1` (`i ≠ j`), where
`m_ij = 3` if `|i - j| = 1` and `m_ij = 2` otherwise.

The concrete generators satisfy these relations pointwise on `Fin (D+2)`.
They are indexed by `Fin (D+1)`, with index `0` representing `a_1`.
`FreePresentation` proves the kernel statement for the presentation.
-/

namespace SWP.AdjacentRelations

variable {α : Type}

/-! ## Transpositions on an arbitrary decidable type -/

def swap [DecidableEq α] (p q : α) (x : α) : α :=
  if x = p then q else if x = q then p else x

theorem swap_eq_self_of_eq [DecidableEq α] (p x : α) : swap p p x = x := by
  unfold swap
  by_cases hx : x = p
  · rw [ite_eq_left hx]
    exact hx.symm
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem swap_left [DecidableEq α] (p q : α) : swap p q p = q := by
  unfold swap
  rw [ite_eq_left rfl]

theorem swap_right [DecidableEq α] (p q : α) (hpq : p ≠ q) :
    swap p q q = p := by
  unfold swap
  have h : ¬ q = p := fun e => hpq e.symm
  rw [ite_eq_right h, ite_eq_left rfl]

theorem swap_other [DecidableEq α] (p q x : α) (hxp : x ≠ p) (hxq : x ≠ q) :
    swap p q x = x := by
  unfold swap
  rw [ite_eq_right hxp, ite_eq_right hxq]

theorem swap_invol [DecidableEq α] (p q x : α) :
    swap p q (swap p q x) = x := by
  by_cases hpq : p = q
  · subst hpq
    rw [swap_eq_self_of_eq p x, swap_eq_self_of_eq p x]
  · by_cases hxp : x = p
    · rw [hxp, swap_left p q, swap_right p q hpq]
    · by_cases hxq : x = q
      · rw [hxq, swap_right p q hpq, swap_left p q]
      · rw [swap_other p q x hxp hxq, swap_other p q x hxp hxq]

/-! ## Composition and powers -/

def compF (f g : α → α) : α → α := fun x => f (g x)

def powF (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (powF f n x)

theorem powF_congr {f g : α → α} (h : ∀ x, f x = g x) :
    ∀ n x, powF f n x = powF g n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      change f (powF f n x) = g (powF g n x)
      rw [h (powF f n x), ih x]

/-! ## Order of products of two transpositions -/

theorem swap_disjoint_prod_two [DecidableEq α] (p q r s : α)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (x : α) :
    powF (compF (swap p q) (swap r s)) 2 x = x := by
  change swap p q (swap r s (swap p q (swap r s x))) = x
  by_cases hxp : x = p
  · rw [hxp, swap_other r s p hpr hps, swap_left p q,
      swap_other r s q hqr hqs, swap_right p q hpq]
  · by_cases hxq : x = q
    · rw [hxq, swap_other r s q hqr hqs, swap_right p q hpq,
        swap_other r s p hpr hps, swap_left p q]
    · by_cases hxr : x = r
      · rw [hxr, swap_left r s, swap_other p q s (fun e => hps e.symm)
            (fun e => hqs e.symm),
          swap_right r s hrs,
          swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm)]
      · by_cases hxs : x = s
        · rw [hxs, swap_right r s hrs,
            swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
            swap_left r s,
            swap_other p q s (fun e => hps e.symm) (fun e => hqs e.symm)]
        · rw [swap_other r s x hxr hxs, swap_other p q x hxp hxq,
            swap_other r s x hxr hxs, swap_other p q x hxp hxq]

theorem swap_share_order_three [DecidableEq α] (p q r : α)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (x : α) :
    powF (compF (swap p q) (swap q r)) 3 x = x := by
  change swap p q (swap q r (swap p q (swap q r (swap p q (swap q r x))))) = x
  by_cases hxp : x = p
  · rw [hxp, swap_other q r p hpq hpr, swap_left p q, swap_left q r,
      swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
      swap_right q r hqr, swap_right p q hpq]
  · by_cases hxq : x = q
    · rw [hxq, swap_left q r,
        swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
        swap_right q r hqr, swap_right p q hpq,
        swap_other q r p hpq hpr, swap_left p q]
    · by_cases hxr : x = r
      · rw [hxr, swap_right q r hqr, swap_right p q hpq,
          swap_other q r p hpq hpr, swap_left p q, swap_left q r,
          swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm)]
      · have hfx : compF (swap p q) (swap q r) x = x := by
          change swap p q (swap q r x) = x
          rw [swap_other q r x hxq hxr, swap_other p q x hxp hxq]
        change compF (swap p q) (swap q r)
            (compF (swap p q) (swap q r)
              (compF (swap p q) (swap q r) x)) = x
        rw [hfx, hfx, hfx]

theorem swap_share_order_three_rev [DecidableEq α] (p q r : α)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (x : α) :
    powF (compF (swap q r) (swap p q)) 3 x = x := by
  change swap q r (swap p q (swap q r (swap p q (swap q r (swap p q x))))) = x
  by_cases hxp : x = p
  · rw [hxp, swap_left p q, swap_left q r,
      swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
      swap_right q r hqr, swap_right p q hpq, swap_other q r p hpq hpr]
  · by_cases hxq : x = q
    · rw [hxq, swap_right p q hpq, swap_other q r p hpq hpr,
        swap_left p q, swap_left q r,
        swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
        swap_right q r hqr]
    · by_cases hxr : x = r
      · rw [hxr, swap_other p q r (fun e => hpr e.symm) (fun e => hqr e.symm),
          swap_right q r hqr, swap_right p q hpq,
          swap_other q r p hpq hpr, swap_left p q, swap_left q r]
      · have hfx : compF (swap q r) (swap p q) x = x := by
          change swap q r (swap p q x) = x
          rw [swap_other p q x hxp hxq, swap_other q r x hxq hxr]
        change compF (swap q r) (swap p q)
            (compF (swap q r) (swap p q)
              (compF (swap q r) (swap p q) x)) = x
        rw [hfx, hfx, hfx]

/-! ## Adjacent generators on `Fin (d+2)` -/

def finZero (d : Nat) : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩

def finP0 (d : Nat) : Fin (d + 2) := ⟨0, Nat.zero_lt_succ (d + 1)⟩

def finP1 (d : Nat) : Fin (d + 2) :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩

def finPos (d : Nat) (i : Fin (d + 1)) : Fin (d + 2) :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (d + 1))⟩

def finNext (d : Nat) (i : Fin (d + 1)) : Fin (d + 2) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def gen (d : Nat) (i : Fin (d + 1)) : Fin (d + 2) → Fin (d + 2) :=
  compF (swap (finPos d i) (finNext d i)) (swap (finP0 d) (finP1 d))

def genInv (d : Nat) (i : Fin (d + 1)) : Fin (d + 2) → Fin (d + 2) :=
  compF (swap (finP0 d) (finP1 d)) (swap (finPos d i) (finNext d i))

theorem gen_inv_left (d : Nat) (j : Fin (d + 1)) (x : Fin (d + 2)) :
    genInv d j (gen d j x) = x := by
  unfold gen genInv compF
  rw [swap_invol (finPos d j) (finNext d j),
    swap_invol (finP0 d) (finP1 d)]

theorem gen_inv_right (d : Nat) (j : Fin (d + 1)) (x : Fin (d + 2)) :
    gen d j (genInv d j x) = x := by
  unfold gen genInv compF
  rw [swap_invol (finP0 d) (finP1 d),
    swap_invol (finPos d j) (finNext d j)]

def relExp (d : Nat) (i j : Fin (d + 1)) : Nat :=
  if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then 3 else 2

theorem finPos_zero (d : Nat) : finPos d (finZero d) = finP0 d := by
  apply Fin.ext
  rfl

theorem finNext_zero (d : Nat) : finNext d (finZero d) = finP1 d := by
  apply Fin.ext
  rfl

theorem gen_zero (d : Nat) (x : Fin (d + 2)) :
    gen d (finZero d) x = x := by
  unfold gen compF
  rw [finPos_zero, finNext_zero]
  exact swap_invol (finP0 d) (finP1 d) x

theorem fin_ne_of_val_ne {n : Nat} {x y : Fin n} (h : x.val ≠ y.val) :
    x ≠ y :=
  fun e => h (congrArg Fin.val e)

theorem fin_ne_of_val_lt {n : Nat} {x y : Fin n} (h : x.val < y.val) :
    x ≠ y := by
  intro e
  have hv : x.val = y.val := congrArg Fin.val e
  rw [hv] at h
  exact Nat.lt_irrefl y.val h

theorem adjacent_relations (d : Nat) (i j : Fin (d + 1)) (hij : i ≠ j)
    (x : Fin (d + 2)) :
    powF (compF (gen d i) (genInv d j)) (relExp d i j) x = x := by
  have hcomp : ∀ y : Fin (d + 2),
      compF (gen d i) (genInv d j) y =
        compF (swap (finPos d i) (finNext d i))
          (swap (finPos d j) (finNext d j)) y := by
    intro y
    unfold gen genInv compF
    rw [swap_invol (finP0 d) (finP1 d)]
  have hred := powF_congr hcomp (relExp d i j) x
  rw [hred]
  by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · unfold relExp
    rw [ite_eq_left hadj]
    cases hadj with
    | inl h1 =>
        have hpj : finPos d j = finNext d i := Fin.ext h1.symm
        rw [hpj]
        have hp : finPos d i ≠ finNext d i := by
          apply fin_ne_of_val_lt
          exact Nat.lt_succ_self i.val
        have hq : finNext d i ≠ finNext d j := by
          apply fin_ne_of_val_lt
          have hv : (finNext d i).val < (finNext d j).val := by
            change i.val + 1 < j.val + 1
            rw [← h1]
            exact Nat.lt_succ_self (i.val + 1)
          exact hv
        have hr : finPos d i ≠ finNext d j := by
          apply fin_ne_of_val_lt
          change i.val < j.val + 1
          rw [← h1]
          exact Nat.lt_trans (Nat.lt_succ_self i.val)
            (Nat.lt_succ_self (i.val + 1))
        exact swap_share_order_three (finPos d i) (finNext d i)
          (finNext d j) hp hq hr x
    | inr h1 =>
        have hpi : finPos d i = finNext d j := Fin.ext h1.symm
        rw [hpi]
        have hp : finPos d j ≠ finNext d j := by
          apply fin_ne_of_val_lt
          exact Nat.lt_succ_self j.val
        have hq : finNext d j ≠ finNext d i := by
          apply fin_ne_of_val_lt
          change j.val + 1 < i.val + 1
          rw [← h1]
          exact Nat.lt_succ_self (j.val + 1)
        have hr : finPos d j ≠ finNext d i := by
          apply fin_ne_of_val_lt
          change j.val < i.val + 1
          rw [← h1]
          exact Nat.lt_trans (Nat.lt_succ_self j.val)
            (Nat.lt_succ_self (j.val + 1))
        exact swap_share_order_three_rev (finPos d j) (finNext d j)
          (finNext d i) hp hq hr x
  · unfold relExp
    rw [ite_eq_right hadj]
    have hne_val : i.val ≠ j.val := by
      intro e
      exact hij (Fin.ext e)
    have h1 : i.val + 1 ≠ j.val := fun e => hadj (Or.inl e)
    have h2 : j.val + 1 ≠ i.val := fun e => hadj (Or.inr e)
    have hp : finPos d i ≠ finNext d i := by
      apply fin_ne_of_val_lt
      exact Nat.lt_succ_self i.val
    have hpr : finPos d i ≠ finPos d j := by
      apply fin_ne_of_val_ne
      exact hne_val
    have hps : finPos d i ≠ finNext d j := by
      apply fin_ne_of_val_ne
      exact fun e => h2 e.symm
    have hqr : finNext d i ≠ finPos d j := by
      apply fin_ne_of_val_ne
      exact h1
    have hqs : finNext d i ≠ finNext d j := by
      apply fin_ne_of_val_ne
      exact fun e => hne_val (Nat.succ.inj e)
    have hrs : finPos d j ≠ finNext d j := by
      apply fin_ne_of_val_lt
      exact Nat.lt_succ_self j.val
    exact swap_disjoint_prod_two (finPos d i) (finNext d i)
      (finPos d j) (finNext d j) hp hpr hps hqr hqs hrs x

end SWP.AdjacentRelations
