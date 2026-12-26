import SWP.S07OrbitRouting.Presentations.AdjacentSuffix

/-! # Finite-range Coxeter rules and suffix transport

The original presentation supplies only `Fin d` generators.  `Rules G b k`
therefore asks for the involution/braid/commutation equations only below `k`.
Every index used in a transport proof is checked against that same bound.
-/

namespace SWP.AdjacentRange

open SWP.PositiveWalk SWP.AdjacentInvolutions SWP.AdjacentSuffix

variable {n : Nat} {G : FinGroup n}

structure Rules (G : FinGroup n) (b : Nat -> Fin n) (k : Nat) : Prop where
  square : ∀ i, i < k -> G.mul (b i) (b i) = G.one
  braid : ∀ i j, i < k -> j < k -> (i+1 = j ∨ j+1 = i) ->
    ∀ x : Fin n,
      G.mul (b i) (G.mul (b j) (G.mul (b i) x)) =
        G.mul (b j) (G.mul (b i) (G.mul (b j) x))
  far : ∀ i j, i < k -> j < k -> ¬(i+1 = j ∨ j+1 = i) -> i ≠ j ->
    G.mul (b i) (b j) = G.mul (b j) (b i)

theorem Rules.restrict {b : Nat -> Fin n} {k l : Nat} (h : Rules G b k) (hl : l ≤ k) :
    Rules G b l where
  square i hi := h.square i (Nat.lt_of_lt_of_le hi hl)
  braid i j hi hj := h.braid i j (Nat.lt_of_lt_of_le hi hl)
    (Nat.lt_of_lt_of_le hj hl)
  far i j hi hj := h.far i j (Nat.lt_of_lt_of_le hi hl)
    (Nat.lt_of_lt_of_le hj hl)

theorem inverse_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k)
    {i : Nat} (hi : i < k) : G.inv (b i) = b i := by
  apply inv_eq_of_mul_eq_one G
  exact h.square i hi

theorem far_before_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k)
    {i j : Nat} (hij : i+1 < j) (hj : j < k) :
    G.mul (b i) (b j) = G.mul (b j) (b i) := by
  have hi : i < k := Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self i) hij) hj
  have hlt : i < j := Nat.lt_trans (Nat.lt_succ_self i) hij
  have hn1 : i+1 ≠ j := Nat.ne_of_lt hij
  have hn2 : j+1 ≠ i := by
    intro he
    exact (Nat.not_le_of_lt hlt (Nat.le_trans (Nat.le_succ j) (Nat.le_of_eq he))).elim
  exact h.far i j hi hj (fun hh => hh.elim hn1 hn2) (Nat.ne_of_lt hlt)

/-- Far commutation, with every index kept in the available range. -/
theorem suffix_commute_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k) {i : Nat} :
    ∀ lo hi : Nat, lo ≤ hi → hi < k → i < k → hi+1 < i →
      G.mul (suffix G b lo hi) (b i) = G.mul (b i) (suffix G b lo hi) := by
  intro lo hi hlo hik hiK hk
  induction hi generalizing lo i with
  | zero =>
      have hl : lo = 0 := Nat.eq_zero_of_le_zero hlo
      subst lo
      have hn1 : (0 : Nat)+1 ≠ i := Nat.ne_of_lt hk
      have hn2 : ¬ i+1 = 0 := by
        intro he
        have hzero : i ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self 0) hk)
        exact hzero (congrArg Nat.pred he)
      have hne : (0 : Nat) ≠ i := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self 0) hk)
      exact h.far 0 i (Nat.zero_lt_of_lt hiK) hiK (fun hh => hh.elim hn1 hn2) hne
  | succ hi ih =>
      have htop : hi+1 < k := hik
      have hprev : hi < k := Nat.lt_trans (Nat.lt_succ_self hi) hik
      have hn1 : (hi+1)+1 ≠ i := by
        intro he
        exact (Nat.not_le_of_lt hk (Nat.le_of_eq he.symm)).elim
      have hn2 : ¬ i+1 = hi+1 := by
        intro he
        have hbad : i ≤ hi+1+1 :=
          Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_of_eq (Nat.succ.inj he)))
        exact (Nat.not_le_of_lt hk hbad).elim
      have hne : i ≠ hi+1 := by
        intro he
        rw [he] at hk
        exact (Nat.not_succ_le_self _ (Nat.le_of_lt hk)).elim
      cases Nat.eq_or_lt_of_le hlo with
      | inl he =>
          subst lo
          rw [suffix_single]
          exact (h.far i (hi+1) hiK htop (fun hh => hh.elim hn2 hn1) hne).symm
      | inr hlt =>
          rw [suffix_step hlt, Nat.succ_sub_one]
          calc
            G.mul (G.mul (b (hi+1)) (suffix G b lo hi)) (b i) =
                G.mul (b (hi+1)) (G.mul (suffix G b lo hi) (b i)) := G.mul_assoc _ _ _
            _ = G.mul (b (hi+1)) (G.mul (b i) (suffix G b lo hi)) := by
              rw [ih lo (Nat.le_of_lt_succ hlt) hprev hiK
                (Nat.lt_trans (Nat.lt_succ_self (hi+1)) hk)]
            _ = G.mul (b i) (G.mul (b (hi+1)) (suffix G b lo hi)) := by
              calc
                G.mul (b (hi+1)) (G.mul (b i) (suffix G b lo hi)) =
                    G.mul (G.mul (b (hi+1)) (b i)) (suffix G b lo hi) :=
                  (G.mul_assoc _ _ _).symm
                _ = G.mul (G.mul (b i) (b (hi+1))) (suffix G b lo hi) := by
                  rw [h.far i (hi+1) hiK htop (fun hh => hh.elim hn2 hn1) hne]
                _ = G.mul (b i) (G.mul (b (hi+1)) (suffix G b lo hi)) := G.mul_assoc _ _ _

/-- The adjacent braid collapse at the top, requiring only indices below `k`. -/
theorem suffix_adjacent_head_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k)
    {lo hi : Nat} (hlo : lo < hi) (hik : hi < k) :
    G.mul (suffix G b lo hi) (b hi) = G.mul (b (hi-1)) (suffix G b lo hi) := by
  have hb : lo.succ = hi ∨ lo+1 < hi := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlo)
  cases hb with
  | inl he =>
      have hh : hi = lo.succ := he.symm
      subst hi
      rw [suffix_step hlo, Nat.succ_sub_one, suffix_single, G.mul_assoc]
      simpa only [G.mul_one, suffix_single] using
        h.braid lo.succ lo hik (Nat.lt_trans hlo hik) (Or.inr rfl) G.one
  | inr hlt =>
      rw [suffix_step hlo]
      cases hi with
      | zero => exact False.elim (Nat.not_lt_zero _ hlt)
      | succ p =>
          have hplt : lo < p := Nat.lt_of_succ_lt_succ hlt
          rw [Nat.succ_sub_one, suffix_step hplt]
          have hpos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le lo) hplt
          have hzero : p-1+1 < p+1 := by
            rw [Nat.sub_add_cancel hpos]
            exact Nat.lt_succ_self p
          have hlo_le : lo ≤ p-1 := Nat.le_pred_of_lt hplt
          have hcomm := suffix_commute_at (i := p+1) h lo (p-1) hlo_le
            (Nat.lt_trans (Nat.sub_lt hpos (by decide))
              (Nat.lt_trans (Nat.lt_succ_self p) hik)) hik hzero
          calc
            G.mul (G.mul (b (p+1)) (G.mul (b p) (suffix G b lo (p-1)))) (b (p+1)) =
                G.mul (b (p+1)) (G.mul (G.mul (b p) (suffix G b lo (p-1))) (b (p+1))) :=
              G.mul_assoc _ _ _
            _ = G.mul (b (p+1)) (G.mul (b p) (G.mul (suffix G b lo (p-1)) (b (p+1)))) := by
              rw [G.mul_assoc]
            _ = G.mul (b (p+1)) (G.mul (b p) (G.mul (b (p+1)) (suffix G b lo (p-1)))) := by
              rw [hcomm]
            _ = G.mul (b p) (G.mul (b (p+1)) (G.mul (b p) (suffix G b lo (p-1)))) :=
              h.braid (p+1) p hik (Nat.lt_trans (Nat.lt_succ_self p) hik) (Or.inr rfl) _

/-- Transport at an interior or higher letter. -/
theorem suffix_apply_greater_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k) :
    ∀ lo hi i : Nat, hi < k → lo < i → lo ≤ hi → i ≤ hi →
      G.mul (suffix G b lo hi) (b i) = G.mul (b (i-1)) (suffix G b lo hi) := by
  intro lo hi i hik hlo hle hie
  let j := hi-i
  have hhigh : i+j = hi := by
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hie
  have hkcopy : i+j < k := by rw [hhigh]; exact hik
  rw [← hhigh]
  clear hhigh
  revert hkcopy
  induction j with
  | zero =>
      intro hkcopy
      rw [Nat.add_zero]
      exact suffix_adjacent_head_at h hlo hkcopy
  | succ j ih =>
      intro hkcopy
      have hstep : i+j+1 < k := hkcopy
      rw [show i+(j+1) = i+j+1 from by rw [Nat.add_assoc]]
      have hhead : lo < i+j+1 := by
        rw [Nat.add_assoc]
        exact Nat.lt_trans hlo (Nat.add_lt_add_left (Nat.succ_pos j) i)
      rw [suffix_step hhead, Nat.add_sub_cancel, G.mul_assoc,
        ih (Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_self j) i) hkcopy)]
      have hpos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le lo) hlo
      have hbad : i-1+1 < i+j+1 := by
        rw [Nat.sub_add_cancel hpos]
        exact Nat.add_lt_add_left (Nat.succ_pos j) i
      have hbad2 : i-1+1 < i+j+2 := by
        rw [Nat.sub_add_cancel hpos, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.succ_pos (j+1)) i
      have hnadj : ¬(i-1+1 = i+j+1 ∨ i+j+2 = i-1) := by
        rintro (he | he)
        · have eq : i = i+j+1 :=
            (Nat.sub_add_cancel hpos).symm.trans he
          have lt : i < i+j+1 := by
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left (Nat.succ_pos j) i
          exact (Nat.ne_of_lt lt eq).elim
        · have lt : i-1 < i+j+2 := Nat.lt_trans (Nat.lt_succ_self (i-1)) hbad2
          exact (Nat.ne_of_lt lt he.symm).elim
      have hleft : i-1+1 < i+j+1 := hbad
      calc
        G.mul (b (i+j+1)) (G.mul (b (i-1)) (suffix G b lo (i+j))) =
            G.mul (G.mul (b (i+j+1)) (b (i-1))) (suffix G b lo (i+j)) :=
          (G.mul_assoc _ _ _).symm
        _ = G.mul (G.mul (b (i-1)) (b (i+j+1))) (suffix G b lo (i+j)) := by
          rw [(far_before_at (k := k) h hleft hstep).symm]
        _ = G.mul (b (i-1)) (G.mul (b (i+j+1)) (suffix G b lo (i+j))) := G.mul_assoc _ _ _

/-- Shortening at the bottom needs only the bottom involution. -/
theorem suffix_extend_bottom_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k) :
    ∀ lo hi : Nat, lo ≤ hi → hi < k →
      G.mul (suffix G b lo hi) (b lo) = suffix G b (lo+1) hi := by
  intro lo hi hlo hik
  induction hi generalizing lo with
  | zero =>
      have hl : lo = 0 := Nat.eq_zero_of_le_zero hlo
      subst lo
      rw [suffix_single, suffix_nil 1 0 (Nat.lt_succ_self 0)]
      exact h.square 0 hik
  | succ hi ih =>
      have hprev : hi < k := Nat.lt_trans (Nat.lt_succ_self hi) hik
      cases Nat.eq_or_lt_of_le hlo with
      | inl he =>
          subst lo
          rw [suffix_single, suffix_nil (hi+2) (hi+1) (Nat.lt_succ_self (hi+1))]
          exact h.square (hi+1) hik
      | inr hlt =>
          rw [suffix_step hlt, Nat.succ_sub_one, G.mul_assoc,
            ih lo (Nat.le_of_lt_succ hlt) hprev]
          have hl : lo ≤ hi := Nat.le_of_lt_succ hlt
          cases Nat.eq_or_lt_of_le hl with
          | inl he =>
              subst lo
              rw [suffix_nil (hi+1) hi (Nat.lt_succ_self hi), G.mul_one, suffix_single]
          | inr hlt' => exact (suffix_step (G := G) (b := b) (Nat.succ_lt_succ hlt')).symm

/-- Commutation from below, with finite range checks. -/
theorem suffix_apply_lower_at {b : Nat -> Fin n} {k : Nat} (h : Rules G b k) {i : Nat} :
    ∀ lo hi : Nat, i+1 < lo → lo ≤ hi → hi < k →
      G.mul (suffix G b lo hi) (b i) = G.mul (b i) (suffix G b lo hi) := by
  intro lo hi hilo hlo hik
  induction hi generalizing lo i with
  | zero =>
      have hl : lo = 0 := Nat.eq_zero_of_le_zero hlo
      exact False.elim (Nat.not_lt_zero (i+1) (hl ▸ hilo))
  | succ hi ih =>
      cases Nat.eq_or_lt_of_le hlo with
      | inl he =>
          subst lo
          rw [suffix_single]
          exact (far_before_at (i := i) (j := hi+1) h hilo hik).symm
      | inr hlt =>
          rw [suffix_step hlt, Nat.succ_sub_one]
          have htop : i+1 < hi+1 := Nat.lt_trans hilo hlt
          have hprev : hi < k := Nat.lt_trans (Nat.lt_succ_self hi) hik
          calc
            G.mul (G.mul (b (hi+1)) (suffix G b lo hi)) (b i) =
                G.mul (b (hi+1)) (G.mul (suffix G b lo hi) (b i)) := G.mul_assoc _ _ _
            _ = G.mul (b (hi+1)) (G.mul (b i) (suffix G b lo hi)) := by
              rw [ih lo hilo (Nat.le_of_lt_succ hlt) hprev]
            _ = G.mul (G.mul (b (hi+1)) (b i)) (suffix G b lo hi) := (G.mul_assoc _ _ _).symm
            _ = G.mul (G.mul (b i) (b (hi+1))) (suffix G b lo hi) := by
              rw [(far_before_at (i := i) (j := hi+1) h htop hik).symm]
            _ = G.mul (b i) (G.mul (b (hi+1)) (suffix G b lo hi)) := G.mul_assoc _ _ _

end SWP.AdjacentRange
