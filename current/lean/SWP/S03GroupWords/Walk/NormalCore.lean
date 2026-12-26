import SWP.S03GroupWords.Walk.CoreDescent

namespace SWP
open SWP.Probability SWP.PositiveWalk
variable {n a : Nat}
variable (G : FinGroup n) (S : Fin a → Fin n) (U : Fin n → Prop) [DecidablePred U]

/-- Stable one-prefix extensions are invariance under each generator. -/
theorem normal_of_stable (st : WordCore G S U depth)
    (hs : ∀ i : Fin a, ∀ (w : PositiveWord a) (hw : w ∈ st.words) x,
      (st.extend (G := G) (S := S) (U := U) w hw i).I x ↔ st.I x) :
    GeneratorNormal G S st.I := by
  have forward (i : Fin a) : ∀ x,
      st.I x → st.I (conjugate G (S i) x) := by
    intro x hx
    apply (st.core (conjugate G (S i) x)).mpr
    intro b hb
    obtain ⟨w, hw, rfl⟩ := SWP.Sweep.mem_map_cases hb
    have hh := (hs i w hw x).mpr hx
    rw [← conjugate_mul]
    exact hh (G.mul (evalPositive G S w) (S i))
      (mem_append_right (st.words.map (evalPositive G S)) (List.Mem.head _))
  have hinj : ∀ (i : Fin a) (p q : Fin n),
      conjugate G (S i) p = conjugate G (S i) q → p = q := by
    intro i p q he
    calc
      p = conjugate G (G.inv (S i)) (conjugate G (S i) p) := by
        rw [← conjugate_mul, G.inv_mul, conjugate_one]
      _ = conjugate G (G.inv (S i)) (conjugate G (S i) q) := by rw [he]
      _ = q := by rw [← conjugate_mul, G.inv_mul, conjugate_one]
  intro i x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := SWP.onto_image
      (fun z => st.I (conjugate G (S i) z)) (fun z => conjugate G (S i) z)
      (fun p hp => forward i (conjugate G (S i) p) hp)
        (fun p q _ _ heqp => hinj i p q heqp) x hx
    rw [← he]
    exact hy
  · exact forward i x

/-- Induction on a positive word upgrades generator invariance to global
invariance under its evaluation. -/
theorem stability_through_word (G : FinGroup n) (S : Fin a → Fin n)
    (I : Fin n → Prop) (hs : GeneratorNormal G S I) :
    ∀ w : PositiveWord a, ∀ x, I (conjugate G (evalPositive G S w) x) ↔ I x
  | [], x => by
      rw [show evalPositive G S [] = G.one from rfl, conjugate_one]
  | i :: w, x => by
      rw [show evalPositive G S (i :: w) = G.mul (S i) (evalPositive G S w) from rfl,
        conjugate_mul]
      exact (hs i (conjugate G (evalPositive G S w) x)).trans
        (stability_through_word G S I hs w x)

/-- Invariance under every prefix of the whole group. -/
def CoreNormal (G : FinGroup n) (I : Fin n → Prop) : Prop :=
  ∀ g x : Fin n, I (conjugate G g x) ↔ I x

/-- Bounded induction on the local doubling budget. -/
theorem bounded_normal_core : ∀ (B r D : Nat), D + r = B →
    Generates G S → ∀ st : WordCore G S U D, @coreCard _ st.I st.decI ≤ 2 ^ r →
    ∃ d : Nat, ∃ st' : WordCore G S U d, d ≤ B ∧ CoreNormal G st'.I := by
  intro B r
  induction r with
  | zero =>
      intro D hdepth hgen st hcard
      rw [Nat.pow_zero] at hcard
      cases find_total_cut (G := G) (S := S) (U := U) st with
      | inl hb =>
          obtain ⟨w, hw, i, x, hx, hout⟩ := hb
          let _ : DecidablePred (st.extend (G := G) (S := S) (U := U) w hw i).I :=
            (st.extend (G := G) (S := S) (U := U) w hw i).decI
          have hp := one_le_coreCard (G := G)
            (I := (st.extend (G := G) (S := S) (U := U) w hw i).I)
            (st.extend (G := G) (S := S) (U := U) w hw i).ops
          have hm := Nat.mul_le_mul_left 2 hp
          rw [Nat.mul_one] at hm
          have hs := extend_double_card (G := G) (S := S) (U := U) st w hw i x hx hout
          have hc := Nat.le_trans hs hcard
          have hcontra : 2 ≤ 1 := Nat.le_trans hm hc
          exact False.elim ((by decide : ¬ 2 ≤ 1) hcontra)
      | inr hs =>
          refine ⟨D, st, ?_⟩
          constructor
          · rw [Nat.add_zero] at hdepth
            exact Nat.le_of_eq hdepth
          · intro g x
            obtain ⟨w, hw⟩ := hgen g
            rw [← hw]
            exact stability_through_word G S st.I (normal_of_stable (G := G) (S := S) (U := U) st hs) w x
  | succ r ih =>
      intro D hdepth hgen st hcard
      cases find_total_cut (G := G) (S := S) (U := U) st with
      | inl hb =>
          obtain ⟨w, hw, i, x, hx, hout⟩ := hb
          let child := st.extend (G := G) (S := S) (U := U) w hw i
          have hs := extend_double_card (G := G) (S := S) (U := U) st w hw i x hx hout
          have hb' : 2 * child.card ≤ 2 * (2 ^ r) := by
            calc
              2 * child.card ≤ @coreCard _ st.I st.decI := hs
              _ ≤ 2 ^ (r + 1) := hcard
              _ = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2]
          have hchild : child.card ≤ 2 ^ r := by
            apply Nat.le_of_mul_le_mul_left hb'
            decide
          have hnext : D + 1 + r = B := by
            calc
              D + 1 + r = D + (1 + r) := Nat.add_assoc _ _ _
              _ = D + (r + 1) := by rw [Nat.add_comm 1 r]
              _ = B := hdepth
          obtain ⟨d, st', hd, hn⟩ := ih (D + 1) hnext hgen child hchild
          exact ⟨d, st', hd, hn⟩
      | inr hs =>
          refine ⟨D, st, ?_⟩
          constructor
          · exact Nat.le_trans (Nat.le_add_right D (r + 1)) (Nat.le_of_eq hdepth)
          · intro g x
            obtain ⟨w, hw⟩ := hgen g
            rw [← hw]
            exact stability_through_word G S st.I (normal_of_stable (G := G) (S := S) (U := U) st hs) w x

/-- The head-specifically constructed core class at most doubles `n` as an
indicator count. -/
theorem coreCard_le_n (I : Fin n → Prop) [DecidablePred I] : coreCard I ≤ n := by
  unfold coreCard
  have hp : ∀ x : Fin n, (if I x then 1 else 0) ≤ 1 := by
    intro x
    by_cases hx : I x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      exact Nat.zero_le 1
  have h := sumFin_const_le hp
  rw [Nat.mul_one] at h
  exact h

/-- A normal core whose formal depth and all its actual spellings satisfy the
same explicit bound as the logarithmic group-order bound. -/
theorem exists_bounded_normal_core (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U] (B : Nat)
    (hgen : Generates G S) (hU : FiniteSubgroup G U) (hn : n ≤ 2 ^ B) :
    ∃ d : Nat, ∃ st : WordCore G S U d, d ≤ B ∧ CoreNormal G st.I := by
  refine bounded_normal_core (G := G) (S := S) (U := U) B B 0
    (Nat.zero_add B) hgen (initialWordCore G S U hU) ?_
  let _ : DecidablePred (initialWordCore G S U hU).I :=
    (initialWordCore G S U hU).decI
  exact Nat.le_trans (coreCard_le_n (initialWordCore G S U hU).I) hn

end SWP
