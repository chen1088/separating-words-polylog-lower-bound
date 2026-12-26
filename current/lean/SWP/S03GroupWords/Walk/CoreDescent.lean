import SWP.S03GroupWords.Walk.WordCore

namespace SWP
open SWP.Probability SWP.PositiveWalk
variable {n a : Nat}
variable (G : FinGroup n) (S : Fin a → Fin n) (U : Fin n → Prop) [DecidablePred U] {depth : Nat}

/-- Explicit witness in response to a failed equivalence between a parent
and its one-prefix extension. -/
theorem nonIff_cut_witness {n : Nat} (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hsub : ∀ y, J y → I y) (x : Fin n) (h : ¬ (J x ↔ I x)) : I x ∧ ¬ J x := by
  by_cases hi : I x
  · refine ⟨hi, fun hj => h ?_⟩
    constructor
    · intro _; exact hi
    · intro _; exact hj
  · by_cases hj : J x
    · exact False.elim (hi (hsub x hj))
    · exact False.elim (h ⟨fun h' => (hj h').elim,
        fun h' => (hi h').elim⟩)

private theorem find_at (st : WordCore G S U depth)
    (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a) :
    ∀ xs : List (Fin n),
      ((∃ x, x ∈ xs ∧ st.I x ∧ ¬ (st.extend (G := G) (S := S) (U := U) w hw i).I x) ∨
      ∀ x, x ∈ xs →
        ((st.extend (G := G) (S := S) (U := U) w hw i).I x ↔ st.I x)) := by
  let _ : DecidablePred st.I := st.decI
  let _ := (st.extend (G := G) (S := S) (U := U) w hw i).decI
  intro xs
  induction xs with
  | nil =>
      right
      intro x hx
      cases hx
  | cons x xs ih =>
      by_cases hiff : (st.extend (G := G) (S := S) (U := U) w hw i).I x ↔ st.I x
      · cases ih with
        | inl hb =>
            obtain ⟨y, hy, hold, hout⟩ := hb
            exact Or.inl ⟨y, List.Mem.tail x hy, hold, hout⟩
        | inr hs =>
            apply Or.inr
            intro y hy
            cases hy with
            | head => exact hiff
            | tail _ hy => exact hs y hy
      · have hcase := nonIff_cut_witness st.I
          (st.extend (G := G) (S := S) (U := U) w hw i).I
          (fun y hy => extend_subset (G := G) (S := S) (U := U) st w hw i y hy) x hiff
        exact Or.inl ⟨x, List.Mem.head _, hcase.1, hcase.2⟩

private def prefixPairs {a : Nat} (ws : List (PositiveWord a)) :
    List (PositiveWord a × Fin a) :=
  Catalog.expand ws (fun w => (Catalog.points a).map (fun i => (w, i)))

private theorem prefixPairs_fst {a : Nat} {w : PositiveWord a} {i : Fin a}
    {ws : List (PositiveWord a)} (h : (w, i) ∈ prefixPairs ws) : w ∈ ws := by
  induction ws with
  | nil =>
      rw [prefixPairs] at h
      cases h
  | cons u us ih =>
      change (w, i) ∈ (Catalog.points a).map (fun j => (u, j)) ++ prefixPairs us at h
      rcases SWP.Sweep.mem_append_cases h with hm | ht
      · obtain ⟨j, hj, he⟩ := SWP.Sweep.mem_map_cases hm
        cases he
        exact List.Mem.head _
      · exact List.Mem.tail u (ih ht)

/-- Full disjunction for the finite prefix/generator search. -/
def CutSearchResult (st : WordCore G S U depth)
    (pairs : List (PositiveWord a × Fin a)) : Prop :=
  (∃ (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a) (x : Fin n),
    st.I x ∧ ¬ (st.extend (G := G) (S := S) (U := U) w hw i).I x) ∨
  ∀ p : PositiveWord a × Fin a, p ∈ pairs →
    ∀ (hw : p.1 ∈ st.words) x,
      (st.extend (G := G) (S := S) (U := U) p.1 hw p.2).I x ↔ st.I x

private theorem find_cut_aux (st : WordCore G S U depth) :
    ∀ (pairs : List (PositiveWord a × Fin a)),
      (∀ p, p ∈ pairs → p.1 ∈ st.words) → CutSearchResult (G := G) (S := S) (U := U) st pairs := by
  intro pairs
  induction pairs with
  | nil =>
      intro _
      right
      intro p hp
      cases hp
  | cons p ps ih =>
      intro hvalid
      have hw := hvalid p (List.Mem.head _)
      have hp := find_at (G := G) (S := S) (U := U) st p.1 hw p.2 (Catalog.points n)
      cases hp with
      | inl hb =>
          obtain ⟨x, hx, hOld, hOut⟩ := hb
          exact Or.inl ⟨p.1, hw, p.2, x, hOld, hOut⟩
      | inr hs =>
          cases ih (fun q hq => hvalid q (List.Mem.tail p hq)) with
          | inl hb => exact Or.inl hb
          | inr ht =>
              apply Or.inr
              intro q hq
              cases hq with
              | head =>
                  intro hw' x
                  exact hs x (Catalog.point x)
              | tail _ hq => exact ht q hq

private theorem mem_prefixPairs {a : Nat} (ws : List (PositiveWord a))
    {w : PositiveWord a} (hw : w ∈ ws) (i : Fin a) :
    (w, i) ∈ prefixPairs ws := by
  unfold prefixPairs
  apply Catalog.member hw
  exact mem_map_intro (Catalog.point i) (fun j => (w, j))

/-- The total result: one strict cut or stability at every generator. -/
def FullCutSearchResult (st : WordCore G S U depth) : Prop :=
  (∃ (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a) (x : Fin n),
    st.I x ∧ ¬ (st.extend (G := G) (S := S) (U := U) w hw i).I x) ∨
  ∀ i : Fin a, ∀ (w : PositiveWord a) (hw : w ∈ st.words) x,
    (st.extend (G := G) (S := S) (U := U) w hw i).I x ↔ st.I x

theorem find_total_cut (st : WordCore G S U depth) :
    FullCutSearchResult (G := G) (S := S) (U := U) st := by
  have hs := find_cut_aux (G := G) (S := S) (U := U) st (prefixPairs st.words)
    (fun p hp => prefixPairs_fst hp)
  cases hs with
  | inl hb => exact Or.inl hb
  | inr ht =>
      apply Or.inr
      intro i w hw x
      exact ht (w, i) (mem_prefixPairs st.words hw i) hw x

/-- The one-point witness that a core is not a subgroup. -/
theorem one_le_coreCard (G : FinGroup n) (I : Fin n → Prop) [DecidablePred I]
    (hI : FiniteSubgroup G I) : 1 ≤ @coreCard n I inferInstance := by
  have h := le_sumFin (fun x : Fin n => if I x then 1 else 0) G.one
  rw [ite_eq_left hI.1] at h
  exact h

end SWP
