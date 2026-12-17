import DFA.SectionLeaf

/-!
# Control of the unrequested child

Both children are assigned identity on every nonmaximal key of
the parent. On a missed key this forces the answer into the
intersection of the kernels of all proper quotients.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Splitting Resilient

variable {D r n : ℕ} {P : Finset Key} {S : Finset ℕ}
  {t : Case D r} {W : Task D r} {w : Tape}

def Clean (D r : ℕ) (P : Finset Key) (w : Tape) :=
  ∀ t : Case D r, t.key∈P → stays P t.key →
    ∀ a : ℕ → t.G, Exact a t.h → Stream.Full a → play a w=1

def Controls (P : Finset Key) (W : Task D r) (w : Tape) :=
  ∀ t : Case D r, t.selected P → ∀ a, t.Shows a → ∀ j : Fin t.h,
    play (turn j.val a) w=(W t j).val

def Branch (P : Finset Key) (S : Finset ℕ) (W : Task D r) (w : Tape) :=
  Clean D r P w ∧ ∀ t : Case D r, t.selected P → t.h∈S → ∀ a, t.Shows a → ∀ j : Fin t.h,
    play (turn j.val a) w=(W t j).val

def request (P : Finset Key) (S : Finset ℕ) (W : Task D r) : Task D r :=
  fun t => if t.selected P ∧ t.h∈S then W t else 1

theorem child (solve : Solves D r (go P S) n) (W : Task D r) :
    ∃ w : Tape, w.length=n ∧ Live w ∧ Branch P S W w := by
  have legal : Legal (go P S) (request P S W) := by
    intro t no
    exact if_neg fun h => no ⟨retained h.1.1 h.2,h.1.2⟩
  obtain ⟨w,l,v,h⟩ := solve _ legal
  refine ⟨w,l,v,?_,?_⟩
  · intro t ht k a p f
    exact h.trivial (t:=t) (goes.mpr ⟨ht,.inr k⟩) (if_neg fun u => u.1.1.2 k) p f
  intro t sel hit a show' j
  have good := h t (goes.mpr ⟨sel.1.1,.inl hit⟩) a show' j
  rwa [request,if_pos (And.intro sel hit)] at good

lemma projected {G H : Type} [Group G] [Group H] (p : G →* H) (s : Surjective p)
    {a : ℕ → G} (f : Stream.Full a) : Stream.Full (p ∘ a) := by
  unfold Stream.Full at *
  rw [Set.range_comp,← MonoidHom.map_closure,f,Subgroup.map_top_of_surjective _ s]

lemma proper_rank {G : Type} [Group G] [Fintype G] (K : Subgroup G)
    [K.Normal] (ne : K≠⊥) : rank (G ⧸ K) < rank G := by
  have s := QuotientGroup.mk'_surjective K
  apply rank_lt (divides _ s)
  apply Fintype.card_lt_of_surjective_not_injective _ s
  intro h
  have k := (MonoidHom.ker_eq_bot_iff _).mpr h
  rw [QuotientGroup.ker_mk'] at k
  exact ne k

theorem Clean.lower (c : Clean D r P w) (cl : Closed P)
    (mem : t.key∈P) {a : ℕ → t.G} (p : Exact a t.h) (gen : Stream.Full a) :
    play a w ∈ t.N := by
  apply Subgroup.mem_sInf.mpr
  rintro K ⟨normal,ne⟩
  haveI := normal
  let q := QuotientGroup.mk' K
  have onto := QuotientGroup.mk'_surjective K
  obtain ⟨i,⟨e⟩⟩ := capture (t.section_of.image q onto)
  let f := e.symm.toMonoidHom.comp q
  have sur : Surjective f := e.symm.surjective.comp onto
  obtain ⟨h,d,ex⟩ := (p.rep.map f).min p.pos
  let s : Case D r := (i,⟨h,candidate.mpr ⟨ex.pos,(Nat.le_of_dvd t.pos d).trans t.small,
    t.rough.of_dvd d⟩⟩)
  have low : below s.key t.key := by
    refine ⟨d,?_⟩
    change rank (Model i)<rank t.G
    unfold rank
    rw [Fintype.card_congr e.toEquiv]
    exact proper_rank K ne
  have good := c s (cl _ mem _ low) ⟨_,mem,low⟩ _ ex (projected f sur gen)
  rw [play_map] at good
  apply (QuotientGroup.eq_one_iff _).mp
  exact e.symm.injective (good.trans (map_one e.symm).symm)

lemma Clean.turns (c : Clean D r P w) (cl : Closed P)
    (mem : t.key∈P) {a : ℕ → t.G} (p : t.Shows a) (j : ℕ) :
    play (turn j a) w ∈ t.N := by
  apply c.lower cl mem (p.exact_period.turn j)
  unfold Stream.Full
  rw [p.exact_period.range]
  exact p.full

lemma Clean.at (c : Clean D r P w) (mem : t.key∈P) (k : stays P t.key)
    {a : ℕ → t.G} (p : t.Shows a) (j : ℕ) : play (turn j a) w=1 := by
  apply c t mem k _ (p.exact_period.turn _)
  unfold Stream.Full
  rw [p.exact_period.range]
  exact p.full

lemma Controls.at (c : Controls P W w) (sel : t.selected P)
    {a : ℕ → t.G} (p : t.Shows a) (j : ℕ) :
    play (turn j a) w=(W t ⟨j%t.h,Nat.mod_lt _ t.pos⟩).val := by
  rw [p.exact_period.rep.turn_same (Nat.mod_modEq j t.h).symm]
  exact c t sel _ p ⟨j%t.h,Nat.mod_lt _ t.pos⟩

end
end DFA.Deep
