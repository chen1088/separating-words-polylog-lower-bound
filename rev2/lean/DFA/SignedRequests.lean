import DFA.PeriodFilter

/-!
# A signed word for the requests at a leaf

One factor is assigned to each model, phase and choice of positions
with proposed labels. At most one of these factors can contribute at
any observer in the prescribed family.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Inverting Selector Splitting.Resilient

abbrev Positions (r : ℕ) := Window (2^r)
abbrev Choice {D r : ℕ} (t : Case D r) (E : ℕ) := Candidate t.1 (Positions r) E × Fin t.h

def candidateDepth (r E : ℕ) := E+1+((r+3)*E+E*E)+1
def choiceDepth (r E : ℕ) := candidateDepth r E+(labelDepth r E+2)+1
def choiceBits (r E : ℕ) := tupleBits E+7*choiceDepth r E+E+1+7*(r+1)+E
def choiceCount (r E : ℕ) := (r+3)*E+E*E+r
def signedBits (r E : ℕ) := E*E+E*E+r+(choiceCount r E+choiceBits r E)

variable {D r E : ℕ} {t s : Case D r} {P : Finset Key}

def select (q : Choice t E) (v : Positions r → t.G) :=
  q.1.first v ∧ passes q.2 v

lemma choice_size (c : Config D r E) (t : Case D r) :
    Fintype.card (Choice t E) ≤ 2^choiceCount r E := by
  rw [Fintype.card_prod,choiceCount,pow_add]
  exact Nat.mul_le_mul (Candidate.count c.cap (window_card le_rfl)) (fin_card t.small)

lemma choice_test (c : Config D r E) (q : Choice t E) :
    Depth Letter (choiceDepth r E) (select q) := by
  unfold choiceDepth
  exact ((q.1.first_test c.cap (window_card le_rfl)).weaken
    (Nat.le_add_right (candidateDepth r E) _)).both
    ((position_test (t.section_of.size c.cap) le_rfl t.small q.2).weaken (Nat.le_add_left _ _))

def quiet (q : Choice t E) : Ban D (Positions r) :=
  fun j v => q.1.ban j v ∨ forbidden D (2^r) t.h j v

theorem choice_gate (c : Config D r E) (a : Active t.G)
    (q : Choice t E) :
    Gate t.1 q.1.attached (select q) (quiet q) (choiceBits r E) :=
  protect a c.cap (q.1.compile a c.cap (choice_test c q)) (fun _ h => h.2.1) t.small le_rfl

structure Written (q : Choice t E) (W : t.Vector) (w : Signed (Positions r)) : Prop where
  len : w.length≤2^choiceBits r E
  here : ∀ v, q.1.attached v → eval v w=if select q v then (W q.2).val else 1
  off : ∀ j v, quiet q j v → eval v w=1

variable {w : Signed (Positions r)} {W : t.Vector} {q : Choice t E}

lemma Written.away (hw : Written q W w) (m : t.maximal P)
    (mem : s.key∈P) (ne : s≠t) {a : ℕ → s.G} (p : Exact a s.h) :
    eval (sample (2^r) a) w=1 := by
  rcases le_or_gt (rank s.G) (rank t.G) with le|gt
  · by_cases k : s.h=t.h
    · apply hw.off s.1 _ ∘ Or.inl
      refine ⟨le,?_⟩
      rintro ⟨e,_⟩
      exact ne (Case.same _ (unique ⟨e.symm⟩) k)
    apply miss_value (c:=q.1) (P:=select q) (n:=W q.2)
      (fun _ h => h.2.1) hw.here (fun j v b => hw.off j v (.inl b)) le
    exact fun h => k ((period_iff p s.small t.small).mp h).symm
  exact hw.off s.1 _ (.inr ⟨s.h,s.pos,s.small,cross_rank m mem gt,a,p.rep,rfl⟩)

lemma Written.other (c : Config D r E) (hw : Written q W w)
    (active : Active t.G) {a : ℕ → t.G} (showing : t.Shows a) (j : Fin t.h)
    {u : Candidate t.1 (Positions r) E}
    (winner : u.first (sample (2^r) (turn j.val a))) (ne : q≠(u,j)) :
    eval (sample (2^r) (turn j.val a)) w=1 := by
  let v := sample (2^r) (turn j.val a)
  by_cases b : q.1.ban t.1 v
  · exact hw.off _ _ (.inl b)
  obtain ⟨e,he⟩ : ∃ e : MulAut t.G, e ∘ q.1.2.val=v ∘ q.1.1 :=
    of_not_not fun h => b ⟨le_rfl,h⟩
  have attach : q.1.attached (e.symm ∘ v) := by
    funext k
    change e.symm ((v ∘ q.1.1) k)=_
    rw [← he,comp_apply,MulEquiv.symm_apply_apply]
  have miss : ¬select q (e.symm ∘ v) := by
    rintro ⟨first,_,standard⟩
    obtain ⟨z,g⟩ := phase_unique (c.rigid active) t.rough showing.exact_period
      showing.full (showing.canonical active) t.small j q.2 e.symm standard
    rw [z] at first
    exact ne (Prod.ext (Candidate.first_unique first winner) g.symm)
  have k := hw.here _ attach
  rw [if_neg miss] at k
  apply e.symm.injective
  rw [map_one]
  exact (Stream.map_signed e.symm v w).symm.trans k

lemma written_here {q : Candidate t.1 (Positions r) E} {j : Fin t.h}
    (hw : Written (t:=t) (q,j) W w) (active : Active t.G) {a : ℕ → t.G}
    (showing : t.Shows a) (winner : q.first (sample (2^r) (turn j.val a))) :
    eval (sample (2^r) (turn j.val a)) w=(W j).val := by
  have test : passes j (sample (2^r) (turn j.val a)) := by
    refine ⟨(period_iff (showing.exact_period.turn _) t.small t.small).mpr rfl,?_⟩
    rw [as_standard _ t.small,showing.exact_period.restore]
    exact showing.canonical active
  rw [hw.here _ winner.1,if_pos (show select (t:=t) (q,j) _ from ⟨winner,test⟩)]


structure ForCase (t : Case D r) (P : Finset Key) (W : t.Vector) (w : Signed (Positions r)) : Prop where
  here : ∀ a, t.Shows a → ∀ j : Fin t.h, eval (sample (2^r) (turn j.val a)) w=(W j).val
  away : ∀ s : Case D r, s.key∈P → s≠t → ∀ a, s.Shows a → ∀ j : Fin s.h,
    eval (sample (2^r) (turn j.val a)) w=1

theorem one_case (c : Config D r E)
    (W : Task D r) (legal : Legal P W) (t : Case D r) :
    ∃ w : Signed (Positions r), w.length≤2^(choiceCount r E+choiceBits r E) ∧
      ForCase t P (W t) w := by
  by_cases ok : t.selected P
  · choose w len yes no using fun q : Choice t E => choice_gate c ok.2 q (W t q.2)
    have good (q) : Written q (W t) (w q) := ⟨len q,yes q,no q⟩
    refine ⟨bundle w,bundle_len len (choice_size c t),?_,?_⟩
    · intro a ha j
      have gen : Stream.Full (sample (2^r) (turn j.val a)) := by
        unfold Stream.Full
        rw [sample_full (ha.exact_period.turn _) t.small,ha.exact_period.range]
        exact ha.full
      obtain ⟨u,hu⟩ := Candidate.first_exists gen c.cap
      rw [bundle_value _ (w:=w) (u,j) (fun q h => Written.other c (good q) ok.2 ha j hu h)]
      exact written_here (good (u,j)) ok.2 ha hu
    intro s k ne a ha j
    exact bundle_blank _ fun q => (good q).away ok.1 k ne (ha.exact_period.turn _)
  refine ⟨[],Nat.zero_le _,?_,?_⟩
  · intro a ha j
    rw [legal t ok]
    rfl
  exact fun _ _ _ _ _ _ => rfl

theorem signed_requests (c : Config D r E)
    (W : Task D r) (legal : Legal P W) :
    ∃ w : Signed (Positions r), w.length≤2^signedBits r E ∧
      ∀ t : Case D r, t.key∈P → ∀ a, t.Shows a → ∀ j : Fin t.h,
        eval (sample (2^r) (turn j.val a)) w=(W t j).val := by
  choose w len ok using one_case c W legal
  refine ⟨bundle w,bundle_len len (case_count c),?_⟩
  intro t k a ha j
  rw [bundle_value _ (w:=w) t (fun u h => (ok u).away t k (Ne.symm h) a ha j)]
  exact (ok t).here a ha j

end
end DFA.Deep
