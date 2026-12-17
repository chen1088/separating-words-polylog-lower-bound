import DFA.PrimitiveDays

/-!
# Vanishing after a logarithmic number of epochs divided by t

The induction controls a subgroup of given index in any finite
group. For a permutation action take a point stabilizer, independently
at each point. Only one primitive step is needed in each reduction
of the index by at least a factor 2^t.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Equiv Descent Assembly Subgroup Schedule
variable {P G : Type} [Group P] [Group G] {H : ℕ → Subgroup P} {n m r t i j : ℕ}

def Reaches (H : ℕ → Subgroup P) (t n : ℕ) :=
  ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G), K.index=n →
  ∀ j, ∀ f : H j →* G, Below ⊤ f.range → Lands H j (days t n) f K

namespace Schedule
variable (C : Schedule r t H)
include C

theorem action (h : ∀ d≤n, Reaches H t d) : Revision.Clears H t n := by
  intro j f x hx
  apply Perm.ext
  intro y
  obtain ⟨B,le,e⟩ := point f.range.subtype y
  have sub : Below ⊤ f.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective]; exact .same
  have hit := h _ le _ B rfl j f.rangeRestrict sub
  exact (e (f.rangeRestrict x)).mp (C.prolong hit (days_mono le) x hx)

theorem maximal [Fintype G] (len : CoarseLength) (out : OuterBound) (J : Subgroup G)
    (maximal : IsCoatom J) (up : J.index≤2^r) (ih : ∀ d<J.index, Revision.Clears H t d)
    (f : H j →* G) (sub : Below ⊤ f.range) : Lands H j (steps t J.index) f J := by
  by_cases lo : J.index≤deep t
  · exact C.prolong (C.coset_step J lo f) (Nat.le_add_right _ _)
  have big : 2*t≤Nat.log 2 J.index :=
    (Nat.pow_le_iff_le_log (by decide : 1<2) (index_pos J).ne').mp (lt_of_not_ge lo).le
  obtain ⟨q,x,tr,fix⟩ := coset J
  have h := C.primitive len out (coset_primitive maximal tr fix) big up ih
    (q.rangeRestrict.comp f) (sub.project _ q.rangeRestrict_surjective)
  intro z hz
  apply (fix _).mp
  rw [show q (f z)=1 from congrArg Subtype.val (h z hz)]
  rfl

theorem reaches (len : CoarseLength) (out : OuterBound) (up : n≤2^r) :
    Reaches H t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ K index j f sub
    by_cases small : n≤deep t
    · exact C.prolong (C.coset_step K (index.le.trans small) f) (Nat.le_add_right _ _)
    have prior (d) (h : d<n) : Reaches H t d := ih d h (h.le.trans up)
    obtain ⟨B,kb,l,last⟩ := last_small K C.pos
    have lo : B.index≤deep t :=
      l.le.trans (Nat.pow_le_pow_right (by decide) (show t≤2*t by omega))
    have first := C.coset_step B lo f
    let A := K.subgroupOf B
    have proper : A≠⊤ := by
      intro top
      have e := le_antisymm kb (subgroupOf_eq_top.mp top)
      exact small (index.ge.trans (e.symm ▸ lo))
    obtain ⟨J,subJ,maxJ⟩ := next_maximal A proper
    let L := A.subgroupOf J
    let d := J.index*B.index
    have hit : 2^t≤d := last J subJ maxJ.1
    have size : L.index*d=n := by
      unfold d
      rw [← mul_assoc,show L.index * J.index=A.index from relindex_mul_index subJ,
        show A.index*B.index=K.index from relindex_mul_index kb,index]
    have pos : 0<d := lt_of_lt_of_le (Nat.two_pow_pos _) hit
    have le : J.index≤d := Nat.le_mul_of_pos_right _ (index_pos B)
    have dn : d≤n := (Nat.le_mul_of_pos_left _ (index_pos L)).trans_eq size
    obtain ⟨less,total⟩ := split_days C.pos pos (index_pos L) hit le size
    have next := C.maximal len out J maxJ (le.trans (dn.trans up))
      (fun a ha => C.action fun b hb => prior _ (hb.trans_lt (ha.trans_le (le.trans dn))))
      (C.land first) (C.sub sub first)
    have rest := prior L.index less _ L rfl _ (C.land next) (C.sub (C.sub sub first) next)
    exact C.prolong (C.through first (C.through next rest)) total

theorem all_actions (len : CoarseLength) (out : OuterBound) (up : n≤2^r) :
    Revision.Clears H t n :=
  C.action fun _ h => C.reaches len out (h.trans up)

omit C in
theorem finish (len : CoarseLength) (out : OuterBound) (H : ℕ → Subgroup (Sym (points r)))
    (ok : Schedule r t H) :
    H (1+128*r/t)=⊥ := by
  have clear := ok.all_actions len out (le_refl (2^r)) 0 (H 0).subtype
  unfold Gone at clear
  rw [days,Nat.log_pow (by decide : 1<2),zero_add] at clear
  apply bot_unique
  intro x hx
  exact mem_bot.mpr (clear ⟨x,ok.dec (Nat.zero_le _) hx⟩ hx)

end Schedule
end
end DFA.Revision
