import DFA.StableOutputs

/-!
# From literal periods to arbitrary small images

Induct on order rank. At a nonabelian common kernel the initial
periodic test already works, and concatenated translates preserve
it. Otherwise the proper quotients put every value in an abelian
subgroup. The universal mask for a step is independent of the
section, the clock, the mark and the epimorphism.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Equiv Phases Descent

variable {D r E j : ℕ} {w : Tape} {v : List Bool}

def Test (D r j : ℕ) (w : Tape) :=
  ∀ (I : Type) [Fintype I], Fintype.card I≤2^r →
  ∀ (U : Subgroup (Perm I)), Fintype.card U≤2^(2^r) →
  ∀ (s : Perm I) (hs : s ∈ U.normalizer), Rough (cutoff r) (orderOf s) →
  ∀ (T : Type) [Group T] [Fintype T], Section D T → (Active T ∨ rank T<j) →
  ∀ (π : U →* T), Surjective π → ∀ y, π (output (Delta.act U s hs) w y)=1

theorem base (c : Config D r E) (p : PeriodicTest D r w) : Test D r 0 w := by
  intro I _ _ U card s hs rough T _ _ sec a π onto
  have ord : Delta.act U s hs ^ orderOf s=1 := by
    rw [Delta.act,← map_pow,← map_one U.normalizerMonoidHom]
    congr 1
    exact Subtype.ext (pow_orderOf_eq_one _)
  exact active_output c p _ card (orderOf_pos _) ord rough sec
    (a.resolve_right (Nat.not_lt_zero _)) π onto

lemma persist {G T : Type} [Group G] [Group T] (α : MulAut G) (π : G →* T)
    (kill : ∀ y, π (output α w y)=1) (v : List Bool) (y : G) :
    π (output α (spread w.length 0 w v) y)=1 := by
  have e : π ∘ route (α^w.length) (output α w y)=1 := by
    funext i
    rw [comp_apply,route,← pow_mul,← output_shift,kill]
    rfl
  rw [spread_route,Delta.mask_map,e]
  suffices h : ∀ i, Delta.mask (1 : ℕ → T) i v=1 from h 0
  induction v with
  | nil => exact fun _ => rfl
  | cons b v ih => intro i; simp [Delta.mask,ih]

theorem next (prev : Test D r j w) (z : Zero D.factorial (2^r) v) :
    Test D r (j+1) (spread w.length 0 w (true::(v++[true]))) := by
  intro I _ small U card s hs rough T _ _ sec good π onto
  have old := prev I small U card s hs rough
  by_cases a : Active T
  · exact persist _ _ (old T sec (.inl a) π onto) _
  have low := good.resolve_left a
  have sub (y) : π (output (Delta.act U s hs) w y) ∈ monolith T := by
    apply Subgroup.mem_sInf.mpr
    rintro K ⟨normal,ne⟩
    haveI := normal
    let q := QuotientGroup.mk' K
    have sur := QuotientGroup.mk'_surjective K
    have rank' := (proper_rank K ne).trans_le (Nat.le_of_lt_succ low)
    exact (QuotientGroup.eq_one_iff _).mp (old _ (sec.image q sur) (.inr rank')
      (q.comp π) (sur.comp onto) y)
  exact clear_abelian small hs sec a π sub z

def sectionBits (r E j : ℕ) := periodicBits r E+(17*r+7)*j

theorem stages (c : Config D r E) (j : ℕ) :
    ∃ w : Tape, w.length≤2^sectionBits r E j ∧ Live w ∧ Test D r j w := by
  induction j with
  | zero =>
    obtain ⟨w,len,live,p⟩ := root_tape c
    exact ⟨w,by simp [sectionBits,len],live,base c p⟩
  | succ j ih =>
    obtain ⟨w,len,live,prev⟩ := ih
    obtain ⟨v,l,z⟩ := Delta.zero_mask (Nat.factorial_pos D) (2^r)
    refine ⟨_,?_,spread_live live _ _ _,next prev (v:=v) z⟩
    rw [spread_length (A:=w) rfl,add_zero,sectionBits,Nat.mul_succ,← add_assoc,pow_add]
    apply Nat.mul_le_mul len
    rw [List.length_cons,List.length_append,List.length_singleton,l]
    exact (Nat.add_le_add_right ((Nat.add_le_add_right (middle_cost c) 1).trans
      (dbl _)) 1).trans (dbl _)

def deepBits (r E : ℕ) := sectionBits r E (E+1)

lemma deep_cost (c : Config D r E) (fit : E*E≤r+1) :
    deepBits r E ≤ 1000000100*(r+1)^2 := by
  unfold deepBits sectionBits
  apply (Nat.add_le_add (periodic_cost c fit) (Nat.mul_le_mul_left (17*r+7)
    (Nat.succ_le_succ c.exponent))).trans
  nlinarith

theorem deep_tape (c : Config D r E) :
    ∃ w : Tape, w.length≤2^deepBits r E ∧ Live w ∧
    ∀ (I : Type) [Fintype I], Fintype.card I≤2^r →
    ∀ (U : Subgroup (Perm I)), Fintype.card U≤2^(2^r) →
    ∀ (s : Perm I) (hs : s ∈ U.normalizer), Rough (cutoff r) (orderOf s) →
    ∀ (π : U →* Sym D) (y : U), π (output (Delta.act U s hs) w y)=1 := by
  obtain ⟨w,len,live,ok⟩ := stages c (E+1)
  refine ⟨w,len,live,?_⟩
  intro I _ small U card s hs rough π y
  have sec := (Section.sym D).sub π.range
  have h := ok I small U card s hs rough _ sec
    (.inr (Nat.lt_succ_of_le (rank_le (sec.size c.cap)))) π.rangeRestrict
    π.rangeRestrict_surjective y
  exact congrArg Subtype.val h

end
end DFA.Deep
