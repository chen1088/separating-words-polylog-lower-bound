import DFA.CommonNames

/-!
# Recovering the point set from the alternating group
-/

/-! The order test for a single 3-cycle. If the supports of two
triples meet, their product is even with support of size at most five. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} [Fintype E] [DecidableEq E]

def Short {G : Type} [Group G] (g : G) := g^2=1 ∨ g^3=1 ∨ g^5=1

lemma small_parts (s : Multiset ℕ) (size : s.sum≤5) (parts : ∀ a∈s, 2≤a)
    (even : (-1:ℤˣ)^(s.sum+s.card)=1) : s.lcm ∣ 2 ∨ s.lcm ∣ 3 ∨ s.lcm ∣ 5 := by
  by_cases e : s=0
  · simp [e]
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero e
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ha
  have lo := parts _ ha
  rw [Multiset.sum_cons] at size
  by_cases u0 : u=0
  · subst u
    have hi : a≤5 := by simpa using size
    interval_cases a <;> norm_num at even ⊢
    exact (by decide : (-1:ℤˣ)^5 ≠ 1) even
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero u0
  have low := parts b (Multiset.mem_cons_of_mem hb)
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.sum_cons] at size
  by_cases vz : v=0
  · subst v
    simp only [Multiset.sum_zero] at size
    have possible : (a=2 ∧ b=2) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) := by omega
    rcases possible with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · left
      rw [Multiset.lcm_dvd]
      simp
    · norm_num at even
      exact ((by decide : (-1:ℤˣ)^7 ≠ 1) even).elim
    · norm_num at even
      exact ((by decide : (-1:ℤˣ)^7 ≠ 1) even).elim
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero vz
  have lc := parts c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.sum_cons] at size
  omega

lemma small_even {g : Perm E} (small : g.support.card≤5) (even : sign g=1) : Short g := by
  rw [sign_of_cycleType] at even
  rw [← sum_cycleType] at small
  have l := small_parts g.cycleType small (fun _ => two_le_of_mem_cycleType) even
  simpa only [lcm_cycleType,orderOf_dvd_iff_pow_eq_one,Short] using l

theorem two_triples {s t : Perm E} (hs : s.IsThreeCycle) (ht : t.IsThreeCycle) :
    Short (s*t) := by
  by_cases dis : s.Disjoint t
  · right; left
    rw [dis.commute.mul_pow,← hs.orderOf,pow_orderOf_eq_one,one_mul,hs.orderOf,← ht.orderOf,
      pow_orderOf_eq_one]
  rw [disjoint_iff_disjoint_support,disjoint_iff_inter_eq_empty] at dis
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr dis)
  have c := card_union_add_card_inter s.support t.support
  rw [hs.card_support,ht.card_support] at c
  have bound : (s.support ∪ t.support).card≤5 := by omega
  apply small_even ((card_le_card (support_mul_le s t)).trans bound)
  exact mem_alternatingGroup.mp
    ((alternatingGroup E).mul_mem hs.mem_alternatingGroup ht.mem_alternatingGroup)

end
end DFA.Recognition

/-! A moved point of a permutation of exponent three determines
one orbit of length three. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} {t : Perm E} {a b c : E}

structure Triangle (t : Perm E) (a b c : E) : Prop where
  ab : t a=b
  bc : t b=c
  ca : t c=a
  ab' : a≠b
  ac' : a≠c
  bc' : b≠c

lemma orbit3 (cub : t^3=1) (moved : t a≠a) : Triangle t a (t a) (t (t a)) := by
  have h : t (t (t a))=a := by
    change t^3 • a=a
    rw [cub,one_smul]
  exact ⟨rfl,rfl,h,Ne.symm moved,fun e => moved ((congrArg t e).trans h),
    t.injective.ne moved.symm⟩

variable [DecidableEq E]

def region (a b c : E) : Finset E := {a,b,c}

lemma Triangle.size (p : Triangle t a b c) : (region a b c).card=3 := by
  simp [region,p.ab',p.ac',p.bc']

lemma Triangle.outside (p : Triangle t a b c) {x : E} (away : x ∉ region a b c) :
    t x ∉ region a b c := by
  simp only [region,mem_insert,mem_singleton,not_or] at away ⊢
  exact ⟨fun e => away.2.2 (t.injective (e.trans p.ca.symm)),
    fun e => away.1 (t.injective (e.trans p.ab.symm)),
    fun e => away.2.1 (t.injective (e.trans p.bc.symm))⟩

lemma another [Fintype E] (p : Triangle t a b c) (bad : ¬t.IsThreeCycle) :
    ∃ x, x∉region a b c ∧ t x≠x := by
  by_contra! no
  apply bad
  have e : t.support=region a b c := by
    ext x
    rw [mem_support]
    constructor
    · exact fun h => by_contra (fun hn => h (no x hn))
    · intro h
      simp only [region,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · rw [p.ab]; exact p.ab'.symm
      · rw [p.bc]; exact p.bc'.symm
      · rw [p.ca]; exact p.ac'
  exact card_support_eq_three_iff.mp (e ▸ p.size)

lemma tri_action (ab : a≠b) (ac : a≠c) (bc : b≠c) : Triangle (tri a b c) a b c := by
  refine ⟨?_,?_,?_,ab,ac,bc⟩ <;>
    simp [tri,mul_apply,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]

lemma tri_fix {x : E} (xa : x≠a) (xb : x≠b) (xc : x≠c) : tri a b c x=x := by
  rw [tri,mul_apply,swap_apply_of_ne_of_ne xb xc,swap_apply_of_ne_of_ne xa xb]

end
end DFA.Recognition

/-! A spare untouched triple forces order divisible by three. A
second point witnesses that the third power is not the identity. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} {t s : Perm E} {a b c d e f l m : E}

def probe {G : Type} [Group G] (t s : G) := t*(s*t*s⁻¹)

lemma step (t s : Perm E) {x y : E} (h : s y=x) : probe t s x = t (s (t y)) := by
  rw [probe,mul_apply,mul_apply,mul_apply,← h,inv_apply_self]

lemma multiple (p : Triangle t d e f) (sd : s d=d) (se : s e=e) (sf : s f=f)
    (bad : probe t s ^ 3 ≠ 1) : ¬Short (probe t s) := by
  have rd : probe t s d=f := by rw [step t s sd,p.ab,se,p.bc]
  have re : probe t s e=d := by rw [step t s se,p.bc,sf,p.ca]
  have rf : probe t s f=e := by rw [step t s sf,p.ca,sd,p.ab]
  have two : (probe t s ^ 2) d=e := by rw [sq,mul_apply,rd,rf]
  have three : (probe t s ^ 3) d=d := by rw [pow_succ',mul_apply,two,re]
  have five : (probe t s ^ 5) d=e := by
    rw [show 5=2+3 from rfl,pow_add,mul_apply,three,two]
  rintro (h|h|h)
  · rw [h] at two
    exact p.ab' two
  · exact bad h
  rw [h] at five
  exact p.ab' five

lemma reject (p : Triangle t a b c) (q : Triangle s c l m)
    (sa : s a=a) (sb : s b=b)
    (caseL : (t l=l ∧ t m=m) ∨ (t l=m ∧ s (t m)=t m)) (cub : t^3=1) :
    probe t s ^ 3 ≠ 1 := by
  have ra : probe t s a=c := by rw [step t s sa,p.ab,sb,p.bc]
  intro h
  have ha : probe t s (probe t s (probe t s a))=a := by
    change (probe t s ^ 3) a=a
    rw [h]
    rfl
  rw [ra,step t s q.ca] at ha
  rcases caseL with ⟨tl,tm⟩ | ⟨tl,st⟩
  · rw [tm,q.ca,p.ca,ra] at ha
    exact p.ac' ha.symm
  have l : t (t m)=l := by
    rw [← tl]
    change (t^3) l=l
    rw [cub]
    rfl
  rw [st,l,step t s q.ab,p.ca,sa,p.ab] at ha
  exact p.ab' ha.symm

end
end DFA.Recognition

/-! A single conjugating triple detects every element of exponent
three moving more than a single orbit. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Alt Finset
variable {E : Type} [Fintype E] [DecidableEq E] {t : Perm E} {a b c d e f : E}

lemma extra (cub : t^3=1) (S : Finset E) (stable : ∀ x, x∉S → t x∉S)
    (large : S.card+2≤Fintype.card E) :
    ∃ l m, l∉S ∧ m∉S ∧ l≠m ∧
      ((t l=l ∧ t m=m) ∨ (t l=m ∧ t m∉S ∧ t m≠l ∧ t m≠m)) := by
  by_cases more : ∃ l, l∉S ∧ t l≠l
  · obtain ⟨l,hl,mv⟩ := more
    have h := orbit3 cub mv
    exact ⟨l,t l,hl,stable _ hl,h.ab',.inr ⟨rfl,stable _ (stable _ hl),h.ac'.symm,h.bc'.symm⟩⟩
  push_neg at more
  obtain ⟨l,m,hl,hm,ne⟩ := pick_two S large
  exact ⟨l,m,hl,hm,ne,.inl ⟨more l hl,more m hm⟩⟩

lemma attack (large : 8≤Fintype.card E) (cub : t^3=1)
    (p : Triangle t a b c) (q : Triangle t d e f)
    (hd : d∉region a b c) :
    ∃ s : Perm E, s.IsThreeCycle ∧ ¬Short (probe t s) := by
  let S := region a b c ∪ region d e f
  have roomy : S.card+2≤Fintype.card E := by
    have h := card_union_le (region a b c) (region d e f)
    rw [p.size,q.size] at h
    exact (Nat.add_le_add_right h 2).trans large
  have stays (x) (hx : x∉S) : t x∉S := by
    simp only [S,mem_union,not_or] at hx ⊢
    exact ⟨p.outside hx.1,q.outside hx.2⟩
  obtain ⟨l,m,hl,hm,lm,h⟩ := extra cub S stays roomy
  have cS : c∈S := by simp [S,region]
  have cl : c≠l := fun e => hl (e ▸ cS)
  have cm : c≠m := fun e => hm (e ▸ cS)
  let s := tri c l m
  have fixed (x) (hx : x∈S) (ne : x≠c) : s x=x :=
    tri_fix ne (fun e => hl (e ▸ hx)) (fun e => hm (e ▸ hx))
  have he : e∉region a b c := by rw [← q.ab]; exact p.outside hd
  have hf : f∉region a b c := by rw [← q.bc]; exact p.outside he
  have other (x) (hx : x∉region a b c) (mem : x∈S) : s x=x :=
    fixed x mem (fun eq => hx (eq.symm ▸ (show c∈region a b c from by simp [region])))
  refine ⟨s,tri_cycle cl cm lm,multiple q (other d hd (by simp [S,region]))
    (other e he (by simp [S,region])) (other f hf (by simp [S,region])) ?_⟩
  apply reject p (tri_action cl cm lm) (fixed a (by simp [S,region]) p.ac')
    (fixed b (by simp [S,region]) p.bc') _ cub
  rcases h with yes|⟨tl,tm,h1,h2⟩
  · exact .inl yes
  exact .inr ⟨tl,tri_fix (fun e => tm (e.symm ▸ cS)) h1 h2⟩

theorem witness (large : 8≤Fintype.card E) (ne : t≠1) (cub : t^3=1) (bad : ¬t.IsThreeCycle) :
    ∃ s : Perm E, s.IsThreeCycle ∧ ¬Short (probe t s) := by
  obtain ⟨a,ha⟩ := moved ne
  have p := orbit3 cub ha
  obtain ⟨d,hd,md⟩ := another p bad
  exact attack large cub p (orbit3 cub md) hd

end
end DFA.Recognition

/-! The test is over just the dictionary. Unrelated entries are
allowed so long as every oriented triple is present. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Alt Finset
variable {E X : Type} [Fintype E] [DecidableEq E] {t : alternatingGroup E}

def Test {G : Type} [Group G] (a : X → G) (t : G) :=
  t≠1 ∧ t^3=1 ∧ ∀ x, Short (probe t (a x))

lemma pow_iff (x : alternatingGroup E) (n : ℕ) : x^n=1 ↔ x.val^n=1 := by
  rw [Subtype.ext_iff,Subgroup.coe_pow]
  rfl

lemma short_iff (x : alternatingGroup E) : Short x ↔ Short x.val := by
  simp only [Short,pow_iff]

theorem recognize (large : 8≤Fintype.card E) {a : X → alternatingGroup E}
    (all : cycles E ⊆ Set.range a) : t∈cycles E ↔ Test a t := by
  constructor
  · intro h
    have ht : t.val.IsThreeCycle := h
    refine ⟨fun e => ?_,(pow_iff _ _).mpr ?_,?_⟩
    · have n := ht.card_support
      simp [e] at n
    · rw [← ht.orderOf,pow_orderOf_eq_one]
    intro x
    rw [short_iff]
    exact two_triples ht (cycle_conj h (a x))
  · rintro ⟨ne,cub,every⟩
    by_contra fail
    obtain ⟨s,hs,bad⟩ := witness large (t:=t.val) (fun e => ne (Subtype.ext e))
      ((pow_iff _ _).mp cub) fail
    let z : alternatingGroup E := ⟨s,hs.mem_alternatingGroup⟩
    obtain ⟨j,hj⟩ := all (show z∈cycles E from hs)
    have h := every j
    rw [hj,short_iff] at h
    exact bad h

end
end DFA.Recognition

/-! On single triples, disjointness is determined by multiplication,
equality and inversion. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E : Type} [Fintype E] [DecidableEq E] {s t : Perm E} {a b c : E}

def Apart {G : Type} [Group G] (s t : G) := s*t=t*s ∧ s≠t ∧ s≠t⁻¹

lemma cycle_orbit (ht : t.IsThreeCycle) (ha : a∈t.support) : Triangle t a (t a) (t (t a)) :=
  orbit3 (ht.orderOf ▸ pow_orderOf_eq_one t) (mem_support.mp ha)

lemma Triangle.supp (p : Triangle t a b c) (ht : t.IsThreeCycle) :
    t.support=region a b c := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [p.size,ht.card_support])
  intro x h
  simp only [region,mem_insert,mem_singleton] at h
  rw [mem_support]
  rcases h with rfl|rfl|rfl
  · rw [p.ab]; exact p.ab'.symm
  · rw [p.bc]; exact p.bc'.symm
  · rw [p.ca]; exact p.ac'

lemma same_step (hs : s.IsThreeCycle) (ht : t.IsThreeCycle) (ha : a∈t.support)
    (comm : Commute s t) (step : s a=t a) : s=t := by
  have p := cycle_orbit ht ha
  have u (x) : s (t x)=t (s x) := DFunLike.congr_fun comm.eq x
  have next : s (t a)=t (t a) := by rw [u,step]
  have last : s (t (t a))=a := by rw [u,next,p.ca]
  have r : Triangle s a (t a) (t (t a)) := ⟨step,next,last,p.ab',p.ac',p.bc'⟩
  apply Equiv.ext
  intro x
  by_cases h : x∈region a (t a) (t (t a))
  · simp only [region,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact step
    · exact next
    exact last.trans p.ca.symm
  rw [not_mem_support.mp (by rwa [r.supp hs] : x∉s.support),
    not_mem_support.mp (by rwa [p.supp ht] : x∉t.support)]

lemma disjoint_test (hs : s.IsThreeCycle) (ht : t.IsThreeCycle) :
    Apart s t ↔ _root_.Disjoint s.support t.support := by
  constructor
  · rintro ⟨comm,ne,rev⟩
    by_contra no
    obtain ⟨x,xs,xt⟩ := not_disjoint_iff.mp no
    have p := cycle_orbit ht xt
    have l := (mem_support_iff_of_commute (show Commute s t from comm) x).mp xt
    rw [p.supp ht] at l
    simp only [region,mem_insert,mem_singleton] at l
    rcases l with eq|eq|eq
    · exact mem_support.mp xs eq
    · exact ne (same_step hs ht xt comm eq)
    · apply rev
      refine same_step hs ht.inv (by rw [support_inv]; exact xt)
        (Commute.inv_right comm) ?_
      exact eq.trans (Perm.inv_eq_iff_eq.mpr p.ca.symm).symm
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (ht.card_support.symm ▸ (by decide : 0<3))
    refine ⟨(disjoint_iff_disjoint_support.mpr h).commute.eq,?_,?_⟩
    · rintro rfl
      exact disjoint_left.mp h hx hx
    · intro e
      rw [e,support_inv] at h
      exact disjoint_left.mp h hx hx

lemma apart_iff {x y : alternatingGroup E} (hx : x∈cycles E) (hy : y∈cycles E) :
    Apart x y ↔ _root_.Disjoint x.val.support y.val.support := by
  rw [← disjoint_test (show x.val.IsThreeCycle from hx) (show y.val.IsThreeCycle from hy)]
  simp only [Apart,ne_eq,Subtype.ext_iff,Subgroup.coe_mul,Subgroup.coe_inv]

end
end DFA.Recognition

/-! Name a point by the difference of two supports. An auxiliary
triple must touch the first support while avoiding the second.
Everything except the proof refers only to the actual group entries. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E X : Type} [Fintype E] [DecidableEq E] {a : X → alternatingGroup E}
  {p q : X × X} {x y : E}

def Wide (a : X → alternatingGroup E) (p : X × X) :=
  a p.1∈cycles E ∧ a p.2∈cycles E

def points (a : X → alternatingGroup E) (p : X × X) :=
  (a p.1).val.support \ (a p.2).val.support

def Touch (a : X → alternatingGroup E) (p : X × X) (i : X) :=
  a i∈cycles E ∧ Apart (a i) (a p.2) ∧ ¬Apart (a i) (a p.1)

def Acts (a : X → alternatingGroup E) (g : alternatingGroup E) (p q : X × X) :=
  ∀ i j, Touch a p i → Touch a q j → ¬Apart (g*a i*g⁻¹) (a j)

def Valid (a : X → alternatingGroup E) (p : X × X) :=
  Wide a p ∧ (∃ i, Touch a p i) ∧ Acts a 1 p p

def Names (a : X → alternatingGroup E) (p : X × X) (x : E) :=
  Wide a p ∧ points a p={x}

lemma Touch.meets {i : X} (h : Touch a p i) (hp : Wide a p) :
    ∃ x∈points a p, x∈(a i).val.support := by
  obtain ⟨hi,away,near⟩ := h
  rw [apart_iff hi hp.2] at away
  rw [apart_iff hi hp.1] at near
  obtain ⟨x,hx,h1⟩ := not_disjoint_iff.mp near
  exact ⟨x,mem_sdiff.mpr ⟨h1,disjoint_left.mp away hx⟩,hx⟩

lemma triple_entry (all : cycles E ⊆ Set.range a) {x b c : E} (xb : x≠b) (xc : x≠c)
    (bc : b≠c) : ∃ i, a i∈cycles E ∧ (a i).val.support={x,b,c} := by
  have cyc := tri_cycle xb xc bc
  let t : alternatingGroup E := ⟨_,cyc.mem_alternatingGroup⟩
  obtain ⟨i,eq⟩ := all (show t∈cycles E from cyc)
  refine ⟨i,?_⟩
  rw [eq]
  exact ⟨cyc,(tri_action xb xc bc).supp cyc⟩

lemma touch_avoiding (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a)
    (hp : Wide a p) (hx : x∈points a p) {S : Finset E} (small : S.card≤3) (out : x∉S) :
    ∃ i, Touch a p i ∧ x∈(a i).val.support ∧ _root_.Disjoint (a i).val.support S := by
  obtain ⟨in1,out2⟩ := mem_sdiff.mp hx
  let K := (a p.2).val.support
  have space : (insert x (K ∪ S)).card+2≤Fintype.card E := by
    have card : K.card=3 := (show (a p.2).val.IsThreeCycle from hp.2).card_support
    have h := card_insert_le x (K ∪ S)
    have u := card_union_le K S
    omega
  obtain ⟨b,c,hb,hc,bc⟩ := pick_two (insert x (K ∪ S)) space
  simp only [mem_insert,mem_union,not_or] at hb hc
  obtain ⟨i,hi,s⟩ := triple_entry all (Ne.symm hb.1) (Ne.symm hc.1) bc
  have mem : x∈(a i).val.support := by rw [s]; simp
  refine ⟨i,⟨hi,(apart_iff hi hp.2).mpr ?_,?_⟩,mem,?_⟩
  · rw [s]
    rw [disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨out2,hb.2.1,hc.2.1⟩
  · rw [apart_iff hi hp.1]
    exact not_disjoint_iff.mpr ⟨x,mem,in1⟩
  rw [s]
  simp [disjoint_insert_left,out,hb.2.2,hc.2.2]

end
end DFA.Recognition

/-! A single invariant predicate both checks equality of point
names and reads images under arbitrary elements of the group. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E X : Type} [Fintype E] [DecidableEq E] {a : X → alternatingGroup E}
  {p q : X × X} {g : alternatingGroup E} {x y : E}

lemma move_support (g s : alternatingGroup E) (x : E) :
    g.val x ∈ (g*s*g⁻¹).val.support ↔ x∈s.val.support := by
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,support_conj]
  exact mem_map' (f:=g.val.toEmbedding)

lemma acts_iff (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a)
    (hp : Wide a p) (hq : Wide a q) : Acts a g p q ↔
      ∀ x∈points a p, ∀ y∈points a q, g.val x=y := by
  constructor
  · intro h x hx y hy
    by_contra ne
    have away : x∉({g.val⁻¹ y} : Finset E) := by
      rw [mem_singleton]
      exact fun e => ne (by rw [e,apply_inv_self])
    obtain ⟨i,hi,_,out⟩ := touch_avoiding large all hp hx (by simp) away
    have yout : y∉(g*a i*g⁻¹).val.support := by
      have k := (move_support g (a i) (g.val⁻¹ y))
      rw [apply_inv_self] at k
      exact fun l => disjoint_left.mp out (k.mp l) (mem_singleton_self _)
    have sm := (show (g*a i*g⁻¹).val.IsThreeCycle from cycle_conj hi.1 g).card_support
    obtain ⟨j,hj,_,dis⟩ := touch_avoiding large all hq hy sm.le yout
    exact h i j hi hj ((apart_iff (cycle_conj hi.1 g) hj.1).mpr dis.symm)
  · intro h i j hi hj apart
    obtain ⟨x,hx,xs⟩ := hi.meets hp
    obtain ⟨y,hy,ys⟩ := hj.meets hq
    have l := (move_support g _ x).mpr xs
    rw [h x hx y hy] at l
    exact disjoint_left.mp ((apart_iff (cycle_conj hi.1 g) hj.1).mp apart) l ys

lemma valid_iff (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a) :
    Valid a p ↔ ∃ x, Names a p x := by
  constructor
  · rintro ⟨hp,⟨i,hi⟩,hit⟩
    obtain ⟨x,hx,_⟩ := hi.meets hp
    refine ⟨x,hp,?_⟩
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => (acts_iff large all hp hp).mp hit y hy x hx,fun e => e.symm ▸ hx⟩
  · rintro ⟨x,hp,hx⟩
    obtain ⟨i,hi,_,_⟩ := touch_avoiding large all hp (x:=x) (by simp [hx]) (S:=∅)
      (by simp) (by simp)
    refine ⟨hp,⟨i,hi⟩,(acts_iff large all hp hp).mpr ?_⟩
    simp [hx]

lemma action (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a)
    (hp : Names a p x) (hq : Names a q y) : Acts a g p q ↔ g.val x=y := by
  rw [acts_iff large all hp.1 hq.1,hp.2,hq.2]
  simp

theorem any_point (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a) (x : E) :
    ∃ p, Names a p x := by
  obtain ⟨b,c,hb,hc,bc⟩ := pick_two {x} (by rw [card_singleton]; omega)
  obtain ⟨i,hi,si⟩ := triple_entry all (Ne.symm (mem_singleton.not.mp hb))
    (Ne.symm (mem_singleton.not.mp hc)) bc
  have sz : ({x,b,c} : Finset E).card=3 := by
    rw [← si]
    exact (show (a i).val.IsThreeCycle from hi).card_support
  obtain ⟨z,_,hz⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({x,b,c} : Finset E).card < (univ : Finset E).card by rw [card_univ]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hz
  obtain ⟨j,hj,sj⟩ := triple_entry all hz.2.1 hz.2.2 bc
  refine ⟨(i,j),⟨hi,hj⟩,?_⟩
  simp only [points,si,sj]
  ext y
  simp only [mem_sdiff,mem_insert,mem_singleton]
  simp only [mem_singleton] at hb hc
  constructor
  · rintro ⟨(e|e|e),h⟩
    · exact e
    · exact (h (.inr (.inl e))).elim
    · exact (h (.inr (.inr e))).elim
  · rintro rfl
    exact ⟨.inl rfl,by simp [Ne.symm hz.1,Ne.symm hb,Ne.symm hc]⟩

end
end DFA.Recognition
