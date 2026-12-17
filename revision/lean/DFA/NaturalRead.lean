import DFA.Sampling
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin
import DFA.RowLayout

/-!
# Insertion ranks, point queries, and reading a permutation
-/

/-! Rank a point of a permutation within its first k values. -/
namespace DFA.Ranking
noncomputable section
open Equiv Perm Finset
variable {n : ℕ}

def earlier (g : Perm (Fin n)) (k : ℕ) (x : Fin n) :=
  univ.filter fun i : Fin n => i.val < k ∧ g i < g x

def rank (g : Perm (Fin n)) (k : ℕ) (x : Fin n) := (earlier g k x).card

lemma mem_earlier {g : Perm (Fin n)} {i x : Fin n} {k : ℕ} :
    i ∈ earlier g k x ↔ i.val < k ∧ g i < g x := by simp [earlier]

lemma rank_le (g : Perm (Fin n)) (i x : Fin n) : rank g i.val x ≤ i.val := by
  have h : earlier g i.val x ⊆ Iio i := fun _ e => mem_Iio.mpr (mem_earlier.mp e).1
  exact (card_le_card h).trans (Fin.card_Iio _).le

lemma rank_lt (g : Perm (Fin n)) {x i : Fin n} (xi : x < i) : rank g i.val x < i.val := by
  have h : earlier g i.val x ⊂ Iio i := by
    refine ⟨fun _ e => mem_Iio.mpr (mem_earlier.mp e).1,?_⟩
    intro bad
    exact (lt_irrefl _) (mem_earlier.mp (bad (mem_Iio.mpr xi))).2
  exact (card_lt_card h).trans_eq (Fin.card_Iio _)

lemma ranks_strict (g : Perm (Fin n)) {k : ℕ} {x y : Fin n} (ear : x.val < k)
    (xy : g x < g y) : rank g k x < rank g k y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨h,k⟩ := mem_earlier.mp hz
    exact mem_earlier.mpr ⟨h,k.trans xy⟩
  intro bad
  exact (lt_irrefl _) (mem_earlier.mp (bad (mem_earlier.mpr ⟨ear,xy⟩))).2

lemma rank_next (g : Perm (Fin n)) (i x : Fin n) :
    rank g (i.val+1) x = rank g i.val x + if g i < g x then 1 else 0 := by
  by_cases lt : g i < g x
  · have h : earlier g (i.val+1) x = insert i (earlier g i.val x) := by
      ext y
      rw [mem_insert,mem_earlier,mem_earlier]
      by_cases e : y=i
      · simp [e,lt]
      have ne : y.val ≠ i.val := fun q => e (Fin.ext q)
      rw [or_iff_right e]
      exact and_congr_left fun _ => by omega
    have miss : i ∉ earlier g i.val x := fun e => (lt_irrefl _) (mem_earlier.mp e).1
    rw [if_pos lt,rank,h,card_insert_of_not_mem miss,rank]
  · have h : earlier g (i.val+1) x = earlier g i.val x := by
      ext y
      rw [mem_earlier,mem_earlier]
      apply and_congr_left
      intro hy
      have ne : y.val ≠ i.val := fun e => lt (Fin.ext e ▸ hy)
      omega
    rw [if_neg lt,rank,h,rank,Nat.add_zero]

lemma rank_full (g : Perm (Fin n)) (x : Fin n) : rank g n x = (g x).val := by
  rw [rank,← Fin.card_Iio]
  apply card_bij (fun i _ => g i)
  · intro i hi
    exact mem_Iio.mpr (mem_earlier.mp hi).2
  · exact fun _ _ _ _ e => g.injective e
  · intro y hy
    have e := Perm.apply_inv_self g y
    exact ⟨g⁻¹ y,mem_earlier.mpr ⟨(g⁻¹ y).isLt,by rw [e]; exact mem_Iio.mp hy⟩,e⟩

def code (g : Perm (Fin n)) (i : Fin n) : Fin n :=
  ⟨rank g i.val i,(rank_le g i i).trans_lt i.isLt⟩

end
end DFA.Ranking

/-! Insert rank j at position i, moving the old ranks from j up to
i−1 one place higher. -/
namespace DFA.Ranking
noncomputable section
open Equiv Perm
variable {n : ℕ}

def insertAt (i j : Fin n) := (Fin.cycleRange j)⁻¹ * Fin.cycleRange i

lemma at_pivot (i j : Fin n) : insertAt i j i = j := by
  apply (Fin.cycleRange j).injective
  rw [insertAt,mul_apply,apply_inv_self]
  apply Fin.ext
  rw [Fin.coe_cycleRange_of_le le_rfl,Fin.coe_cycleRange_of_le (i:=j) le_rfl,if_pos rfl,if_pos rfl]

lemma unchanged {i j x : Fin n} (le : j ≤ i) (lt : i < x) : insertAt i j x = x := by
  apply (Fin.cycleRange j).injective
  rw [insertAt,mul_apply,apply_inv_self,Fin.cycleRange_of_gt lt,Fin.cycleRange_of_gt (le.trans_lt lt)]

lemma remains {i j x : Fin n} (lt : x < i) (low : x < j) : insertAt i j x = x := by
  apply (Fin.cycleRange j).injective
  rw [insertAt,mul_apply,apply_inv_self]
  exact Fin.ext ((Fin.coe_cycleRange_of_lt lt).trans (Fin.coe_cycleRange_of_lt low).symm)

lemma raised {i j x : Fin n} (lt : x < i) (hi : j ≤ x) :
    (insertAt i j x).val = x.val+1 := by
  have h : j < Fin.cycleRange i x := by
    change j.val < _
    rw [Fin.coe_cycleRange_of_lt lt]
    exact Nat.lt_succ_of_le hi
  have e : insertAt i j x = Fin.cycleRange i x := by
    apply (Fin.cycleRange j).injective
    rw [insertAt,mul_apply,apply_inv_self,Fin.cycleRange_of_gt h]
  rw [e,Fin.coe_cycleRange_of_lt lt]

lemma update_rank (g : Perm (Fin n)) {i x a : Fin n} (xi : x < i)
    (eq : a.val = rank g i.val x) :
    (insertAt i (code g i) a).val = rank g (i.val+1) x := by
  have lt : a < i := eq.trans_lt (rank_lt g xi)
  rw [rank_next]
  by_cases less : g i < g x
  · have le : code g i ≤ a := by
      change rank g i.val i ≤ a.val
      rw [eq]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨v,u⟩ := mem_earlier.mp hy
      exact mem_earlier.mpr ⟨v,u.trans less⟩
    rw [if_pos less,raised lt le,eq]
  · have e : g x ≠ g i := g.injective.ne xi.ne
    have low : a < code g i := eq.trans_lt (ranks_strict g xi (lt_of_le_of_ne (not_lt.mp less) e))
    rw [if_neg less,remains lt low,eq,Nat.add_zero]

def step (g : Perm (Fin n)) (k : ℕ) : Perm (Fin n) :=
  if h : k<n then insertAt ⟨k,h⟩ (code g ⟨k,h⟩) else 1

def partialPerm (g : Perm (Fin n)) : ℕ → Perm (Fin n)
  | 0 => 1
  | k+1 => step g k * partialPerm g k

theorem invariant (g : Perm (Fin n)) (k : ℕ) (le : k ≤ n) (x : Fin n) :
    (x.val < k → (partialPerm g k x).val = rank g k x) ∧
    (k ≤ x.val → partialPerm g k x = x) := by
  induction k with
  | zero => exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ => rfl⟩
  | succ k ih =>
    let i : Fin n := ⟨k,le⟩
    have e : step g k = insertAt i (code g i) := dif_pos le
    obtain ⟨l,r⟩ := ih (by omega)
    rw [partialPerm,mul_apply,e]
    constructor
    · intro h
      by_cases old : x.val < k
      · exact update_rank g (i:=i) old (l old)
      have same : x=i := Fin.ext (show x.val=k by omega)
      rw [r (by omega),same,at_pivot]
      change _ = rank g (i.val+1) i
      rw [rank_next,if_neg (lt_irrefl _),Nat.add_zero]
      rfl
    · intro h
      rw [r (by omega)]
      exact unchanged (show code g i ≤ i from rank_le g i i) h

theorem rank_product (g : Perm (Fin n)) : partialPerm g n = g := by
  ext x
  exact ((invariant g n le_rfl x).1 x.isLt).trans (rank_full g x)

end
end DFA.Ranking

/-! An odd cycle and an involution separate all ranks from 0 to n−1.
The involution also supplies a copy of the two signs within A_n. -/
namespace DFA.Ranking
noncomputable section
open Equiv Perm
variable {n : ℕ}

abbrev A (n : ℕ) := ↥(alternatingGroup (Fin n))

lemma involution (size : 4 ≤ n) : ∃ b : A n, orderOf b=2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have ab : a ≠ b := fun h => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val h)
  have cd : c ≠ d := fun h => (by decide : 2 ≠ (3:ℕ)) (congrArg Fin.val h)
  have ac : a ≠ c := fun h => (by decide : 0 ≠ (2:ℕ)) (congrArg Fin.val h)
  have ad : a ≠ d := fun h => (by decide : 0 ≠ (3:ℕ)) (congrArg Fin.val h)
  have bc : b ≠ c := fun h => (by decide : 1 ≠ (2:ℕ)) (congrArg Fin.val h)
  have bd : b ≠ d := fun h => (by decide : 1 ≠ (3:ℕ)) (congrArg Fin.val h)
  have even : swap a b * swap c d ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup,map_mul,sign_swap ab,sign_swap cd]
    decide
  let t : A n := ⟨_,even⟩
  have sq : t^2=1 := by
    apply Subtype.ext
    change (swap a b * swap c d)^2 = (1 : Perm (Fin n))
    rw [pow_two,← mul_assoc,mul_assoc (swap a b) (swap c d) (swap a b),
      mul_swap_eq_swap_mul (swap c d),swap_apply_of_ne_of_ne ac ad,swap_apply_of_ne_of_ne bc bd,
      ← mul_assoc,swap_mul_self,one_mul,swap_mul_self]
  have ne : t ≠ 1 := by
    intro h
    have eq := congrArg (fun x : A n => x.val a) h
    change (swap a b * swap c d) a = a at eq
    rw [mul_apply,swap_apply_of_ne_of_ne ac ad,swap_apply_left] at eq
    exact ab eq.symm
  exact ⟨t,orderOf_eq_prime sq ne⟩

lemma long_cycle (size : 4 ≤ n) :
    ∃ a : A n, Odd (orderOf a) ∧ n ≤ 2*orderOf a := by
  letI : NeZero n := ⟨by omega⟩
  let i : Fin n := ⟨2*((n-1)/2),by omega⟩
  have ip : i ≠ 0 := by
    intro h
    have eq : 2*((n-1)/2) = 0 := congrArg Fin.val h
    omega
  have ok : i.cycleRange ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup,Fin.sign_cycleRange]
    exact (even_two_mul _).neg_one_pow
  let a : A n := ⟨_,ok⟩
  have order : orderOf a = i.val+1 := by
    rw [← orderOf_injective _ (alternatingGroup (Fin n)).subtype_injective]
    change orderOf i.cycleRange = _
    rw [← lcm_cycleType,Fin.cycleType_cycleRange ip,Multiset.lcm_singleton]
    simp
  refine ⟨a,?_,?_⟩
  · rw [order]; exact ⟨(n-1)/2,rfl⟩
  · rw [order]
    unfold i
    simp only
    omega

theorem two_counters (size : 4 ≤ n) :
    ∃ a b : A n, orderOf b = 2 ∧
      Function.Injective (fun x : Fin n => (a^x.val,b^x.val)) := by
  obtain ⟨a,odd,le⟩ := long_cycle size
  obtain ⟨b,hb⟩ := involution size
  refine ⟨a,b,hb,?_⟩
  intro i j e
  have h : i.val ≡ j.val [MOD orderOf a] := pow_eq_pow_iff_modEq.mp (congrArg Prod.fst e)
  have k : i.val ≡ j.val [MOD orderOf b] := pow_eq_pow_iff_modEq.mp (congrArg Prod.snd e)
  rw [hb] at k
  have m := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr odd)).mp ⟨k,h⟩
  exact Fin.ext (m.eq_of_lt_of_lt (i.isLt.trans_le le) (j.isLt.trans_le le))

end
end DFA.Ranking

/-! Each rank insertion is corrected by the signs immediately before
and after it. At full length both boundary corrections are trivial. -/
namespace DFA.Ranking
noncomputable section
open Equiv Perm
variable {n : ℕ}

def switch {G : Type} [Group G] (t : G) (s : ℤˣ) := if s=1 then 1 else t

def encode {G : Type} [Group G] {t : G} (ht : orderOf t = 2) : ℤˣ →* G where
  toFun := switch t
  map_one' := if_pos rfl
  map_mul' := by
    intro x y
    have e : t*t = 1 := by rw [← pow_two,← ht,pow_orderOf_eq_one]
    rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;>
      simp [switch,e]

lemma encode_inj {G : Type} [Group G] {t : G} (ht : orderOf t=2) :
    Function.Injective (encode ht) := by
  have ne : t ≠ 1 := by intro e; rw [e,orderOf_one] at ht; contradiction
  intro x y e
  change switch t x = switch t y at e
  rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;>
    simp_all [switch,ne,Ne.symm ne]

lemma odd_perm (size : 2 ≤ n) : ∃ t : Perm (Fin n), sign t = -1 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  exact ⟨swap i j,sign_swap fun h => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val h)⟩

variable {t : Perm (Fin n)}

lemma sign_switch (ht : sign t = -1) (s : ℤˣ) : sign (switch t s) = s := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp [switch,ht]

def corrected (ht : sign t = -1) (p : Perm (Fin n)) : A n :=
  ⟨switch t (sign p) * p, by rw [mem_alternatingGroup,map_mul,sign_switch ht,Int.units_mul_self]⟩

def piece (ht : sign t = -1) (s : ℤˣ) (u : Perm (Fin n)) : A n :=
  ⟨switch t (sign u*s) * u * (switch t s)⁻¹, by
    rw [mem_alternatingGroup,map_mul,map_inv,map_mul,sign_switch ht,sign_switch ht]
    rw [mul_comm _ s,mul_assoc s,Int.units_mul_self,mul_one,mul_inv_cancel]⟩

lemma piece_cancel (ht : sign t = -1) (p u : Perm (Fin n)) :
    piece ht (sign p) u * corrected ht p = corrected ht (u*p) := by
  apply Subtype.ext
  change switch t (sign u*sign p) * u * (switch t (sign p))⁻¹ * (switch t (sign p) * p) =
    switch t (sign (u*p)) * (u*p)
  rw [map_mul]
  simp only [mul_assoc,inv_mul_cancel_left]

lemma corrected_step (ht : sign t = -1) (g : A n) (k : ℕ) :
    corrected ht (partialPerm g.val (k+1)) =
      piece ht (sign (partialPerm g.val k)) (step g.val k) * corrected ht (partialPerm g.val k) := by
  rw [partialPerm,piece_cancel]

lemma corrected_end (ht : sign t = -1) (g : A n) :
    corrected ht (partialPerm g.val n) = g := by
  rw [rank_product]
  apply Subtype.ext
  change switch t (sign g.val) * g.val = g.val
  rw [mem_alternatingGroup.mp g.property,switch,if_pos rfl,one_mul]

end
end DFA.Ranking

/-! Compile arbitrary lookup tables on a polynomial number of labels.
The available words include all constants and separate labels pairwise. -/
namespace DFA.Lookup
noncomputable section
open Classical Sampling Control
variable {G I J Y : Type} [Group G]
variable {T : Set (Y → G)} {d m b : ℕ} {a : Y → I} {z : Y → J}

def pull (a : Y → I) : (I → G) →* (Y → G) where
  toFun w := w ∘ a
  map_one' := rfl
  map_mul' _ _ := rfl

def Separates (T : Set (Y → G)) (m : ℕ) (a : Y → I) :=
  ∀ i j, i ≠ j → ∃ f : I → G, f i ≠ f j ∧ Cost T m (f ∘ a)

def Computes (T : Set (Y → G)) (m : ℕ) (a : Y → I) :=
  ∀ f : I → G, Cost T m (f ∘ a)

lemma Computes.weaken (p : Computes T m a) (h : m ≤ b) : Computes T b a :=
  fun f => (p f).weaken h

lemma Computes.factor (p : Computes T m a) (r : Function.FactorsThrough z a) :
    Computes T m z := by
  intro f
  have hf : Function.FactorsThrough (f ∘ z) a :=
    fun _ _ e => congrArg f (r e)
  obtain ⟨u,h⟩ := (Function.factorsThrough_iff _).mp hf
  rw [h]
  exact p u

lemma Computes.separates [Nontrivial G] (p : Computes T m a) : Separates T m a := by
  intro i j ne
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  let f (v : I) := if v=i then g else 1
  exact ⟨f,by simp [f,ne.symm,hg],p f⟩

lemma Separates.pair (p : Separates T m a) (q : Separates T m z) :
    Separates T m (fun y => (a y,z y)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ ne
  by_cases h : i=k
  · have diff : j ≠ l := fun e => ne (Prod.ext h e)
    obtain ⟨f,hf,cf⟩ := q _ _ diff
    exact ⟨f ∘ Prod.snd,hf,cf⟩
  obtain ⟨f,hf,cf⟩ := p _ _ h
  exact ⟨f ∘ Prod.fst,hf,cf⟩

def price (r d m : ℕ) := productCost r d * m

lemma price_mono {r s : ℕ} (l : r ≤ s) : price r d m ≤ price s d m := by
  unfold price productCost unitCost
  gcongr

structure Basis (T : Set (Y → G)) (d : ℕ) : Prop where
  constants : ∀ g, fixed Y g ∈ T
  positive : 0<d
  diameter : ClassDiameter G d
  nonab : Nonabelian G

variable [IsSimpleGroup G]

theorem compile [Fintype I] (basis : Basis T d) (p : Separates T m a)
    (pos : 0<m) : Computes T (price (Fintype.card I) d m) a := by
  let U := {f : I → G | Cost T m (f ∘ a)}
  let π := Pi.evalMonoidHom (fun _ : I => G)
  have const (g : G) : fixed I g ∈ U := (Cost.letter (basis.constants g)).weaken pos
  have mark : Marking U π d := by
    apply simple_marking _ (fun _ => basis.diameter) (fun _ => basis.nonab)
    · rintro i j ne ⟨e,he⟩
      have id (x : G) : e x = x := he _ (const x)
      obtain ⟨f,diff,ok⟩ := p j i ne.symm
      exact diff ((id _).symm.trans (he f ok))
    intro i g
    have mem : g ∈ π i '' U := ⟨fixed I g,const g,rfl⟩
    exact (Cost.letter mem).weaken basis.positive
  intro f
  have ok := product_diameter mark (fun _ _ h => funext h) f
  have k := Cost.project ok (pull a)
  apply k.bind
  rintro _ ⟨t,ht,rfl⟩
  exact ht

theorem table [Fintype I] (basis : Basis T d) (p : Separates T m a)
    (pos : 0<m) {r : ℕ} (le : Fintype.card I ≤ r) :
    Computes T (price r d m) a := (compile basis p pos).weaken (price_mono le)

end
end DFA.Lookup

/-! Transport two 3-cycles whose supports meet at exactly one point.
The two transported cycles determine the image of that point. -/
namespace DFA.Ranking
noncomputable section
open Classical Equiv Perm Alt Finset Lookup Sampling Mixed
variable {n : ℕ}

abbrev Tag (n : ℕ) := ↥(cycles (Fin n))

lemma tri_conj (g : Perm (Fin n)) (i j k : Fin n) :
    g*tri i j k*g⁻¹ = tri (g i) (g j) (g k) := by
  rw [tri,tri,← mul_assoc,mul_swap_eq_swap_mul g i j,mul_assoc _ g,
    mul_swap_eq_swap_mul g j k,mul_assoc,mul_inv_cancel_right]

lemma tag_count (size : 5 ≤ n) : Fintype.card (Tag n) ≤ n^3 := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,k,hj,hk,jk⟩ := pick_two {i} (by simp; omega)
  simp only [mem_singleton] at hj hk
  have ht := tri_cycle (Ne.symm hj) (Ne.symm hk) jk
  let t : A n := ⟨_,ht.mem_alternatingGroup⟩
  have cover (x : Tag n) : ∃ q : Fin n × Fin n × Fin n, x.val.val = tri q.1 q.2.1 q.2.2 := by
    obtain ⟨g,_,hg⟩ := reach_cycle (by simpa) (show t ∈ cycles (Fin n) from ht) x.property
    exact ⟨(g.val i,g.val j,g.val k),(congrArg Subtype.val hg.symm).trans (tri_conj g.val i j k)⟩
  choose b hb using cover
  have inj : Function.Injective b := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    rw [hb,hb,e]
  apply (Fintype.card_le_of_injective b inj).trans
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

def watch (t : Tag n) (g : A n) : Tag n :=
  ⟨MulAut.conj g t.val,cycle_conj t.property g⟩

lemma support_watch (t : Tag n) (g : A n) :
    (watch t g).val.val.support = t.val.val.support.map g.val.toEmbedding := by
  exact support_conj (σ:=g.val) (τ:=t.val.val)

lemma two_views (size : 5 ≤ n) (i : Fin n) :
    ∃ a b : Tag n, Function.FactorsThrough (fun g : A n => g.val i)
      (fun g => (watch a g,watch b g)) := by
  obtain ⟨j,k,hj,hk,jk⟩ := pick_two {i} (by simp; omega)
  simp only [mem_singleton] at hj hk
  have supp : (tri i j k).support = {i,j,k} :=
    support_swap_mul_swap (by simp [Ne.symm hj,Ne.symm hk,jk])
  have ha := tri_cycle (Ne.symm hj) (Ne.symm hk) jk
  have space : ({i,j,k} : Finset (Fin n)).card + 2 ≤ Fintype.card (Fin n) := by
    rw [← supp,ha.card_support,Fintype.card_fin]
    exact size
  obtain ⟨l,m,hl,hm,lm⟩ := pick_two {i,j,k} space
  simp only [mem_insert,mem_singleton,not_or] at hl hm
  have hb := tri_cycle (Ne.symm hl.1) (Ne.symm hm.1) lm
  let a : Tag n := ⟨⟨_,ha.mem_alternatingGroup⟩,ha⟩
  let b : Tag n := ⟨⟨_,hb.mem_alternatingGroup⟩,hb⟩
  have aS : a.val.val.support = {i,j,k} := supp
  have bS : b.val.val.support = {i,l,m} :=
    support_swap_mul_swap (by simp [Ne.symm hl.1,Ne.symm hm.1,lm])
  refine ⟨a,b,?_⟩
  intro g h eq
  obtain ⟨e1,e2⟩ := Prod.mk.inj eq
  have xa : g.val i ∈ (watch a h).val.val.support := by
    rw [← e1,support_watch,aS]
    exact mem_map.mpr ⟨i,by simp,rfl⟩
  have xb : g.val i ∈ (watch b h).val.val.support := by
    rw [← e2,support_watch,bS]
    exact mem_map.mpr ⟨i,by simp,rfl⟩
  rw [support_watch,aS] at xa
  rw [support_watch,bS] at xb
  obtain ⟨x,hx,ex⟩ := mem_map.mp xa
  obtain ⟨y,hy,ey⟩ := mem_map.mp xb
  have xy := h.val.injective (ex.trans ey.symm)
  subst y
  have xi : x=i := by
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hy with e|e|e
    · exact e
    · subst x; simp [hl.1,hl.2.1,hl.2.2] at hx
    · subst x; simp [hm.1,hm.2.1,hm.2.2] at hx
  subst x
  exact ex.symm

end
end DFA.Ranking

/-! A point image and a pair of point images are readable at polynomial
cost from the identity and conjugated layers. -/
namespace DFA.Ranking
noncomputable section
open Classical Equiv Perm Alt Lookup Sampling Mixed Control
variable {n : ℕ}

def layers01 (n : ℕ) := chunk (layers (A n)) 0 2

def fee (n m : ℕ) := price (n^6) (n*4) m + 1

lemma fee_pos (n m : ℕ) : 0 < fee n m := Nat.succ_pos _

lemma basis (size : 8 ≤ n) : Basis (layers01 n) (n*4) := by
  constructor
  · intro x
    have e : fixed (A n) x = diag (A n) (0+0) x := by
      funext g
      change x = MulAut.conj (g^(0+0)) x
      rw [Nat.zero_add,pow_zero,map_one,MulAut.one_apply]
    rw [e]
    exact diag_mem 0 0 (by decide) _
  · omega
  · simpa only [Fintype.card_fin] using alt_class (E:=Fin n) (by simpa)
  · exact alt_nonab (E:=Fin n) (by rw [Fintype.card_fin]; omega)

lemma pair_limit (size : 8 ≤ n) : n*n ≤ n^6 := by
  rw [← sq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma read_label (size : 8 ≤ n) {I : Type} [Fintype I] {f : A n → I} {m : ℕ}
    (p : Separates (layers01 n) m f) (pos : 0<m) (le : Fintype.card I ≤ n^6) :
    Computes (layers01 n) (fee n m) f := by
  letI := alt_simple (E:=Fin n) (by simpa)
  exact (table (basis size) p pos le).weaken (Nat.le_succ _)

lemma watch_reads (t : Tag n) : Separates (layers01 n) 1 (watch t) := by
  intro i j ne
  refine ⟨Subtype.val,fun h => ne (Subtype.ext h),Cost.letter ?_⟩
  have e : Subtype.val ∘ watch t = diag (A n) (0+1) t.val := by
    funext g
    change MulAut.conj g t.val = MulAut.conj (g^(0+1)) t.val
    rw [Nat.zero_add,pow_one]
  rw [e]
  exact diag_mem 0 1 (by decide) _

theorem point_read (size : 8 ≤ n) (i : Fin n) :
    Computes (layers01 n) (fee n 1) (fun g : A n => g.val i) := by
  obtain ⟨a,b,det⟩ := two_views (by omega : 5 ≤ n) i
  have le : Fintype.card (Tag n × Tag n) ≤ n^6 := by
    have t := tag_count (by omega : 5 ≤ n)
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul t t).trans (le_of_eq (by ring))
  exact (read_label size ((watch_reads a).pair (watch_reads b)) (by decide) le).factor det

theorem pair_read (size : 8 ≤ n) (i j : Fin n) :
    Computes (layers01 n) (fee n (fee n 1)) (fun g : A n => (g.val i,g.val j)) := by
  letI := alt_simple (E:=Fin n) (by simpa)
  exact read_label size ((point_read size i).separates.pair (point_read size j).separates)
    (fee_pos _ _) (by rw [Fintype.card_prod,Fintype.card_fin]; exact pair_limit size)

end
end DFA.Ranking

/-! Reading all insertion ranks with the two counters. The cost
of joining n tests, then applying one lookup, stays polynomial. -/
namespace DFA.Ranking
noncomputable section
open Classical Equiv Perm Alt Lookup Sampling Mixed Control
variable {n : ℕ}

def counterPrice (n : ℕ) := n * fee n (fee n 1)
def rankPrice (n : ℕ) := fee n (counterPrice n)

lemma counter_read (size : 8 ≤ n) (w : A n) (i : Fin n) (k : ℕ) (le : k≤n) :
    Cost (layers01 n) (k * fee n (fee n 1)) (fun g : A n => w^rank g.val k i) := by
  induction k with
  | zero =>
    have e (g : A n) : rank g.val 0 i = 0 := by simp [rank,earlier]
    simp only [e,pow_zero]
    exact Cost.one _ _
  | succ k ih =>
    let j : Fin n := ⟨k,le⟩
    have term := pair_read size j i (fun p => w^(if p.1 < p.2 then (1:ℕ) else 0))
    rw [Nat.succ_mul]
    have u := (ih (by omega)).mul term
    convert u using 1
    funext g
    rw [Pi.mul_apply]
    change w ^ rank g.val (j.val+1) i = _ * w ^ (if g.val j < g.val i then (1:ℕ) else 0)
    rw [rank_next,pow_add]

lemma count_separation (size : 8 ≤ n) (i : Fin n) :
    Separates (layers01 n) (counterPrice n) (fun g : A n => code g.val i) := by
  obtain ⟨a,b,_,inj⟩ := two_counters (by omega : 4 ≤ n)
  have cost (t : A n) :
      Cost (layers01 n) (counterPrice n) ((fun j : Fin n => t^j.val) ∘
        (fun g : A n => code g.val i)) :=
    (counter_read size t i i.val i.isLt.le).weaken (Nat.mul_le_mul_right _ i.isLt.le)
  intro j l ne
  by_cases eq : a^j.val = a^l.val
  · exact ⟨_,fun e => ne (inj (Prod.ext eq e)),cost b⟩
  · exact ⟨_,eq,cost a⟩

theorem rank_read (size : 8 ≤ n) (i : Fin n) :
    Computes (layers01 n) (rankPrice n) (fun g : A n => code g.val i) := by
  apply read_label size (count_separation size i)
  · exact Nat.mul_pos (by omega) (fee_pos _ _)
  · rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0<n)).trans (pair_limit size)

end
end DFA.Ranking

/-! Reading an arbitrary relabeling h in A_n using just fixed constants
and h c h⁻¹. The displayed bound is an explicit polynomial in n. -/
namespace DFA.Ranking
noncomputable section
open Classical Equiv Perm Alt Lookup Sampling Mixed Control
variable {n : ℕ}

def insertionPrice (n : ℕ) := fee n (n*rankPrice n)
def readingPrice (n : ℕ) := n*insertionPrice n

lemma sign_token (size : 8 ≤ n) (χ : ℤˣ →* A n) (k : ℕ) (le : k≤n) :
    Cost (layers01 n) (k * rankPrice n)
      (fun g : A n => χ (sign (partialPerm g.val k))) := by
  induction k with
  | zero =>
    simp only [partialPerm,map_one]
    exact Cost.one _ _
  | succ k ih =>
    let i : Fin n := ⟨k,le⟩
    have q := rank_read size i (fun j => χ (sign (insertAt i j)))
    rw [Nat.succ_mul,add_comm]
    have ok := q.mul (ih (by omega))
    convert ok using 1
    funext g
    rw [partialPerm,map_mul,map_mul,step,dif_pos (show k<n from le)]
    rfl

lemma prefix_sign (size : 8 ≤ n) (i : Fin n) :
    Separates (layers01 n) (n*rankPrice n)
      (fun g : A n => sign (partialPerm g.val i.val)) := by
  obtain ⟨b,hb⟩ := involution (by omega : 4 ≤ n)
  intro x y ne
  exact ⟨encode hb,(encode_inj hb).ne ne,
    (sign_token size (encode hb) i.val i.isLt.le).weaken (Nat.mul_le_mul_right _ i.isLt.le)⟩

lemma insertion_read (size : 8 ≤ n) (i : Fin n) {t : Perm (Fin n)} (ht : sign t= -1) :
    Cost (layers01 n) (insertionPrice n)
      (fun g : A n => piece ht (sign (partialPerm g.val i.val)) (step g.val i.val)) := by
  letI := alt_simple (E:=Fin n) (by simpa)
  have rc := (rank_read size i).weaken
    (Nat.le_mul_of_pos_left (rankPrice n) (by omega : 0<n))
  have tableCost := read_label size ((prefix_sign size i).pair rc.separates)
    (Nat.mul_pos (by omega) (fee_pos _ _)) (by
      rw [Fintype.card_prod,Fintype.card_units_int,Fintype.card_fin]
      exact (Nat.mul_le_mul_right n (by omega : 2≤n)).trans (pair_limit size))
  have f := tableCost fun p => piece ht p.1 (insertAt i p.2)
  convert f using 1
  funext g
  rw [step,dif_pos i.isLt]
  rfl

lemma corrected_cost (size : 8 ≤ n) {t : Perm (Fin n)} (ht : sign t= -1)
    (k : ℕ) (le : k ≤ n) :
    Cost (layers01 n) (k * insertionPrice n) (fun g : A n => corrected ht (partialPerm g.val k)) := by
  induction k with
  | zero =>
    have eq : (fun g : A n => corrected ht (partialPerm g.val 0)) = 1 := by
      funext g
      apply Subtype.ext
      change switch t (sign 1) * (1 : Perm (Fin n)) = 1
      rw [map_one,switch,if_pos rfl,mul_one]
    rw [eq]
    exact Cost.one _ _
  | succ k ih =>
    let i : Fin n := ⟨k,le⟩
    rw [Nat.succ_mul,add_comm]
    have u := (insertion_read size i ht).mul (ih (by omega))
    convert u using 1
    funext g
    rw [corrected_step]
    rfl

theorem natural_read (size : 8 ≤ n) : ReadCost (A n) (readingPrice n) := by
  obtain ⟨t,ht⟩ := odd_perm (by omega : 2 ≤ n)
  have e := corrected_cost size ht n le_rfl
  simp only [corrected_end] at e
  exact e

end
end DFA.Ranking

/-! Alternating actions satisfy the hypotheses of the avoiding branch. -/
namespace DFA.Rows
noncomputable section
open Classical Finset Sampling Control Mixed Schedule

open Equiv Perm Alt Ranking

lemma keep_cycles {r n : ℕ} (len : 3 ∣ n) :
    ∀ z ∈ cycles (Fin r), z^(n+1)=z := by
  intro z hz
  have h : orderOf z=3 := (Subgroup.orderOf_coe z).symm.trans
    (show z.val.IsThreeCycle from hz).orderOf
  rw [pow_succ,orderOf_dvd_iff_pow_eq_one.mp (show orderOf z ∣ n by rwa [h]),one_mul]

def natural_model {r n : ℕ} (size : 8≤r) (len : 3 ∣ n) (c : ℕ → A r)
    (last : c n=1) (law : ∀ z, Mixed.evaluate z c (n+1)=1) :
    Model (A r) n r (readingPrice r) where
  S := cycles (Fin r)
  c := c
  last := last
  law := law
  keep := keep_cycles len
  closed := cycles_closed (by rw [Fintype.card_fin]; omega)
  diam := by simpa only [Fintype.card_fin] using (cycle_diameter (E:=Fin r))
  read := natural_read size

end
end DFA.Rows
