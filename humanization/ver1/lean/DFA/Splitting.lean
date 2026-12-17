import DFA.Averages
import DFA.Residues
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Simultaneous coverage and decomposition of the periods
-/

/-! Pairwise probability bounds suffice to balance the period split.
A blocker for p is useful if none of the other designated primes blocks. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {X : Type} {μ : Law X} {bad : X → ℕ → Prop} {U C : Finset ℕ}
  {a : ℚ} {p t : ℕ}

structure Estimates (μ : Law X) (bad : X → ℕ → Prop) (U : Finset ℕ) (a : ℚ) : Prop where
  pos : 0≤a
  one : ∀ p∈U, a/2 ≤ μ.avg (fun w => bit (bad w p))
  pair : ∀ p∈U, ∀ q∈U, p≠q → μ.avg (fun w => bit (bad w p ∧ bad w q)) ≤ a*a

def Solo (C : Finset ℕ) (b : ℕ → Prop) (p : ℕ) :=
  b p ∧ ∀ q∈C, b q → p=q

lemma solo_bit (b : ℕ → Prop) (C : Finset ℕ) (p : ℕ) :
    bit (b p) - ∑ q∈C.erase p, bit (b p ∧ b q) ≤ bit (Solo C b p) := by
  have nn : 0 ≤ ∑ q∈C.erase p, bit (b p ∧ b q) := sum_nonneg fun _ _ => bit_nonneg _
  by_cases hit : b p
  · rw [bit_true hit]
    by_cases h : Solo C b p
    · rw [bit_true h]; linarith
    have e : ∃ q∈C, b q ∧ p≠q := by
      by_contra! no
      exact h ⟨hit,no⟩
    obtain ⟨q,hq,bq,ne⟩ := e
    have l := single_le_sum (f:=fun q => bit (b p ∧ b q)) (fun _ _ => bit_nonneg _)
      (mem_erase.mpr ⟨Ne.symm ne,hq⟩)
    dsimp only at l
    rw [bit_true (And.intro hit bq)] at l
    linarith [bit_nonneg (Solo C b p)]
  rw [bit_false hit]
  linarith [bit_nonneg (Solo C b p)]

theorem Estimates.solo (h : Estimates μ bad U a) (cap : 8*t*a≤1)
    (small : C.card≤2*t) (sub : C⊆U) (hp : p∈U) :
    a/4 ≤ μ.avg (fun w => bit (Solo C (bad w) p)) := by
  have bound : ∑ q∈C.erase p, μ.avg (fun w => bit (bad w p ∧ bad w q)) ≤ a/4 := by
    calc
      _ ≤ ∑ _q∈C.erase p, a*a := sum_le_sum fun q hq =>
        h.pair _ hp q (sub (mem_erase.mp hq).2) (Ne.symm (mem_erase.mp hq).1)
      _ ≤ (2*t:ℚ)*(a*a) := by
        rw [sum_const,nsmul_eq_mul]
        have l : (C.erase p).card≤2*t := card_erase_le.trans small
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (mul_self_nonneg a)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right cap h.pos]
  have l := μ.mono (fun w _ => solo_bit (bad w) C p)
  rw [μ.sub,μ.sum] at l
  linarith [h.one _ hp]

end
end DFA.Splitting

/-! An ordered pair of periods is separated if one prime from a
designated list blocks and no other prime on either side interferes. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {X : Type} {μ : Law X} {bad : X → ℕ → Prop} {U C D B : Finset ℕ}
  {a : ℚ} {p t : ℕ}

def Clear (C : Finset ℕ) (b : ℕ → Prop) := ∀ p∈C, ¬ b p

def wins (C B : Finset ℕ) (b : ℕ → Prop) (p : ℕ) :=
  p∉B ∧ Solo (C∪B) b p

lemma wins_le (sub : C⊆D) (b : ℕ → Prop) (B : Finset ℕ) :
    ∑ p∈C, bit (wins C B b p) ≤ bit (Clear B b ∧ ¬Clear D b) := by
  by_cases yes : ∃ p∈C, wins C B b p
  · obtain ⟨p,hp,out,hb,unique⟩ := yes
    have clear : Clear B b := fun q hq e => out ((unique q (mem_union_right _ hq) e).symm ▸ hq)
    have no : ¬Clear D b := fun h => h _ (sub hp) hb
    rw [bit_true (And.intro clear no),sum_eq_single_of_mem p hp]
    · exact bit_le _
    intro q hq ne
    exact bit_false fun h => ne (unique q (mem_union_left _ hq) h.2.1).symm
  rw [sum_eq_zero fun p hp => bit_false (fun e => yes ⟨p,hp,e⟩)]
  exact bit_nonneg _

lemma wins_avg (h : Estimates μ bad U a) (cap : 8*t*a≤1)
    (sc : C.card=t) (sb : B.card≤t) (uc : C⊆U) (ub : B⊆U) (hp : p∈C) (out : p∉B) :
    a/4 ≤ μ.avg (fun w => bit (wins C B (bad w) p)) := by
  have size : (C∪B).card≤2*t :=
    (card_union_le _ _).trans (by omega)
  simpa only [wins,out,not_false_eq_true,true_and] using
    h.solo cap size (union_subset uc ub) (uc hp)

end
end DFA.Splitting

/-! For each large set of prime divisors, many small sets survive
while the large one is blocked. The designations need not agree
between different large sets. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {X : Type} {μ : Law X} {bad : X → ℕ → Prop} {U C H : Finset ℕ}
  {a : ℚ} {p t y : ℕ} {A : ℕ → Finset ℕ}

def opportunities (H : Finset ℕ) (A : ℕ → Finset ℕ) (t p : ℕ) :=
  H.filter fun x => (A x).card≤t ∧ p∉A x

structure Design (H : Finset ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ)
    (t : ℕ) (a : ℚ) : Prop where
  scale : 8*t*a≤1
  size : 1≤16*t*a
  keys : ∀ x∈H, A x⊆U
  room : ∀ p∈U, H.card≤4*(opportunities H A t p).card

lemma nonnegative (μ : Law X) (f : X → Prop) : 0≤μ.avg (fun w => bit (f w)) :=
  μ.lower fun _ _ => bit_nonneg _

lemma sweep_prime (env : Design H A U t a) (h : Estimates μ bad U a) (uc : C⊆U)
    (sc : C.card=t) (hp : p∈C) :
    H.card*a/16 ≤ ∑ x∈H, μ.avg (fun w => bit (wins C (A x) (bad w) p)) := by
  let S := opportunities H A t p
  have space : (H.card:ℚ)≤4*S.card := by exact_mod_cast env.room _ (uc hp)
  calc
    _ ≤ (S.card:ℚ)*(a/4) := by linarith [mul_le_mul_of_nonneg_right space h.pos]
    _ = ∑ _x∈S, a/4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x∈S, μ.avg (fun w => bit (wins C (A x) (bad w) p)) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨mem,small,out⟩ := mem_filter.mp hx
      exact wins_avg h env.scale sc small uc (env.keys x mem) hp out
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => nonnegative μ (fun w => wins C (A x) (bad w) p))

def separates (A : ℕ → Finset ℕ) (b : ℕ → Prop) (x y : ℕ) :=
  Clear (A x) b ∧ ¬Clear (A y) b

theorem sweep_period (env : Design H A U t a) (h : Estimates μ bad U a)
    (hy : y∈H) (many : t≤(A y).card) :
    (H.card:ℚ)/256 ≤
      ∑ x∈H, μ.avg (fun w => bit (separates A (bad w) x y)) := by
  obtain ⟨C,sub,sc⟩ := exists_subset_card_eq many
  calc
    _ ≤ ∑ _p∈C, H.card*a/16 := by
      rw [sum_const,nsmul_eq_mul,sc]
      linarith [mul_le_mul_of_nonneg_left env.size (Nat.cast_nonneg (α:=ℚ) H.card)]
    _ ≤ ∑ p∈C, ∑ x∈H, μ.avg (fun w => bit (wins C (A x) (bad w) p)) :=
      sum_le_sum fun _ hp => sweep_prime env h (sub.trans (env.keys _ hy)) sc hp
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← μ.sum]
      exact μ.mono fun w _ => wins_le sub (bad w) (A x)

end
end DFA.Splitting

/-! A fixed choice separates at least a 1/512 fraction of all
ordered pairs. Both children shrink by an absolute factor. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {X : Type} {μ : Law X} {bad : X → ℕ → Prop} {U H : Finset ℕ}
  {a : ℚ} {t : ℕ} {A : ℕ → Finset ℕ}

def survivors (H : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ → Prop) :=
  H.filter (fun x => Clear (A x) b)

def failures (H : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ → Prop) :=
  H.filter (fun x => ¬Clear (A x) b)

lemma count_pairs (H : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ → Prop) :
    ∑ y∈H, ∑ x∈H, bit (separates A b x y) =
      ((survivors H A b).card:ℚ)*(failures H A b).card := by
  have prod (x y) : bit (separates A b x y) = bit (Clear (A x) b)*bit (¬Clear (A y) b) := by
    by_cases h : Clear (A x) b <;> simp [separates,bit,h]
  simp only [prod,← sum_mul,← mul_sum,sum_bits]
  rfl

lemma expect_pairs (env : Design H A U t a) (h : Estimates μ bad U a)
    (many : H.card ≤ 2*(H.filter (fun y => t≤(A y).card)).card) :
    (H.card:ℚ)*H.card/512 ≤
      μ.avg (fun w => ∑ y∈H, ∑ x∈H, bit (separates A (bad w) x y)) := by
  let S := H.filter fun y => t≤(A y).card
  have size : (H.card:ℚ)≤2*S.card := by exact_mod_cast many
  rw [μ.sum]
  calc
    _ ≤ ∑ _y∈S, (H.card:ℚ)/256 := by
      rw [sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℚ) H.card)]
    _ ≤ ∑ y∈S, μ.avg (fun w => ∑ x∈H, bit (separates A (bad w) x y)) := by
      apply sum_le_sum
      intro y hy
      rw [μ.sum]
      exact sweep_period env h (mem_filter.mp hy).1 (mem_filter.mp hy).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => μ.lower fun _ _ => sum_nonneg fun _ _ => bit_nonneg _)

theorem balanced (env : Design H A U t a) (h : Estimates μ bad U a)
    (many : H.card ≤ 2*(H.filter (fun y => t≤(A y).card)).card) :
    ∃ w, μ.ok w ∧ H.card * H.card ≤ 512 * (survivors H A (bad w)).card *
      (failures H A (bad w)).card := by
  obtain ⟨w,ok,le⟩ := μ.pick (fun w => ∑ y∈H, ∑ x∈H, bit (separates A (bad w) x y))
  have bd := (expect_pairs env h many).trans le
  rw [count_pairs] at bd
  refine ⟨w,ok,?_⟩
  have hh : (H.card:ℚ)*H.card≤512*(survivors H A (bad w)).card*(failures H A (bad w)).card :=
    by linarith
  exact_mod_cast hh

end
end DFA.Splitting

/-! Block a prime if no coefficient is a square modulo it.
Pairwise estimates, including the interval rounding errors. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {R p q D j : ℕ} {U : Finset ℕ}

def blocks (D : ℕ) (w : List ℕ) (p : ℕ) := ∀ z∈w, failAt D p z
def chance (j : ℕ) : ℚ := (1/2)^j

structure Eligible (R D j p : ℕ) : Prop where
  prime : p.Prime
  odd : 2<p
  cop : p.Coprime D
  le : p≤R
  far : 4*j≤p

lemma single_block (pos : 0<R) (h : Eligible R D j p) :
    chance j/2 ≤ (draws (die R pos) j).avg (fun w => bit (blocks D w p)) := by
  unfold blocks
  rw [many_draws]
  have pp : (2:ℚ)<p := by exact_mod_cast h.odd
  have l : (2:ℚ)/p≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have cut : (j:ℚ)*(2/p)≤1/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by decide : (0:ℚ)<2)]
    have far : (4:ℚ)*j≤p := by exact_mod_cast h.far
    linarith
  have v : (1:ℚ)/2≤(1-2/(p:ℚ))^j :=
    le_trans (by linarith) (bernoulli _ l j)
  have a := single_fail pos h.prime h.odd h.cop h.le
  apply le_trans _ (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr l) (by decide)) a j)
  rw [chance,div_pow,div_pow,one_pow]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right v (by positivity)

lemma pair_block (pos : 0<R) (h : Eligible R D j p) (k : Eligible R D j q) (ne : p≠q) :
    (draws (die R pos) j).avg (fun w => bit (blocks D w p ∧ blocks D w q)) ≤
      chance j*chance j := by
  have e (w) : (blocks D w p ∧ blocks D w q) ↔ ∀ z∈w, failAt D p z ∧ failAt D q z := by
    simp only [blocks,forall_and]
  simp only [e]
  rw [many_draws,chance,← mul_pow]
  have a := pair_fail pos h.prime k.prime h.odd k.odd h.cop k.cop ne h.le k.le
  exact pow_le_pow_left₀ ((die R pos).lower fun _ _ => bit_nonneg _)
    (a.trans (by norm_num)) j

theorem blocker_bounds (pos : 0<R) (all : ∀ p∈U, Eligible R D j p) :
    Estimates (draws (die R pos) j) (blocks D) U (chance j) :=
  ⟨by unfold chance; positivity,fun _ hp => single_block pos (all _ hp),
    fun _ hp _ hq ne => pair_block pos (all _ hp) (all _ hq) ne⟩

end
end DFA.Splitting

/-! If fewer than half the periods have only popular prime
divisors, the median number of remaining prime divisors is positive. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r t p : ℕ} {H : Finset ℕ}

def low (H : Finset ℕ) (t : ℕ) := H.filter fun h => (rare H h).card≤t
def high (H : Finset ℕ) (t : ℕ) := H.filter fun h => t≤(rare H h).card
def keys (H : Finset ℕ) := H.biUnion (rare H)

theorem median (env : Periods r H) (few : 2*(low H 0).card<H.card) :
    ∃ t, 0<t ∧ t≤r ∧ H.card≤2*(low H t).card ∧ H.card≤2*(high H t).card := by
  let pred (t) := H.card≤2*(low H t).card
  have last : pred r := by
    have e : low H r=H := filter_true_of_mem fun _ h => upper_rare env h
    unfold pred
    rw [e]
    omega
  have ok : ∃ t, pred t := ⟨r,last⟩
  let m := Nat.find ok
  have hit : pred m := Nat.find_spec ok
  have pos : 0<m := Nat.pos_of_ne_zero fun e => (not_le_of_gt few) (e ▸ hit)
  refine ⟨m,pos,Nat.find_min' ok last,hit,?_⟩
  have miss : ¬pred (m-1) := Nat.find_min ok (by change m-1<m; omega)
  have e : high H m = H.filter fun h => ¬ (rare H h).card≤m-1 := by
    ext h
    simp only [high,mem_filter]
    apply and_congr_right
    intro _
    omega
  have card : (low H (m-1)).card+(high H m).card=H.card := by
    rw [e]
    exact filter_card_add_filter_neg_card_eq_card _
  unfold pred at miss
  omega

lemma key_rare (hp : p∈keys H) : 8*(fans H p).card < H.card := by
  obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp
  by_contra! e
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨h,hh,(mem_sdiff.mp hp).1⟩,e⟩)

lemma key_room (many : H.card≤2*(low H t).card) (hp : p∈keys H) :
    H.card≤4*(opportunities H (rare H) t p).card := by
  have sub : low H t ⊆ opportunities H (rare H) t p ∪ fans H p := by
    intro h hh
    obtain ⟨mem,small⟩ := mem_filter.mp hh
    by_cases yes : p∈rare H h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,(mem_sdiff.mp yes).1⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem,small,yes⟩)
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := key_rare hp
  omega

end
end DFA.Splitting

/-! A single short coefficient list balances the two classes of
periods. There is no assertion of full independence across primes. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r t p j : ℕ} {H : Finset ℕ}

lemma choose_depth (pos : 0<t) : ∃ j, 0<j ∧ 8*t≤2^j ∧ 2^j≤16*t := by
  let j := Nat.clog 2 (8*t)
  have h : 0<j := Nat.clog_pos (by decide) (by omega)
  have b := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<8*t)
  refine ⟨j,h,Nat.le_pow_clog (by decide) _,?_⟩
  have e : 2^j=2^(Nat.pred j)*2 := by rw [← pow_succ,show j.pred+1=j from Nat.succ_pred_eq_of_pos h]
  change 2^(Nat.pred j)<8*t at b
  omega

lemma actual_design (lo : H.card≤2*(low H t).card) (l : 8*t≤2^j) (u : 2^j≤16*t) :
    Design H (rare H) (keys H) t (chance j) := by
  refine ⟨?_,?_,fun h hh _ hp => mem_biUnion.mpr ⟨h,hh,hp⟩,fun _ hp => key_room lo hp⟩
  · rw [chance,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast l
  rw [chance,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast u

lemma big_prime (env : Periods r H) {h : ℕ} (hh : h∈H) (hp : p∈h.primeFactors) :
    64*(r+1)<p := by
  by_contra! h
  exact env.rough _ hh _ h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma eligible_key (env : Periods r H) (small : 2^j≤16*r) (hp : p∈keys H) :
    Eligible (2^r) (common H) j p := by
  obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp
  have fact := (mem_sdiff.mp hp).1
  have lb := big_prime env hh fact
  have cap : j<2^j := Nat.lt_two_pow_self
  exact ⟨Nat.prime_of_mem_primeFactors fact,by omega,rare_coprime hp,
    (Nat.le_of_mem_primeFactors fact).trans (env.le _ hh),by omega⟩

def success (H : Finset ℕ) (w : List ℕ) := survivors H (rare H) (blocks (common H) w)
def rejected (H : Finset ℕ) (w : List ℕ) := failures H (rare H) (blocks (common H) w)

theorem random_cut (env : Periods r H) (few : 2*(low H 0).card<H.card) :
    ∃ w : List ℕ, 0<w.length ∧ 2^w.length≤16*r ∧ (∀ z∈w, z<(2^r)^4) ∧
      H.card*H.card≤512*(success H w).card*(rejected H w).card := by
  obtain ⟨t,pos,le,lo,hi⟩ := median env few
  obtain ⟨j,hj,l,u⟩ := choose_depth pos
  have short : 2^j≤16*r := u.trans (Nat.mul_le_mul_left _ le)
  have en := actual_design lo l u
  have large : 0<2^r := by positivity
  have bounds := blocker_bounds large (fun p h => eligible_key env short h)
  obtain ⟨w,ok,good⟩ := balanced en bounds hi
  obtain ⟨len,gen⟩ := draws_ok ok
  exact ⟨w,len.symm ▸ hj,by rw [len]; exact short,fun z hz => die_ok large (gen z hz),good⟩

end
end DFA.Splitting

/-! The product of quadratics at translated indices. All subtractions
are between natural numbers in the proper order. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {p C D i j z : ℕ} {w : List ℕ}

def ready (C D : ℕ) (w : List ℕ) := ∀ z∈w, affine D z<C
def quadratic (C D z i : ℕ) := (C+i)^2-affine D z
def poly (C D : ℕ) (w : List ℕ) (i : ℕ) := (w.map (fun z => quadratic C D z i)).prod

lemma ready.parts (h : ready C D (z::w)) : affine D z<C ∧ ready C D w :=
  ⟨h _ List.mem_cons_self,fun _ hy => h _ (List.mem_cons_of_mem _ hy)⟩

lemma large_base (l : affine D z<C) (i) : affine D z<(C+i)^2 :=
  l.trans_le ((Nat.le_add_right C i).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)))

lemma quadratic_pos (l : affine D z<C) (i) : 0<quadratic C D z i :=
  Nat.sub_pos_of_lt (large_base l i)

lemma quadratic_step (l : affine D z<C) (lt : i<j) :
    quadratic C D z i < quadratic C D z j := by
  have s := Nat.pow_lt_pow_left (Nat.add_lt_add_left lt C) (by decide : (2:ℕ)≠0)
  unfold quadratic
  have := large_base l i
  omega

lemma quadratic_mod (l : affine D z<C) : Modular (quadratic C D z) := by
  intro p i j m
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (affine D z))
  rw [quadratic,quadratic,Nat.sub_add_cancel (large_base l i).le,
    Nat.sub_add_cancel (large_base l j).le]
  exact (m.add_left C).pow 2

lemma poly_cons (C D z i : ℕ) (w : List ℕ) :
    poly C D (z::w) i=quadratic C D z i * poly C D w i := by
  simp [poly]

lemma poly_pos (ok : ready C D w) (i : ℕ) : 0<poly C D w i := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons z w ih =>
    rw [poly_cons]
    exact Nat.mul_pos (quadratic_pos ok.parts.1 i) (ih ok.parts.2)

lemma poly_mod (ok : ready C D w) : Modular (poly C D w) := by
  induction w with
  | nil => exact fun {_ _ _} _ => Nat.ModEq.refl 1
  | cons z w ih =>
    intro p i j e
    rw [poly_cons,poly_cons]
    exact (quadratic_mod ok.parts.1 e).mul (ih ok.parts.2 e)

lemma poly_weak (ok : ready C D w) (lt : i<j) : poly C D w i ≤ poly C D w j := by
  induction w with
  | nil => exact le_rfl
  | cons z w ih =>
    rw [poly_cons,poly_cons]
    exact Nat.mul_le_mul (quadratic_step ok.parts.1 lt).le (ih ok.parts.2)

theorem poly_strict (ok : ready C D w) (pos : 0<w.length) : StrictMono (poly C D w) := by
  cases w with
  | nil => exact (not_lt_of_ge (Nat.zero_le 0) pos).elim
  | cons z w =>
    intro i j l
    rw [poly_cons,poly_cons]
    exact (Nat.mul_lt_mul_of_pos_right (quadratic_step ok.parts.1 l)
      (poly_pos ok.parts.2 i)).trans_le (Nat.mul_le_mul_left _ (poly_weak ok.parts.2 l))

theorem poly_cap (C D : ℕ) (w : List ℕ) (i : ℕ) :
    poly C D w i≤((C+i)^2)^w.length := by
  induction w with
  | nil => exact le_rfl
  | cons z w ih =>
    rw [poly_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

end
end DFA.Splitting

/-! Exact translation of the sampled classes into the two offset
properties used by the recurring and avoiding row programs. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {p C D h r z : ℕ} {w : List ℕ} {H : Finset ℕ}

lemma solve (pos : 0<p) (ok : ready C D w) (mem : z∈w) (hit : affine D z%p∈squares p) :
    ∃ i, p ∣ poly C D w i := by
  obtain ⟨x,_,e⟩ := mem_image.mp hit
  let i := p*C+x-C
  have hi : C+i ≡ x [MOD p] := by
    have v := Nat.le_mul_of_pos_left C pos
    rw [show C+i=p*C+x by unfold i; omega]
    exact Nat.mul_add_mod p C x
  have eq : affine D z ≡ (C+i)^2 [MOD p] :=
    ((hi.pow 2).trans (show x^2 ≡ affine D z [MOD p] from e)).symm
  have d : p ∣ quadratic C D z i := (Nat.modEq_iff_dvd' (large_base (ok _ mem) i).le).mp eq
  exact ⟨i,dvd_trans d (List.dvd_prod (List.mem_map_of_mem mem))⟩

lemma forced (pd : p ∣ D) (pos : 0<p) (z : ℕ) : affine D z%p∈squares p := by
  have e := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left pd z)).add_left 1
  change (1+D*z)%p∈squares p
  have h : (1+D*z)%p=1^2%p := by simpa only [one_pow,Nat.add_zero] using e
  rw [h]
  exact in_squares _ _ pos

lemma obstruction (prime : p.Prime) (ok : ready C D w) (miss : blocks D w p)
    (i : ℕ) : ¬p ∣ poly C D w i := by
  induction w with
  | nil => exact prime.not_dvd_one
  | cons z w ih =>
    rw [poly_cons,prime.dvd_mul]
    rintro (a|b)
    · have eq := (Nat.modEq_iff_dvd' (large_base ok.parts.1 i).le).mpr a
      apply miss z List.mem_cons_self
      rw [show affine D z%p=(C+i)^2%p from eq]
      exact in_squares _ _ prime.pos
    exact ih ok.parts.2 (fun x hx => miss x (List.mem_cons_of_mem z hx)) b

def offsets (r C D : ℕ) (w : List ℕ) (i : ℕ) := (poly C D w i)^(r/w.length+1)

theorem includes (env : Periods r H) (len : 0<w.length) (short : 2^w.length≤16*r)
    (ok : ready C (common H) w) (yes : h∈success H w) :
    Recurs (offsets r C (common H) w) h := by
  obtain ⟨hh,clear⟩ := mem_filter.mp yes
  apply recur_power (poly_mod ok) (poly_pos ok) (env.pos _ hh) (fun _ hp => tick_power env hh short len hp)
  intro p hp
  by_cases heavy : p∈popular H
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil w (List.ne_nil_of_length_pos len)
    exact solve (Nat.pos_of_mem_primeFactors hp) ok hz
      (forced (common_mem heavy) (Nat.pos_of_mem_primeFactors hp) _)
  have h := clear p (mem_sdiff.mpr ⟨hp,heavy⟩)
  unfold blocks failAt at h
  push_neg at h
  obtain ⟨z,hz,hit⟩ := h
  exact solve (Nat.pos_of_mem_primeFactors hp) ok hz hit

theorem excludes (ok : ready C (common H) w) (no : h∈rejected H w) (i : ℕ) :
    ¬h ∣ offsets r C (common H) w i := by
  have bad := (mem_filter.mp no).2
  unfold Clear at bad
  push_neg at bad
  obtain ⟨p,rareP,block⟩ := bad
  have hp := (mem_sdiff.mp rareP).1
  have prime := Nat.prime_of_mem_primeFactors hp
  intro d
  exact obstruction prime ok block i
    (prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hp) d))

end
end DFA.Splitting

/-! An explicit width bound for all input sizes, with no hidden
dependence on the choice of coefficients. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r s i j C D : ℕ} {w : List ℕ} {H : Finset ℕ}

def width (r s : ℕ) := 512*(r+1)*(r+s+1)

structure Short (r : ℕ) (F : ℕ → ℕ) : Prop where
  pos : ∀ i, 0<F i
  inc : StrictMono F
  cap : ∀ s i, i≤2^s → F i≤2^width r s

def start (r : ℕ) := 2^(12*r+2)

lemma translate (env : Periods r H) (small : ∀ z∈w, z<(2^r)^4) :
    ready (start r) (common H) w := by
  intro z hz
  have a := Nat.mul_le_mul (common_bound env) (small _ hz).le
  rw [← pow_add,← pow_mul,mul_comm r] at a
  rw [affine,start,pow_add]
  have := Nat.one_le_two_pow (n:=12*r)
  norm_num at a ⊢
  omega

lemma add_power {m n a b : ℕ} (u : m≤2^a) (v : n≤2^b) : m+n≤2^(a+b+1) := by
  have x := u.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b))
  have y := v.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a))
  rw [pow_succ]
  omega

lemma degree (small : 2^j≤16*r) : j*(r/j+1) ≤ 17*r := by
  have a : j<2^j := Nat.lt_two_pow_self
  have b := Nat.mul_div_le r j
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem offsets_short (ok : ready (start r) D w) (len : 0<w.length)
    (small : 2^w.length≤16*r) : Short r (offsets r (start r) D w) := by
  refine ⟨fun i => pow_pos (poly_pos ok i) _,fun _ _ l =>
    Nat.pow_lt_pow_left (poly_strict ok len l) (Nat.succ_ne_zero _),?_⟩
  intro s i hi
  have sum : start r+i≤2^(12*r+2+s+1) := add_power le_rfl hi
  have b := (poly_cap (start r) D w i).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left sum 2) _)
  apply (Nat.pow_le_pow_left b (r/w.length+1)).trans
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ (degree small)).trans
  unfold width
  nlinarith [Nat.zero_le (r*s),Nat.zero_le (r*r)]

end
end DFA.Splitting

/-! A crude polynomial bound for the i-th prime, to provide enough
distinct offsets with no additional small divisors. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {i u n : ℕ}

lemma prime_count (p : 0<n) :
    4^n ≤ (2*n)^(Nat.count Nat.Prime (2*n+1)+1) := by
  have c : n.centralBinom ≤ (2*n)^(Nat.count Nat.Prime (2*n+1)) := by
    let S := (range (2*n+1)).filter Nat.Prime
    rw [Nat.count_eq_card_filter_range,← prod_const]
    apply le_trans _ (prod_le_prod (fun p (_ : p∈S) => Nat.zero_le (p^n.centralBinom.factorization p))
      (fun p _ => Nat.pow_factorization_choose_le (by omega : 0<2*n)))
    rw [prod_subset (filter_subset Nat.Prime (range (2*n+1))) ?_,Nat.prod_pow_factorization_centralBinom]
    intro p hp out
    have neg : ¬p.Prime := fun h => out (mem_filter.mpr ⟨hp,h⟩)
    rw [Nat.factorization_eq_zero_of_non_prime _ neg,pow_zero]
  rw [pow_succ']
  exact (Nat.four_pow_le_two_mul_self_mul_centralBinom _ p).trans (Nat.mul_le_mul_left _ c)

lemma many_primes (u : ℕ) : 2^u < Nat.count Nat.Prime (2^(2*u+5)+1) := by
  let n := 2^(2*u+4)
  have e : 2*n=2^(2*u+5) := (pow_succ' _ _).symm
  have le := prime_count (n:=n) (by unfold n; positivity)
  rw [e,show 4=2^2 by decide,← pow_mul,← pow_mul,Nat.pow_le_pow_iff_right (by decide)] at le
  have l : (2*u+5)*(2^u+1)<2*n := by
    have v : u < 2^u := Nat.lt_two_pow_self
    have b : 0<2^u := by positivity
    unfold n
    rw [pow_add,two_mul,pow_add]
    nlinarith [Nat.mul_le_mul_right (2^u) v.le]
  by_contra! h
  exact not_lt_of_ge (le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))) l

theorem nth_upper (bd : i≤2^u) : Nat.nth Nat.Prime i ≤ 2^(2*u+5) := by
  by_contra! h
  have low := Nat.count_monotone Nat.Prime (show 2^(2*u+5)+1≤Nat.nth Nat.Prime i from h)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime] at low
  exact (not_le_of_gt (many_primes u)) (low.trans bd)

def fresh (r i : ℕ) := Nat.nth Nat.Prime (2^r+i)

lemma fresh_prime (r i : ℕ) : (fresh r i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

lemma fresh_inc (r : ℕ) : StrictMono (fresh r) := fun _ _ l =>
  Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.add_lt_add_left l _)

lemma fresh_large (r i : ℕ) : 2^r < fresh r i := by
  have h := (Nat.nth_strictMono Nat.infinite_setOf_prime).add_le_nat (2^r+i) 0
  rw [Nat.nth_prime_zero_eq_two,Nat.add_zero] at h
  exact (by omega : 2^r < 2^r+i+2).trans_le h

end
end DFA.Splitting

/-! A leaf for periods with no rare prime factors. Use fresh,
strictly increasing primes in the split from the remaining periods. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r h : ℕ} {H : Finset ℕ}

def anchor (r : ℕ) (H : Finset ℕ) := (common H)^r
def multiples (r : ℕ) (H : Finset ℕ) (i : ℕ) := anchor r H*fresh r i

def Leaf (r : ℕ) (H : Finset ℕ) :=
  ∃ M : ℕ, 0<M ∧ M≤2^(8*r^2) ∧ ∀ h∈H, h ∣ M

lemma anchor_pos (r : ℕ) (H : Finset ℕ) : 0<anchor r H :=
  pow_pos (common_pos H) _

lemma anchor_bound (env : Periods r H) : anchor r H≤2^(8*r^2) := by
  apply (Nat.pow_le_pow_left (common_bound env) r).trans
  rw [← pow_mul,← pow_mul,show r*(8*r)=8*r^2 by ring]

lemma anchor_divides (env : Periods r H) (hh : h∈low H 0) : h ∣ anchor r H := by
  obtain ⟨mem,small⟩ := mem_filter.mp hh
  refine full_divisor (env.pos _ mem) (common_pos H) ?_ ?_
  · intro p hp
    exact (env.le _ mem).trans (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
  intro p hp
  apply common_mem
  by_contra out
  have pos : 0<(rare H h).card := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨hp,out⟩⟩
  omega

theorem low_leaf (env : Periods r H) : Leaf r (low H 0) :=
  ⟨anchor r H,anchor_pos _ _,anchor_bound env,fun _ hh => anchor_divides env hh⟩

theorem low_recurs (env : Periods r H) (hh : h∈low H 0) :
    Recurs (multiples r H) h := by
  have d (i) : h ∣ multiples r H i := dvd_mul_of_dvd_left (anchor_divides env hh) _
  exact ⟨fun i => (Nat.modEq_zero_iff_dvd.mpr (d (h+i))).trans (Nat.modEq_zero_iff_dvd.mpr (d i)).symm,
    0,env.pos _ (mem_filter.mp hh).1,d 0⟩

theorem other_avoids (env : Periods r H) (hh : h∈H \ low H 0) (i : ℕ) :
    ¬h ∣ multiples r H i := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hh
  have pos : 0<(rare H h).card := lt_of_not_ge (fun e => out (mem_filter.mpr ⟨mem,e⟩))
  obtain ⟨p,hp⟩ := card_pos.mp pos
  have fact := (mem_sdiff.mp hp).1
  have prime := Nat.prime_of_mem_primeFactors fact
  intro d
  rcases prime.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors fact) d) with a|a
  · exact (prime.coprime_iff_not_dvd.mp (rare_coprime hp)) (prime.dvd_of_dvd_pow a)
  have e := (Nat.prime_dvd_prime_iff_eq prime (fresh_prime r i)).mp a
  exact (not_le_of_gt (fresh_large r i)) (e ▸ (Nat.le_of_mem_primeFactors fact).trans (env.le _ mem))

theorem multiples_short (env : Periods r H) : Short r (multiples r H) := by
  refine ⟨fun _ => Nat.mul_pos (anchor_pos _ _) (fresh_prime _ _).pos,fun _ _ l =>
    Nat.mul_lt_mul_of_pos_left (fresh_inc _ l) (anchor_pos _ _),?_⟩
  intro s i hi
  have cap : fresh r i ≤ 2^(2*(r+s+1)+5) := nth_upper (add_power le_rfl hi)
  apply (Nat.mul_le_mul (anchor_bound env) cap).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold width
  nlinarith [Nat.zero_le (r*s),Nat.zero_le (r*r)]

end
end DFA.Splitting

/-! One complete period split. A child either has a common multiple
or loses at least one period in 512. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r h : ℕ} {H S T : Finset ℕ} {F : ℕ → ℕ}

def Smaller (H S : Finset ℕ) := 512*S.card≤511*H.card

structure Fork (r : ℕ) (H S T : Finset ℕ) (F : ℕ → ℕ) : Prop where
  left : S.Nonempty
  right : T.Nonempty
  cover : S∪T=H
  good : Short r F
  recurs : ∀ h∈S, Recurs F h
  avoids : ∀ h∈T, ∀ i, ¬h ∣ F i

lemma Fork.disjoint (h : Fork r H S T F) : Disjoint S T := by
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨i,_,d⟩ := (h.recurs p a).2
  exact h.avoids p b i d

lemma reduction {x y k : ℕ} (pos : 0<k) (add : x+y=k) (pair : k*k≤512*x*y) :
    0<x ∧ 512*y≤511*k := by
  have h : k*k ≤ (512*x)*k := pair.trans (Nat.mul_le_mul_left _ (by omega))
  have l := le_of_mul_le_mul_right h pos
  omega

lemma partition (H : Finset ℕ) (w : List ℕ) :
    success H w ∪ rejected H w = H ∧ Disjoint (success H w) (rejected H w) := by
  constructor
  · ext x
    simp only [success,rejected,survivors,failures,mem_union,mem_filter]
    tauto
  exact disjoint_left.mpr fun _ a b => (mem_filter.mp b).2 (mem_filter.mp a).2

lemma rare_fork (env : Periods r H) (few : 2*(low H 0).card<H.card) :
    ∃ S T F, Fork r H S T F ∧ Smaller H S ∧ Smaller H T := by
  obtain ⟨w,len,cap,small,bound⟩ := random_cut env few
  obtain ⟨eq,dis⟩ := partition H w
  have add : (success H w).card+(rejected H w).card=H.card :=
    (card_union_of_disjoint dis).symm.trans (congrArg card eq)
  obtain ⟨left,red⟩ := reduction env.nonempty.card_pos add bound
  rw [mul_right_comm 512] at bound
  obtain ⟨right,l⟩ := reduction env.nonempty.card_pos ((add_comm _ _).trans add) bound
  have ok := translate env small
  refine ⟨success H w,rejected H w,offsets r (start r) (common H) w,?_,l,red⟩
  exact ⟨card_pos.mp left,card_pos.mp right,eq,offsets_short ok len cap,
    fun _ h => includes env len cap ok h,fun _ h i => excludes ok h i⟩

theorem branch (env : Periods r H) : Leaf r H ∨
    ∃ S T F, Fork r H S T F ∧ (Leaf r S ∨ Smaller H S) ∧ Smaller H T := by
  by_cases small : 2*(low H 0).card<H.card
  · obtain ⟨S,T,F,h,l,e⟩ := rare_fork env small
    exact .inr ⟨S,T,F,h,.inr l,e⟩
  have sub : low H 0⊆H := filter_subset _ _
  by_cases full : low H 0=H
  · exact .inl (full ▸ low_leaf env)
  have left : 0<(low H 0).card := by have := env.nonempty.card_pos; omega
  have l := card_lt_card (show low H 0 ⊂ H from ssubset_of_subset_of_ne sub full)
  have a := card_sdiff_add_card_eq_card sub
  refine .inr ⟨low H 0,H \ low H 0,multiples r H,?_,.inl (low_leaf env),?_⟩
  · exact ⟨card_pos.mp left,card_pos.mp (by omega),union_sdiff_of_subset sub,
      multiples_short env,fun _ hh => low_recurs env hh,fun _ hh i => other_avoids env hh i⟩
  unfold Smaller
  omega

end
end DFA.Splitting

/-! The complete balanced tree, including an explicit linear
bound on depth in the bit length of the period. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {r d : ℕ} {S H : Finset ℕ}

inductive Tree (r : ℕ) : Finset ℕ → ℕ → Prop
  | leaf {H d} (h : Leaf r H) : Tree r H d
  | fork {H S T F d} (f : Fork r H S T F)
      (a : Tree r S d) (b : Tree r T d) : Tree r H (d+1)

lemma Periods.sub (env : Periods r H) (inc : S⊆H) (pos : S.Nonempty) : Periods r S :=
  ⟨pos,fun h hh => env.pos h (inc hh),fun h hh => env.le h (inc hh),
    fun h hh => env.rough h (inc hh)⟩

lemma reduce_allowance (fit : H.card*511^(d+1)<512^(d+1)) (cut : Smaller H S) :
    S.card*511^d<512^d := by
  unfold Smaller at cut
  rw [pow_succ,pow_succ] at fit
  have h := Nat.mul_le_mul_right (511^d) cut
  apply lt_of_mul_lt_mul_left (a:=512)
  · nlinarith only [h,fit]
  exact Nat.zero_le _

lemma depth (d : ℕ) (env : Periods r H) (fit : H.card*511^d<512^d) : Tree r H d := by
  induction d generalizing H with
  | zero =>
    rw [pow_zero,pow_zero,mul_one] at fit
    have := env.nonempty.card_pos
    omega
  | succ d ih =>
    rcases branch env with all|⟨S,T,F,f,first,second⟩
    · exact .leaf all
    apply Tree.fork f
    · rcases first with h|h
      · exact .leaf h
      exact ih (env.sub (by rw [← f.cover]; exact subset_union_left) f.left) (reduce_allowance fit h)
    exact ih (env.sub (by rw [← f.cover]; exact subset_union_right) f.right)
      (reduce_allowance fit second)

set_option exponentiation.threshold 520 in
lemma halves : 2*511^512≤512^512 := by decide

lemma fits (env : Periods r H) :
    H.card*511^(512*(r+1))<512^(512*(r+1)) := by
  have le : H.card≤2^r := by
    have sub : H⊆(range (2^r+1)).erase 0 := by
      intro h hh
      exact mem_erase.mpr ⟨(env.pos h hh).ne',mem_range.mpr (Nat.lt_succ_of_le (env.le h hh))⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_range.mpr (Nat.zero_lt_succ _)),card_range]
    exact le_refl _
  have lt : H.card<2^(r+1) := by
    rw [pow_succ]
    have := env.nonempty.card_pos
    omega
  rw [pow_mul,pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left halves (r+1))
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right lt (by positivity)

theorem period_tree (env : Periods r H) : Tree r H (512*(r+1)) := depth _ env (fits env)

end
end DFA.Splitting

/-! A single tree selected before any group, quotient or marked
generating list. All possible kernel returns enter this tree. -/
namespace DFA.Splitting
noncomputable section
open Classical Phases Finset Sampling
variable {R B r h : ℕ}

def candidates (R B : ℕ) := (range (R+1)).filter fun h => 0<h ∧ Rough B h

lemma candidate : h∈candidates R B ↔ 0<h ∧ h≤R ∧ Rough B h := by
  rw [candidates,mem_filter,mem_range,Nat.lt_succ_iff]
  tauto

lemma all_valid (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤B) :
    Periods r (candidates R B) := by
  have one : Rough B 1 := fun _ _ hp => hp.not_dvd_one
  refine ⟨⟨1,candidate.mpr ⟨by decide,pos,one⟩⟩,fun _ hh => (candidate.mp hh).1,
    fun _ hh => (candidate.mp hh).2.1.trans scale,?_⟩
  intro h hh p l hp
  exact (candidate.mp hh).2.2 p (l.trans cut) hp

theorem universal_tree (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤B) :
    Tree r (candidates R B) (512*(r+1)) := period_tree (all_valid pos scale cut)

theorem contains_return {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [IsSimpleGroup H] {n : ℕ}
    (α : MulAut G) (π : G →* H) (surj : Function.Surjective π)
    (ha : Nonabelian H) (card : Fintype.card G≤2^R) (pos : 0<n)
    (e : α^n=1) (rough : Rough B n) : period α π ∈ candidates R B := by
  obtain ⟨lo,hi,_⟩ := phase_return α π surj ha card pos e
  exact candidate.mpr ⟨lo,hi,rough.of_dvd (period_of_pow π e)⟩

end
end DFA.Splitting
