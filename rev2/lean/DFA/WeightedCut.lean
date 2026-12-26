import DFA.Splitting

/-!
# A cut on a multiset of periods

Copies of the same period have distinct indices. The size of this
multiset affects the estimates on the cut but never the number of slots
in an offset table. Those tables still need only one row per period.
-/
namespace DFA.Splitting.Weighted
noncomputable section
open Classical Finset
variable {I : Type} {r p h : ℕ} {H B : Finset ℕ} {C : Finset I} {f : I → ℕ}

structure Sample (r : ℕ) (H : Finset ℕ) (C : Finset I) (f : I → ℕ) : Prop where
  env : Periods r H
  live : C.Nonempty
  mem : ∀ i∈C, f i ∈ H

def base (C : Finset I) (f : I → ℕ) := Nat.floorRoot C.card ((∏ i∈C, f i)^8)
def head (C : Finset I) (f : I → ℕ) := C.filter fun i => f i ∣ base C f
def uses (C : Finset I) (f : I → ℕ) (p : ℕ) := C.filter fun i => p ∣ residual (base C f) (f i)

lemma Sample.positive (s : Sample r H C f) : 0 < ∏ i∈C, f i :=
  prod_pos fun i h => s.env.pos _ (s.mem i h)

lemma Sample.pos (s : Sample r H C f) : 0<base C f :=
  Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr
    ⟨s.live.card_pos.ne',(pow_pos s.positive _).ne'⟩)

lemma Sample.bound (s : Sample r H C f) : base C f ≤ 2^(8*r) := by
  apply (Nat.pow_le_pow_iff_left s.live.card_pos.ne').mp
  apply (Nat.le_of_dvd (pow_pos s.positive 8) Nat.floorRoot_pow_dvd).trans
  have a := prod_le_prod (s:=C) (f:=f) (g:=fun _ => 2^r) (fun _ _ => Nat.zero_le _)
    (fun i hi => s.env.le _ (s.mem i hi))
  rw [prod_const] at a
  apply (Nat.pow_le_pow_left a 8).trans
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact le_of_eq (by congr 1; ring)

theorem small (s : Sample r H C f) (hp : p.Prime) :
    8*(uses C f p).card < C.card := by
  let w := p^((base C f).factorization p+1)
  let S := uses C f p
  have sub : S ⊆ C := filter_subset _ _
  have a (i) (e : i∈S) : w ∣ f i :=
    survives hp (s.env.pos _ (s.mem i (sub e))) s.pos (mem_filter.mp e).2
  have b := prod_dvd_prod_of_dvd (fun _ => w) f a
  rw [prod_const] at b
  have d := dvd_trans b (prod_dvd_prod_of_subset S C f sub)
  by_contra! big
  apply missing hp s.pos
  apply Nat.pow_dvd_iff_dvd_floorRoot.mp
  apply dvd_trans _ (pow_dvd_pow_of_dvd d 8)
  rw [← pow_mul w,mul_comm S.card]
  exact pow_dvd_pow _ big

def meets (D : ℕ) (B : Finset ℕ) (h : ℕ) : Prop := ∃ p∈B, p ∣ residual D h
def tags (C : Finset I) (f : I → ℕ) (B : Finset ℕ) := C.filter (meets (base C f) B ∘ f)

lemma remaining {D : ℕ} (pos : 0<h) (no : ¬h ∣ D) :
    ∃ p, p.Prime ∧ p ∣ residual D h := by
  apply Nat.exists_prime_and_dvd
  intro e
  have d := (residual_iff pos D 1).mpr (by rw [e])
  exact no (by simpa using d)

lemma mean (s : Sample r H C f) {i : I} (hi : i∈C \ head C f) :
    1/4 ≤ (die (2^r) (Nat.two_pow_pos _)).avg
      (fun z => bit (meets (base C f) (blocksAt r z) (f i))) := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hi
  have a := s.mem _ mem
  obtain ⟨p,hp,d⟩ := remaining (D:=base C f) (s.env.pos _ a)
    (fun h => out (mem_filter.mpr ⟨mem,h⟩))
  obtain ⟨large,le⟩ := s.env.large_prime a hp d
  have l : (4:ℚ) ≤ p := by exact_mod_cast (by omega : 4≤p)
  have q : (2:ℚ)/p ≤ 1/2 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have lo : (1:ℚ)/4 ≤ (1-2/p)/2 := by linarith
  apply (lo.trans (single_fail (Nat.two_pow_pos r) hp (by omega) (Nat.coprime_one_right p) le)).trans
  apply Law.mono
  intro z _
  by_cases b : failAt 1 p z
  · have good : meets (base C f) (blocksAt r z) (f i) :=
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hp,b⟩,d⟩
    rw [bit_true good]
    exact bit_le _
  rw [bit_false b]
  exact bit_nonneg _

theorem enough (s : Sample r H C f) (few : 2*(head C f).card < C.card) :
    ∃ z < (2^r)^4, C.card ≤ 8*(tags C f (blocksAt r z)).card := by
  let S := C \ head C f
  let μ := die (2^r) (Nat.two_pow_pos _)
  let g (i z) := bit ((meets (base C f) (blocksAt r z) ∘ f) i)
  obtain ⟨z,hz,high⟩ := μ.pick (fun z => ∑ i∈S, g i z)
  have low : (∑ _i∈S, (1:ℚ)/4) ≤ ∑ i∈S, μ.avg (g i) :=
    sum_le_sum fun _ e => mean s e
  rw [← μ.sum] at low
  have l := low.trans high
  unfold g at l
  rw [sum_const,nsmul_eq_mul,sum_bits] at l
  have n : S.card ≤ 4*(S.filter (meets (base C f) (blocksAt r z) ∘ f)).card := by
    have : (S.card:ℚ) ≤ 4*(S.filter (meets (base C f) (blocksAt r z) ∘ f)).card := by linarith
    exact_mod_cast this
  have sub : S.filter (meets (base C f) (blocksAt r z) ∘ f) ⊆ tags C f (blocksAt r z) :=
    filter_subset_filter _ sdiff_subset
  have a : S.card+(head C f).card = C.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨z,die_ok _ hz,by have := card_le_card sub; omega⟩

lemma more (C : Finset I) (f : I → ℕ) (B : Finset ℕ) (p : ℕ) :
    (tags C f (insert p B)).card ≤ (tags C f B).card+(uses C f p).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i e
  obtain ⟨mem,v,hv,d⟩ := mem_filter.mp e
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_union_right _ (mem_filter.mpr ⟨mem,d⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem,v,hv,d⟩)

lemma thin (s : Sample r H C f) (prime : ∀ p∈B, p.Prime)
    (big : C.card ≤ 8*(tags C f B).card) :
    ∃ T ⊆ B, C.card ≤ 8*(tags C f T).card ∧ 4*(tags C f T).card ≤ C.card := by
  induction B using Finset.induction_on with
  | empty =>
    have e : tags C f ∅ = ∅ := by ext; simp [tags,meets]
    rw [e,card_empty] at big
    have := s.live.card_pos
    omega
  | @insert p B hp ih =>
    by_cases a : C.card ≤ 8*(tags C f B).card
    · obtain ⟨T,z,b⟩ := ih (fun x h => prime x (mem_insert_of_mem h)) a
      exact ⟨T,z.trans (subset_insert _ _),b⟩
    have x := small s (prime p (mem_insert_self _ _))
    have y := more C f B p
    exact ⟨_,Subset.rfl,big,by omega⟩

end
end DFA.Splitting.Weighted
