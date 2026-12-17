import DFA.Auxiliary
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A shallow period tree with linear logarithmic width

The two children have different guarantees. On the first there is
a zero among the residues. On the second the main offsets avoid
zero, and one auxiliary progression permits a three-colour test.
-/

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

namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r h : ℕ} {H S T : Finset ℕ} {F : ℕ → ℕ}

def multiples (r : ℕ) (H : Finset ℕ) (i : ℕ) := core H*fresh r i

def Leaf (r : ℕ) (H : Finset ℕ) := ∃ M : ℕ, 0<M ∧ M≤2^(8*r) ∧ ∀ h∈H, h ∣ M

theorem heavy_leaf (env : Periods r H) : Leaf r (heavy H) :=
  ⟨core H,core_pos env,core_bound env,fun _ hh => (mem_filter.mp hh).2⟩

theorem heavy_returns (env : Periods r H) (hh : h∈heavy H) :
    Returns (multiples r H) h (2^r*h) := by
  obtain ⟨mem,dv⟩ := mem_filter.mp hh
  have d (i) : h ∣ multiples r H i := dvd_mul_of_dvd_left dv _
  exact ⟨fun i => (Nat.modEq_zero_iff_dvd.mpr (d _)).trans (Nat.modEq_zero_iff_dvd.mpr (d i)).symm,
    0,Nat.mul_pos (Nat.two_pow_pos _) (env.pos _ mem),d 0⟩

theorem other_avoids (env : Periods r H) (hh : h∈H \ heavy H) (i : ℕ) :
    ¬ h ∣ multiples r H i := by
  obtain ⟨p,hp,dp⟩ := surviving_prime env hh
  have mem := (mem_sdiff.mp hh).1
  intro d
  have div := (residual_iff (env.pos h mem) (core H) (fresh r i)).mp d
  have e := (Nat.prime_dvd_prime_iff_eq hp (fresh_prime r i)).mp (dvd_trans dp div)
  exact (not_le_of_gt (fresh_large r i)) (e ▸ (env.large_prime mem hp dp).2)

theorem multiples_short (env : Periods r H) : Short r (multiples r H) := by
  refine ⟨fun _ => Nat.mul_pos (core_pos env) (fresh_prime _ _).pos,fun _ _ l =>
    Nat.mul_lt_mul_of_pos_left (fresh_inc _ l) (core_pos env),?_⟩
  intro s i hi
  have cap : fresh r i ≤ 2^(2*(r+s+1)+5) := nth_upper (add_power le_rfl hi)
  apply (Nat.mul_le_mul (core_bound env) cap).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

def Smaller (H S : Finset ℕ) := 8*S.card ≤ 7*H.card

structure Fork (r : ℕ) (H S T : Finset ℕ) (F : ℕ → ℕ) : Prop where
  left : S.Nonempty
  right : T.Nonempty
  cover : S∪T=H
  good : Short r F
  recurs : ∀ h∈S, Returns F h (2^r*h)
  avoids : ∀ h∈T, ∀ i, ¬h ∣ F i
  aux : ∀ h∈T, Auxiliary r S h
  size : T.card ≤ 2^r

lemma Fork.disjoint (f : Fork r H S T F) : Disjoint S T := by
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨i,_,d⟩ := (f.recurs p a).2
  exact f.avoids p b i d

theorem branch (env : Periods r H) : Leaf r H ∨
    ∃ S T F, Fork r H S T F ∧ (Leaf r S ∨ Smaller H S) ∧ Smaller H T := by
  have hn := env.nonempty.card_pos
  by_cases few : 2*(heavy H).card<H.card
  · obtain ⟨z,hz,B,sub,lo,hi⟩ := single_cut env few
    let T := marked H B
    have inc : T ⊆ H := filter_subset _ _
    have e : (H\T).card+T.card=H.card := card_sdiff_add_card_eq_card inc
    change H.card≤8*T.card at lo
    change 4*T.card≤H.card at hi
    refine .inr ⟨H\T,T,offsets r (core H) (H\T) z,?_,.inr ?_,?_⟩
    · exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),
        by rw [union_comm,union_sdiff_of_subset inc],offsets_short env hz _,
        fun _ h => offsets_return env hz sdiff_subset h,fun _ h => offsets_miss env hz sub h,
        fun _ h => cut_aux env sub h,(card_le_card inc).trans env.card⟩
    · unfold Smaller; omega
    unfold Smaller; omega
  have sub : heavy H⊆H := filter_subset _ _
  by_cases full : heavy H=H
  · exact .inl (full ▸ heavy_leaf env)
  have l := card_lt_card (show heavy H ⊂ H from ssubset_of_subset_of_ne sub full)
  have a := card_sdiff_add_card_eq_card sub
  refine .inr ⟨heavy H,H \ heavy H,multiples r H,?_,.inl (heavy_leaf env),?_⟩
  · exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),union_sdiff_of_subset sub,
      multiples_short env,fun _ hh => heavy_returns env hh,fun _ hh => other_avoids env hh,
      fun _ hh => heavy_aux env hh,(card_le_card sdiff_subset).trans env.card⟩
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

lemma reduce_allowance (fit : H.card*7^(d+1)<8^(d+1)) (cut : Smaller H S) :
    S.card*7^d<8^d := by
  unfold Smaller at cut
  rw [pow_succ,pow_succ] at fit
  have h := Nat.mul_le_mul_right (7^d) cut
  apply lt_of_mul_lt_mul_left (a:=8)
  · nlinarith only [h,fit]
  exact Nat.zero_le _

lemma depth (d : ℕ) (env : Periods r H) (fit : H.card*7^d<8^d) : Tree r H d := by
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

lemma halves : 2*7^8≤8^8 := by decide

lemma fits (env : Periods r H) :
    H.card*7^(8*(r+1))<8^(8*(r+1)) := by
  have le := env.card
  have lt : H.card<2^(r+1) := by
    rw [pow_succ]
    have := env.nonempty.card_pos
    omega
  rw [pow_mul,pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left halves (r+1))
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right lt (by positivity)

theorem period_tree (env : Periods r H) : Tree r H (8*(r+1)) := depth _ env (fits env)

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
    Tree r (candidates R B) (8*(r+1)) := period_tree (all_valid pos scale cut)

theorem contains_return {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [IsSimpleGroup H] {n : ℕ}
    (α : MulAut G) (π : G →* H) (surj : Function.Surjective π)
    (ha : Nonabelian H) (card : Fintype.card G≤2^R) (pos : 0<n)
    (e : α^n=1) (rough : Rough B n) : period α π ∈ candidates R B := by
  obtain ⟨lo,hi,_⟩ := phase_return α π surj ha card pos e
  exact candidate.mpr ⟨lo,hi,rough.of_dvd (period_of_pow π e)⟩

end
end DFA.Splitting
