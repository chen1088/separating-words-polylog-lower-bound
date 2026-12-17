import DFA.Queries
import DFA.RowLayout
import DFA.RowControl
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import DFA.Averages
import DFA.Phases
import Mathlib.Data.Finset.Prod

/-!
# Gaps, square residues, and separating a period
-/

namespace DFA.Splitting

/-- The offsets modulo h repeat with period u and include a zero. -/
def Returns (F : ℕ → ℕ) (h u : ℕ) :=
  (∀ i, F (u+i) % h=F i % h) ∧ ∃ j<u, h ∣ F j

end DFA.Splitting

/-! The unshifted gap constants in the recurring branch are fixed
before all input data. They cancel any list indexed by residues. -/
namespace DFA.Rows
noncomputable section
open Schedule Control
variable {G I : Type} [Group G] {h N n d e : ℕ} {F : ℕ → ℕ}

def minimumGaps (h n e : ℕ) := h*(n+1)*needed e (n+1)

theorem universal_gaps {u : ℕ} (M : Model G n d e) (recurs : Splitting.Returns F h u)
    (enough : minimumGaps u n e ≤ N) :
    ∃ (A : I → G) (B : ℕ → I → G), ∀ U : ℕ → I → G,
      U 0 * A * product (fun i => U (F i%h) * B i) N = 1 := by
  obtain ⟨rep,j,hj,hz⟩ := recurs
  let V := fun i (U : ℕ → I → G) => U (F i%h)
  have step : Repeats V u := by
    intro i
    unfold V
    rw [rep]
  have mixed (z : I → G) : Mixed.evaluate z (fun i => fixed I (M.c i)) (n+1) = 1 := by
    funext i
    rw [eval_coord,M.law,Pi.one_apply]
  obtain ⟨A,B,k⟩ := (cancel step (Nat.succ_pos n) mixed (read_all M.read V u) hj N enough 1).physical
  refine ⟨A,B,fun U => ?_⟩
  specialize k U
  unfold V at k
  rwa [Nat.dvd_iff_mod_eq_zero.mp hz] at k

lemma telescope (U A : G) (B V X t : ℕ → G)
    (eq : ∀ i<N, X i = t i * V i * (t i)⁻¹) :
    U * (A * (t 0)⁻¹) * product (fun i => X i * (t i * B i * (t (i+1))⁻¹)) N =
       U * A * product (fun i => V i * B i) N * (t N)⁻¹ := by
  induction N with
  | zero => rw [product_zero,product_zero,mul_one,mul_one,mul_assoc]
  | succ N ih =>
    rw [product_next,product_next,← mul_assoc,ih (fun i l => eq i (by omega)),
      eq N (Nat.lt_succ_self _)]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

def flank (F : ℕ → ℕ) (p h N : ℕ) (v Z : G) (i : ℕ) :=
  if i=N then Z⁻¹ else v^(p*(F i/h))

lemma plug (s : MulAut G) {v : G} (per : s^h=MulAut.conj v) (Z U A : G)
    (p : ℕ) (B : ℕ → G)
    (ok : ∀ V : ℕ → G, V 0 * A * product (fun i => V (F i%h) * B i) N = 1) :
    let t := flank F p h N v Z
    U * (A * (t 0)⁻¹) * product
      (fun i => (s^(p*F i)) U * (t i * B i * (t (i+1))⁻¹)) N = Z := by
  let t := flank F p h N v Z
  let V (j : ℕ) := (s^(p*j)) U
  have rel (i : ℕ) (lt : i<N) :
      (s^(p*F i)) U = t i * V (F i%h) * (t i)⁻¹ := by
    unfold t flank V
    rw [if_neg lt.ne,splitOffset p (F i) h,pow_add,MulAut.mul_apply,period_pow per,
      MulAut.conj_apply]
  have good := ok V
  have eq : V 0 = U := by unfold V; rw [Nat.mul_zero,pow_zero,MulAut.one_apply]
  rw [eq] at good
  dsimp only
  rw [telescope U A B (fun i => V (F i%h)) (fun i => (s^(p*F i)) U) t rel,good]
  rw [one_mul]
  simp only [t,flank,↓reduceIte,inv_inv]

end
end DFA.Rows

/-! Literal schedules. A time slot is blank or carries just one
symbol. All padding is on the right, even at intermediate calls. -/
namespace DFA.Physical
noncomputable section
open Schedule
abbrev Tape (X : Type) := List (Option X)

variable {X G : Type} [Group G] (s : MulAut G) (a : X → G)

def slot (a : X → G) : Option X → G
  | none => 1
  | some x => a x

def run (s : MulAut G) (a : X → G) : Tape X → G
  | [] => 1
  | x::w => slot a x * s (run s a w)

lemma join (u w : Tape X) :
    run s a (u++w) = run s a u * (s^u.length) (run s a w) := by
  induction u with
  | nil => simp [run]
  | cons x u ih =>
    simp only [List.cons_append,run,ih,map_mul,List.length_cons,pow_succ',
      MulAut.mul_apply,mul_assoc]

def rest (n : ℕ) : Tape X := List.replicate n none

lemma rest_length (n : ℕ) : (rest (X:=X) n).length=n := List.length_replicate

lemma silent (n : ℕ) : run s a (rest n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change run s a (none::rest n) = 1
    rw [run,slot,ih,map_one,one_mul]

def padTo (n : ℕ) (u : Tape X) : Tape X := u++rest (n-u.length)

lemma pad_length {n : ℕ} {u : Tape X} (fit : u.length≤n) : (padTo n u).length=n := by
  rw [padTo,List.length_append,rest_length,Nat.add_sub_of_le fit]

lemma padded (n : ℕ) (u : Tape X) : run s a (padTo n u) = run s a u := by
  rw [padTo,join,silent,map_one,mul_one]

def copies (w : ℕ → Tape X) : ℕ → Tape X
  | 0 => []
  | i+1 => copies w i ++ w i

variable {w : ℕ → Tape X} {m : ℕ}
lemma copies_length (length : ∀ i, (w i).length=m) (n : ℕ) :
    (copies w n).length=m*n := by
  induction n with
  | zero => rw [copies,List.length_nil,Nat.mul_zero]
  | succ n ih => rw [copies,List.length_append,ih,length,Nat.mul_succ]

theorem repeat_run (length : ∀ i, (w i).length=m) (n : ℕ) :
    run s a (copies w n) = timed (s^m) (fun i => run s a (w i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,join,ih,copies_length length,timed,pow_mul]

end
end DFA.Physical

/-! Inclusive squares. We allow zero as a root. A single power
on the final polynomial will take care of the prime powers. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {p x y : ℕ}

def squares (p : ℕ) := (range (p/2+1)).image (fun x => x^2%p)
def nonsquares (p : ℕ) := range p \ squares p

lemma square_distinct (prime : p.Prime)
    (xy : x<y) (small : y≤p/2) : ¬ x^2 ≡ y^2 [MOD p] := by
  intro eq
  have h := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left xy.le 2)).mp eq
  rw [Nat.sq_sub_sq,prime.dvd_mul] at h
  rcases h with h|h
  · have := Nat.le_of_dvd (by omega : 0 < y+x) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y-x) h
    omega

lemma squares_card (prime : p.Prime) (odd : 2<p) : 2*(squares p).card=p+1 := by
  have o := prime.eq_two_or_odd
  rw [squares,card_image_of_injOn,card_range]
  · omega
  intro x hx y hy e
  have left := mem_range.mp hx
  have right := mem_range.mp hy
  rcases lt_trichotomy x y with h|h|h
  · exact (square_distinct prime h (by omega) e).elim
  · exact h
  · exact (square_distinct prime h (by omega) e.symm).elim

lemma nonsquares_card (prime : p.Prime) (odd : 2<p) : 2*(nonsquares p).card+1=p := by
  have all : squares p ⊆ range p := by
    rintro _ h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ prime.pos)
  rw [nonsquares,card_sdiff all,card_range]
  have := squares_card prime odd
  omega

lemma in_squares (p x : ℕ) (pos : 0<p) : x^2%p∈squares p := by
  let y := x%p
  have eq : y^2 ≡ x^2 [MOD p] := (Nat.mod_modEq _ _).pow 2
  have hy : y<p := Nat.mod_lt _ pos
  by_cases small : y≤p/2
  · exact mem_image.mpr ⟨y,mem_range.mpr (by omega),eq⟩
  have l : p-y≤p/2 := by omega
  have e : (p-y)^2 ≡ y^2 [MOD p] := by
    apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : p-y≤y) 2)).mpr
    rw [Nat.sq_sub_sq,Nat.add_sub_of_le hy.le]
    exact dvd_mul_right _ _
  exact mem_image.mpr ⟨p-y,mem_range.mpr (by omega),e.trans eq⟩

end
end DFA.Splitting

/-! Heavy prime divisors have small product. Count the incidences
multiplicatively, avoiding logarithms and rounding. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r p h : ℕ} {H : Finset ℕ}

structure Periods (r : ℕ) (H : Finset ℕ) : Prop where
  nonempty : H.Nonempty
  pos : ∀ h∈H, 0<h
  le : ∀ h∈H, h≤2^r
  rough : ∀ h∈H, Phases.Rough (64*(r+1)) h

def fans (H : Finset ℕ) (p : ℕ) := H.filter fun h => p∈h.primeFactors

def popular (H : Finset ℕ) :=
  (H.biUnion Nat.primeFactors).filter fun p => H.card≤8*(fans H p).card

def common (H : Finset ℕ) := ∏ p∈popular H, p
def rare (H : Finset ℕ) (h : ℕ) := h.primeFactors \ popular H

lemma popular_prime (hp : p∈popular H) : p.Prime := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  exact Nat.prime_of_mem_primeFactors h

lemma common_pos (H : Finset ℕ) : 0<common H := prod_pos fun _ hp => (popular_prime hp).pos

lemma common_mem (hp : p∈popular H) : p ∣ common H := dvd_prod_of_mem (fun x => x) hp

lemma rare_coprime (hp : p∈rare H h) : p.Coprime (common H) := by
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes pr (popular_prime hq)).mpr (fun e => (mem_sdiff.mp hp).2 (e ▸ hq))

lemma partial_product {U : Finset ℕ} (pos : 0<h) (sub : U⊆h.primeFactors) :
    (∏ p∈U, p) ≤ h :=
  Nat.le_of_dvd pos (dvd_trans (prod_dvd_prod_of_subset U _ (fun p => p) sub)
    (Nat.prod_primeFactors_dvd _))

lemma upper_rare (env : Periods r H) (hh : h∈H) : (rare H h).card≤r := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    _ = ∏ _p∈rare H h, 2 := (prod_const _).symm
    _ ≤ ∏ p∈rare H h, p := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp =>
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le
    _ ≤ h := partial_product (env.pos h hh) sdiff_subset
    _ ≤ _ := env.le h hh

lemma incidence (H : Finset ℕ) :
    (∏ p∈popular H, p^(fans H p).card) =
    ∏ h∈H, ∏ p∈(popular H).filter (fun p => p∈h.primeFactors), p := by
  have e (p) : p^(fans H p).card = ∏ h∈H, if p∈h.primeFactors then p else 1 := by
    rw [← prod_filter (fun h : ℕ => p∈h.primeFactors) (fun _ => p),prod_const]
    rfl
  simp only [e,prod_filter]
  rw [prod_comm]

theorem common_bound (env : Periods r H) : common H ≤ (2^r)^8 := by
  have fact : (∏ p∈popular H, p^(fans H p).card) ≤ (2^r)^H.card := by
    rw [incidence,← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro h hh
    exact (partial_product (env.pos h hh) (fun _ hp => (mem_filter.mp hp).2)).trans (env.le h hh)
  have bound : (common H)^H.card ≤ ((2^r)^8)^H.card := by
    rw [common,← prod_pow,← pow_mul,mul_comm 8,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left fact 8)
    rw [← prod_pow]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [← pow_mul,mul_comm _ 8]
    exact Nat.pow_le_pow_right (popular_prime hp).pos (mem_filter.mp hp).2
  exact le_of_not_gt (fun h => not_lt_of_ge bound (Nat.pow_lt_pow_left h env.nonempty.card_pos.ne'))

end
end DFA.Splitting

/-! Find roots only at primes. A common power makes these roots
work at the whole period, including all repeated prime divisors. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset Control
variable {h r z e j : ℕ} {H : Finset ℕ}

lemma full_divisor (hp : 0<h) (zp : 0<z) (l : ∀ p∈h.primeFactors, h≤p^e)
    (roots : ∀ p∈h.primeFactors, p ∣ z) : h ∣ z^e := by
  apply (Nat.factorization_le_iff_dvd hp.ne' (pow_pos zp e).ne').mp
  intro p
  by_cases yes : p∈h.primeFactors
  · have d := pow_dvd_pow_of_dvd (roots _ yes) e
    exact (Nat.factorization_le_of_le_pow (l _ yes)).trans
      (((Nat.prime_of_mem_primeFactors yes).pow_dvd_iff_le_factorization
        (pow_pos zp e).ne').mp d)
  have eq : h.factorization p=0 := by
    rw [Nat.factorization_eq_zero_iff]
    rw [Nat.mem_primeFactors] at yes
    tauto
  rw [eq]
  exact Nat.zero_le _

lemma tick_power (env : Periods r H) (mem : h∈H) (rangeJ : 2^j≤16*r) (pos : 0<j)
    {p : ℕ} (fact : p∈h.primeFactors) : h≤p^(r/j+1) := by
  have big : 64*(r+1)<p := by
    by_contra! le
    exact env.rough _ mem _ le (Nat.prime_of_mem_primeFactors fact)
      (Nat.dvd_of_mem_primeFactors fact)
  have hi := Nat.lt_mul_div_succ r pos
  exact (env.le _ mem).trans ((Nat.pow_le_pow_right (by decide) hi.le).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega : 2^j≤p) _))

def Modular (f : ℕ → ℕ) :=
  ∀ {p x y : ℕ}, x ≡ y [MOD p] → f x ≡ f y [MOD p]

lemma combine_roots {f : ℕ → ℕ} (periodic : Modular f) (hh : 0<h)
    (has : ∀ p∈h.primeFactors, ∃ x, p ∣ f x) : ∃ i<h, ∀ p∈h.primeFactors, p ∣ f i := by
  choose! a ha using has
  have diff : Set.Pairwise (↑h.primeFactors) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq e => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr e
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a id h.primeFactors
    (fun _ hp => (Nat.pos_of_mem_primeFactors hp).ne') diff
  refine ⟨x%h,Nat.mod_lt _ hh,?_⟩
  intro p hp
  have line := Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors hp) (Nat.mod_modEq x h)
  exact ((periodic (line.trans (hx p hp))).dvd_iff dvd_rfl).mpr (ha p hp)

theorem recur_power {f : ℕ → ℕ} (periodic : Modular f) (pos : ∀ i, 0<f i) (hh : 0<h)
    (large : ∀ p∈h.primeFactors, h≤p^e)
    (has : ∀ p∈h.primeFactors, ∃ x, p ∣ f x) : Recurs (fun i => f i^e) h := by
  obtain ⟨i,hi,all⟩ := combine_roots periodic hh has
  refine ⟨fun x => ?_,i,hi,full_divisor hh (pos i) large all⟩
  have l : h+x ≡ x [MOD h] := by rw [Nat.ModEq,Nat.add_mod_left]
  exact (periodic l).pow e

end
end DFA.Splitting

/-! A bound on a finite interval by recording a block number and
residues. For two distinct primes the block length is their product. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {I : Type} {N p q D x y : ℕ} {s : Finset ℕ}

lemma block_count (m : ℕ) (small : s⊆range N) (t : Finset I) (f : ℕ → I)
    (in_t : ∀ x∈s, f x∈t) (inj : ∀ x y, f x=f y → x ≡ y [MOD m]) :
    m*s.card ≤ (N+m)*t.card := by
  have card : s.card ≤ ((range (N/m+1)) ×ˢ t).card := by
    apply card_le_card_of_injOn (fun z => (z/m,f z))
    · intro x hx
      refine mem_product.mpr ⟨mem_range.mpr ?_,in_t _ hx⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (small hx)).le)
    intro x _ y _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    have c : x % m=y % m := inj x y b
    calc
      x = x%m + m*(x/m) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [a,c,Nat.mod_add_div]
  rw [card_product,card_range] at card
  apply (Nat.mul_le_mul_left m card).trans
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

def affine (D z : ℕ) := 1+D*z
def failAt (D p z : ℕ) := affine D z % p ∉ squares p

lemma affine_injective (cop : p.Coprime D) (x y : ℕ)
    (e : affine D x%p=affine D y%p) : x ≡ y [MOD p] :=
  Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) e)

lemma square_blocks (cop : p.Coprime D) (N : ℕ) :
    p*((range N).filter (fun z => ¬failAt D p z)).card ≤ (N+p)*(squares p).card := by
  apply block_count p (filter_subset _ _) (squares p) (fun z => affine D z%p)
  · intro z hz
    exact not_not.mp (mem_filter.mp hz).2
  exact affine_injective cop

lemma pair_blocks (pd : p.Coprime D) (qd : q.Coprime D) (pq : p.Coprime q)
    (pp : 0<p) (qp : 0<q) (N : ℕ) :
    p*q*((range N).filter (fun z => failAt D p z ∧ failAt D q z)).card ≤
      (N+p*q)*((nonsquares p).card*(nonsquares q).card) := by
  rw [← card_product]
  apply block_count (p*q) (filter_subset _ _) _ fun z => (affine D z%p,affine D z%q)
  · intro z hz
    obtain ⟨_,a,b⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp),a⟩,
      mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ qp),b⟩⟩
  intro x y e
  exact (Nat.modEq_and_modEq_iff_modEq_mul pq).mp
    ⟨affine_injective pd x y (Prod.mk.inj e).1,affine_injective qd x y (Prod.mk.inj e).2⟩

end
end DFA.Splitting

/-! Exact bounds despite sampling a common finite interval. In the
pair bound the missing zero residue pays for the incomplete block. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {p q D R : ℕ}

lemma single_count (prime : p.Prime) (odd : 2<p) (cop : p.Coprime D) (le : p≤R) :
    p*R^4 ≤ 2*p*((range (R^4)).filter (failAt D p)).card + 2*R^4 := by
  let N := R^4
  let S := range N
  have c : (S.filter (failAt D p)).card+(S.filter (fun z => ¬failAt D p z)).card=N := by
    rw [filter_card_add_filter_neg_card_eq_card,card_range]
  have big : p^2+p≤N := by
    apply le_trans _ (Nat.pow_le_pow_left le 4)
    nlinarith [Nat.pow_le_pow_right prime.pos (by decide : 3≤4),
      Nat.mul_le_mul_right (p*p) odd.le]
  change p*N ≤ 2*p*(S.filter (failAt D p)).card + 2*N
  have upper := square_blocks cop N
  unfold S at *
  nlinarith only [big,upper,congrArg (fun x => p*x) c,
    congrArg (fun x => (N+p)*x) (squares_card prime odd)]

lemma pair_count (ph : p.Prime) (qh : q.Prime) (po : 2<p) (qo : 2<q)
    (pd : p.Coprime D) (qd : q.Coprime D) (ne : p≠q) (pl : p≤R) (ql : q≤R) :
    4*((range (R^4)).filter (fun z => failAt D p z ∧ failAt D q z)).card ≤ R^4 := by
  let N := R^4
  have big : p*p*q ≤ N := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul pl pl) ql).trans
    rw [← pow_two,← pow_succ]
    exact Nat.pow_le_pow_right (ph.pos.trans_le pl) (by decide : 3≤4)
  have bound := pair_blocks pd qd ((Nat.coprime_primes ph qh).mpr ne) ph.pos qh.pos N
  have e := nonsquares_card ph po
  have f := nonsquares_card qh qo
  have b : (N+p*q)*(2*(nonsquares p).card)≤N*p := by
    nlinarith only [big,congrArg (fun x => (N+p*q)*x) e, Nat.zero_le (p*q)]
  apply le_of_mul_le_mul_left _ (Nat.mul_pos ph.pos qh.pos)
  have d := Nat.mul_le_mul b (show 2*(nonsquares q).card≤q by omega)
  unfold N at *
  nlinarith only [bound,d]

end
end DFA.Splitting

/-! Bounds for one draw. No divisibility assumption on the
length of the sampling interval is needed. -/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {R p q D : ℕ}

def die (R : ℕ) (pos : 0<R) := Law.uniform (range (R^4)) (nonempty_range_iff.mpr (by positivity))

lemma die_ok (pos : 0<R) {z : ℕ} (h : (die R pos).ok z) : z<R^4 := mem_range.mp h

lemma die_event (pos : 0<R) (P : ℕ → Prop) [DecidablePred P] :
    (die R pos).avg (fun z => bit (P z)) = ((range (R^4)).filter P).card / (R^4:ℚ) := by
  change (∑ z ∈ range (R^4), bit (P z)) / ((range (R^4)).card:ℚ) = _
  rw [sum_bits,card_range,Nat.cast_pow]

lemma single_fail (pos : 0<R) (ph : p.Prime) (po : 2<p) (pd : p.Coprime D) (pl : p≤R) :
    (1-2/(p:ℚ))/2 ≤ (die R pos).avg (fun z => bit (failAt D p z)) := by
  have c : (p:ℚ)*R^4 ≤ 2*p*((range (R^4)).filter (failAt D p)).card+2*R^4 := by
    exact_mod_cast single_count ph po pd pl
  rw [die_event]
  have pp : 0<(p:ℚ) := by exact_mod_cast ph.pos
  rw [le_div_iff₀ (by positivity)]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma pair_fail (pos : 0<R) (ph : p.Prime) (qh : q.Prime) (po : 2<p) (qo : 2<q)
    (pd : p.Coprime D) (qd : q.Coprime D) (ne : p≠q) (pl : p≤R) (ql : q≤R) :
    (die R pos).avg (fun z => bit (failAt D p z ∧ failAt D q z)) ≤ 1/4 := by
  rw [die_event]
  have c : 4*(((range (R^4)).filter (fun z => failAt D p z ∧ failAt D q z)).card:ℚ) ≤ R^4 := by
    exact_mod_cast pair_count ph qh po qo pd qd ne pl ql
  rw [div_le_div_iff₀ (by positivity) (by decide : (0:ℚ)<4)]
  simpa only [one_mul,mul_one,mul_comm] using c

end
end DFA.Splitting

/-! A finite list of independent draws. Use only the identity
for the probability of repeated success of one fixed test. -/
namespace DFA.Splitting
noncomputable section
open Classical
variable {X : Type} {L : Law X} {w : List X} {j : ℕ}

def draws (L : Law X) : ℕ → Law (List X)
  | 0 => .point []
  | j+1 => L.bind fun x => (draws L j).map (x :: ·)

lemma draws_ok (h : (draws L j).ok w) : w.length=j ∧ ∀ x∈w, L.ok x := by
  induction j generalizing w with
  | zero =>
    have e : w=[] := h
    simp [e]
  | succ j ih =>
    obtain ⟨x,hx,v,hv,rfl⟩ := h
    obtain ⟨l,m⟩ := ih hv
    exact ⟨by simp [l],by simpa using And.intro hx m⟩

lemma many_draws (L : Law X) (P : X → Prop) (j : ℕ) :
    (draws L j).avg (fun w => bit (∀ z∈w, P z)) = (L.avg fun z => bit (P z))^j := by
  induction j with
  | zero =>
    change bit (∀ z∈([] : List X), P z) = _
    simp [bit]
  | succ j ih =>
    rw [pow_succ,← ih,← L.scale]
    change L.avg (fun x => (draws L j).avg (fun w => bit (∀ z∈x::w, P z)))=_
    apply L.congr
    intro x _
    by_cases h : P x
    · simp [h]
    simp [h,Law.fixed]

lemma bernoulli (x : ℚ) (le : x≤1) (n : ℕ) :
    1-n*x ≤ (1-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr le))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) (sq_nonneg x)]

end
end DFA.Splitting
