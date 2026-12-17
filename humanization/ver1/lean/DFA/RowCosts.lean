import DFA.NaturalMixed
import DFA.LocalSignals
import DFA.Costs

/-!
# Choosing row parameters with a uniform length bound
-/

/-! Consequences in natural degree. Both physical controls now have
explicit bounds in the degree and period. -/
namespace DFA.Rows
noncomputable section
open Classical Frame Ranking Control Schedule
variable {Y : Type} {h r P m : ℕ}

def naturalIndex (r : ℕ) := 6*mixedPrice r+3

lemma length_congruences (a : ℕ) : 3 ∣ 6*a+3 ∧ Even (6*a+3+1) ∧ a < 6*a+3+1 :=
  ⟨⟨2*a+1,by omega⟩,⟨3*a+2,by omega⟩,by omega⟩

lemma natural_aux (size : 8≤r) (n : ℕ)
    (hs : 3 ∣ n ∧ Even (n+1) ∧ mixedPrice r < n+1) :
    Nonempty (Model (A r) n r (readingPrice r)) := by
  obtain ⟨len,even,large⟩ := hs
  obtain ⟨c,_,last,law⟩ := alternating_mixed size even large
  exact ⟨natural_model size len c last law⟩

theorem complete_model (size : 8≤r) :
    Nonempty (Model (A r) (naturalIndex r) r (readingPrice r)) :=
  natural_aux size _ (length_congruences (mixedPrice r))

def naturalCount (h r : ℕ) :=
  h*(naturalIndex r+1)*needed (readingPrice r) (naturalIndex r+1)
def naturalPrice (h r : ℕ) := minimumRows h (naturalIndex r) r (readingPrice r)

theorem natural_recurring (size : 8≤r) {F : ℕ → ℕ} {N : ℕ}
    {s : MulAut (Space (A r) h)} {v : Space (A r) h}
    (e : s^h = MulAut.conj v) (recurs : Recurs F h)
    (hp : h.Coprime P) (gp : (Fintype.card (A r)).Coprime P)
    (p m : ℕ) (enough : naturalCount h r ≤ N) (W : Space (A r) h) :
    ∃ (a : Space (A r) h) (b : ℕ → Space (A r) h), ∀ U : ℕ → Space (A r) h,
      timed (s^m) (fun i => row s p a (layout F N b) (U i)) P = W := by
  obtain ⟨model⟩ := complete_model size
  exact recurring_layout e recurs (Nat.succ_pos _) model.law model.read hp gp p m enough W

end
end DFA.Rows

/-! Explicit common bounds for both types of node.
Here 2^r bounds all periods and b is the larger input scale. -/
namespace DFA.Bounds
noncomputable section
open Physical Schedule Rows Inverting Sampling
variable {h r b a u v n d e s m i j : ℕ}

lemma Upper.bound (h : Upper b a n) (l : m≤n) : Upper b a m := ⟨l.trans h.out⟩

lemma upper_threshold (x : Upper b u i) (y : Upper b v j) (k : Upper b a m) :
    Upper b (u+v+2*a+4) (threshold i j m) :=
  ((x.mul k.plus).add (k.mul (y.mul k.plus).plus)).mono (by omega)

lemma upper_gaps (x : Upper b 1 h) (y : Upper b 1637 n) (z : Upper b 168 e) :
    Upper b 3446 (minimumGaps h n e) :=
  (x.mul y.plus).mul ((((z.add z).plus).add z).add (z.mul y.plus))

lemma upper_slot (x : Upper b 1 h) (y : Upper b 1637 n) (z : Upper b 2 d) :
    Upper b 1648 (slotPrice h n d) :=
  z.mul (((x.plus.pow 2).times 4).mul y.plus)

lemma upper_merge_price (x : Upper b 1 h) (y : Upper b 1637 n) (z : Upper b 1648 s) :
    Upper b 4932 (mergePrice h n s) := by
  have l := y.plus.mul ((x.mul z).right 4)
  exact ((y.plus.mul (l.add l)).add ((y.pow 2).add (y.times 2))).plus

lemma upper_body (x : Upper b 1 h) (y : Upper b 168 e) (z : Upper b 1648 s) (a : Upper b 2 d) :
    Upper b 1994 (bodyPrice h d e s) := by
  have t := y.mul (((y.mul (z.add a)).times 2).add z)
  exact ((x.mul z).add (x.mul t)).right 4

lemma upper_invert (x : Upper b 1 h) (y : Upper b 1637 n) (z : Upper b 1648 s) (le : h≤2^r) :
    Upper b (4932*r+3277) (invertPrice h n s) := by
  have l := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp le
  have k := (upper_merge_price x y z).pow (Nat.clog 2 h)
  exact ((k.mono (Nat.mul_le_mul_left _ l)).mul ((y.plus.pow 2).add y))

theorem upper_rows (le : h≤2^r) (rle : r≤b) (y : Upper b 1637 n)
    (a : Upper b 2 d) (z : Upper b 168 e) :
    Upper b (20000*(r+1)) (minimumRows h n d e) := by
  have x := Upper.initial (le.trans (Nat.pow_le_pow_right (by decide) rle))
  have slot := upper_slot x y a
  have pad : Upper b 1821 (padPrice h e (slotPrice h n d)) :=
    (x.mul (z.mul slot)).right 4
  have cost := upper_threshold (upper_body x z slot a) pad (upper_invert x y slot le)
  exact (x.mul cost).mono (by omega)

theorem budget_bound (names : u≤2^a) (inv : v≤2^b) :
    budget u v≤2^(2*a+2*b+16) := by
  have x : Upper 0 a u := ⟨by simpa using names⟩
  have y : Upper 0 b v := ⟨by simpa using inv⟩
  have z := (upper_threshold ((x.add x).right 4) (x.right 4) y).mono
    (by omega : _≤2*a+2*b+16)
  simpa only [Nat.zero_add,Nat.mul_one] using z.out

end
end DFA.Bounds

/-! The common prime row count and number of gaps are chosen
from the models and the period scale, before the requested outputs. -/
namespace DFA.Physical
noncomputable section
open Classical Schedule Rows Bounds Splitting
variable {X T : Type} {D : T → Grid X} {r b k : ℕ}

structure Size (D : T → Grid X) (r b : ℕ) : Prop where
  first : r≤b
  small : ∀ t, (D t).h≤2^r
  prime : ∀ t (p : ℕ), p.Prime → p ∣ Fintype.card (D t).G → p≤2^b
  index : ∀ t, Upper b 1637 (D t).n
  count : ∀ t, Upper b 2 (D t).d
  read : ∀ t, Upper b 168 (D t).e

def gapBits (b : ℕ) := 3446*(b+1)
def rowBits (r b : ℕ) := 2*(20000*(r+1)*(b+1))+5

theorem choose_ready (s : Size D r b) :
    ∃ P≤2^rowBits r b, Ready D r (2^gapBits b) P := by
  let M := 20000*(r+1)*(b+1)
  obtain ⟨P,prime,big,le⟩ := large_prime (le_refl (2^M))
  have base : b≤M := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left (b+1) (Nat.mul_pos (Nat.succ_pos 19999) (Nat.succ_pos r)))
  have l : 2^b<P := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) base) big
  have small (t) := (s.small t).trans (Nat.pow_le_pow_right (by decide) s.first)
  refine ⟨P,le,?_⟩
  constructor
  · exact s.small
  · exact fun t => (prime.coprime_iff_not_dvd.mpr fun d => not_le_of_gt l
      ((Nat.le_of_dvd (D t).pos d).trans (small t))).symm
  · exact fun t => (prime.coprime_iff_not_dvd.mpr fun d =>
      not_le_of_gt l (s.prime t _ prime d)).symm
  · exact fun t => (upper_gaps (Upper.initial (small t)) (s.index t) (s.read t)).out
  exact fun t => (upper_rows (s.small t) s.first (s.index t) (s.count t) (s.read t)).out.trans big.le

theorem natural_prime {p : ℕ} (prime : p.Prime)
    (dvd : p ∣ Fintype.card (Ranking.A k)) : p≤k := by
  have h := (alternatingGroup (Fin k)).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at h
  exact prime.dvd_factorial.mp (dvd_trans dvd h)

lemma natural_sizes (lo : k≤2^b) :
    Upper b 1637 (naturalIndex k) ∧ Upper b 2 (k*k) ∧ Upper b 168 (Ranking.readingPrice k) := by
  have u := Upper.initial lo
  exact ⟨((upper_mixed u).times 6).add (Upper.const 3),u.mul u,upper_reading u⟩

end
end DFA.Physical
