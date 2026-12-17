import DFA.CubicIndex
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# An alternating quotient of an affine group

Only divisibility of the orders is needed. Use the 3-part of the
general linear group order, or its 5-part in characteristic three.
-/
namespace DFA.DiameterProof.Cubic.Affine
open Finset
variable {q p t n a f : ℕ}

lemma val_dvd [Fact p.Prime] {x y : ℕ} (h : x∣y) (pos : 0<y) :
    padicValNat p x ≤ padicValNat p y :=
  (padicValNat_dvd_iff_le pos.ne').mp (dvd_trans pow_padicValNat_dvd h)

lemma val_size [Fact p.Prime] (pp : 2≤p) (n : ℕ) :
    n/p ≤ padicValNat p n.factorial ∧ padicValNat p n.factorial ≤ n := by
  have h := padicValNat_factorial_mul (p:=p) (n/p)
  rw [padicValNat_mul_div_factorial] at h
  constructor
  · omega
  apply (Nat.le_mul_of_pos_left _ (by omega : 0<p-1)).trans
  rw [sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

lemma square_three (q2 : 2≤q) (nd : ¬3∣q) : 3∣q^2-1 := by
  apply (Nat.modEq_iff_dvd' (by exact Nat.pow_pos (by omega : 0<q))).mp
  apply Nat.ModEq.trans _ ((Nat.mod_modEq q 3).pow 2)
  have ne : q%3≠0 := mt Nat.dvd_of_mod_eq_zero nd
  rcases (by omega : q%3=1 ∨ q%3=2) with h|h <;> rw [h] <;> decide

structure Choice (q p t : ℕ) : Prop where
  prime : p.Prime
  large : 3≤p
  small : p≤5
  odd : Odd p
  shift : 0<t
  other : ¬p∣q
  mod : p ∣ q^t-1
  price : 2^padicValNat p (q^t-1) ≤ q^2

theorem select (qpr : q.Prime) : ∃ p t, Choice q p t := by
  have big := qpr.two_le
  by_cases d : 3∣q
  · have h := (Nat.prime_dvd_prime_iff_eq (by decide) qpr).mp d
    subst q
    refine ⟨5,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    have v : 5^padicValNat 5 (3^4-1) ≤ 3^4-1 :=
      Nat.le_of_dvd (by decide) pow_padicValNat_dvd
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2^2 ≤ 5) _).trans (v.trans (by decide))
  refine ⟨3,2,by decide,by decide,by decide,by decide,by decide,d,square_three big d,?_⟩
  have b : 0<q^2-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) big)
  exact (Nat.pow_le_pow_left (by decide : 2≤3) _).trans
    ((Nat.le_of_dvd b pow_padicValNat_dvd).trans (Nat.sub_le _ _))

lemma shift_dvd (q2 : 2≤q) (h : 0<n) (_u : 0<t) :
    q^n-1 ∣ (q^t)^n-1 := by
  rw [←pow_mul,mul_comm,pow_mul]
  apply (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos (by omega : 0<q)))).mp
  have eq := Nat.modEq_sub (Nat.one_lt_pow h.ne' q2).le
  simpa only [one_pow] using (eq.pow t).symm

lemma increase (c : Choice q p t) (q2 : 2≤q) (h : 0<n) :
    padicValNat p (q^n-1) ≤ padicValNat p (q^t-1) + padicValNat p n := by
  letI : Fact p.Prime := ⟨c.prime⟩
  have big := Nat.one_lt_pow c.shift.ne' q2
  have cop : ¬p∣q^t := fun d => c.other (c.prime.dvd_of_dvd_pow d)
  have k := padicValNat.pow_sub_pow c.odd big c.mod cop h.ne'
  rw [one_pow] at k
  exact (val_dvd (shift_dvd q2 h c.shift)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' big))).trans_eq k

def general (q f : ℕ) := ∏ i : Fin f, (q^f - q^i.val)

lemma step (q f : ℕ) :
    general q (f+1) = (q^(f+1)-1) * (q^f * general q f) := by
  unfold general
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero]
  have e (i : Fin f) : q^(f+1)-q^(i.val+1) = q * (q^f-q^i.val) := by
    rw [pow_succ',pow_succ',Nat.mul_sub_left_distrib]
  simp only [e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

lemma positive (big : 2≤q) (f : ℕ) : 0<general q f := by
  induction f with
  | zero => simp [general]
  | succ f ih =>
    rw [step]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) big))
      (Nat.mul_pos (Nat.pow_pos (by omega)) ih)



lemma log_order (c : Choice q p t) (q2 : 2≤q) (f : ℕ) :
    padicValNat p (general q f) ≤ f*padicValNat p (q^t-1)+padicValNat p f.factorial := by
  letI : Fact p.Prime := ⟨c.prime⟩
  induction f with
  | zero => simp [general]
  | succ f ih =>
    have d : 0<q^(f+1)-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) q2)
    have z : 0<q^f := Nat.pow_pos (by omega)
    have one := increase c q2 (show 0<f+1 by omega)
    have k : ¬ p∣q^f := fun a => c.other (c.prime.dvd_of_dvd_pow a)
    rw [step,padicValNat.mul d.ne' (Nat.mul_pos z (positive q2 f)).ne',
      padicValNat.mul z.ne' (positive q2 f).ne',padicValNat.eq_zero_of_not_dvd k,
      Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.succ_mul]
    change _ ≤ _ + (padicValNat p (f+1) + _)
    omega

theorem section_size (hp : q.Prime) (sz : q^f ≤ n)
    (dv : a.factorial ∣ 2*general q f) :
    a ≤ 16*bits n := by
  obtain ⟨p,t,c⟩ := select hp
  letI : Fact p.Prime := ⟨c.prime⟩
  have s := c.large
  have x := (val_size (p:=p) (by omega) a).1
  have y := val_dvd (p:=p) dv (Nat.mul_pos (by decide) (positive hp.two_le f))
  have z : ¬ p ∣ 2 := fun h => (not_le.mpr s) (Nat.le_of_dvd (by decide) h)
  rw [padicValNat.mul (by decide) (positive hp.two_le f).ne',
    padicValNat.eq_zero_of_not_dvd z,zero_add] at y
  have v := log_order c hp.two_le f
  have w := (val_size (p:=p) (by omega) f).2
  have m : f < bits n := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lt_of_le_of_lt ((Nat.pow_le_pow_left hp.two_le f).trans sz) (bits_up n))
  have lim : f*padicValNat p (q^t-1)<bits n*2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [mul_comm f,pow_mul,pow_mul]
    apply (Nat.pow_le_pow_left c.price f).trans_lt
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (sz.trans_lt (bits_up n)) (by decide)
  have size : a < 5*(a/p+1) := (Nat.lt_mul_div_succ a (by omega : 0<p)).trans_le
    (Nat.mul_le_mul_right _ c.small)
  omega

end DFA.DiameterProof.Cubic.Affine
