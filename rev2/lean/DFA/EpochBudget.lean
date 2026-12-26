import DFA.OuterDays

/-!
# Time bounds in whole epochs

All divisions below are natural-number divisions. Two spare epochs
per transitive reduction account for the last small-index subgroup
and the possible rounding in the primitive quotient.
-/
namespace DFA.Revision
noncomputable section
open Descent DiameterProof
variable {r t n m s i d a b : ℕ}

def days (t n : ℕ) := 1+128*Nat.log 2 n/t
def steps (t n : ℕ) := 1+64*Nat.log 2 n/t
def outerBits (n : ℕ) := 2*bits n

lemma days_mono (le : m≤n) : days t m≤days t n :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.log_mono_right le))) _

lemma cover_scale (p : 0<t) (lo : t≤s) :
    ∃ i, s+1≤level t i ∧ level t i ≤ 2*s := by
  let i := Nat.log 2 (s/t)
  have f := bits_up (s/t)
  have a : s<t*2^(i+1) := by
    have h := Nat.lt_mul_div_succ s p
    exact h.trans_le (Nat.mul_le_mul_left _ f)
  have b : t*2^i ≤ s :=
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.div_pos lo p).ne')).trans
      (Nat.mul_div_le _ _)
  refine ⟨i+1,a,?_⟩
  rw [level,pow_succ,← mul_assoc,mul_comm 2 s]
  exact Nat.mul_le_mul_right _ b

lemma order_room (n : ℕ) : 2*(bits n*n)≤2^outerBits n := by
  have le : bits n≤2^Nat.log 2 n := Nat.lt_two_pow_self
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul le (bits_up n).le)).trans
  rw [← pow_add,← pow_succ',outerBits,bits]
  exact le_of_eq (by congr 1; omega)

lemma log_small (lo : 128≤s) (lim : m≤128*(s+1)) : 4*Nat.log 2 m≤s := by
  have aux (v : ℕ) (h : 32≤v) : 512*(v+1)≤2^v := by
    induction v,h using Nat.le_induction with
    | base => decide
    | succ v h ih => rw [pow_succ]; omega
  have up : m≤2^(s/4) :=
    lim.trans ((show 128*(s+1) ≤ 512*(s/4+1) by omega).trans (aux _ (by omega)))
  have := log_cap up
  omega

lemma allowance (lo : 128≤t) (big : 2*t≤Nat.log 2 n) (small : m≤128*bits n)
    (lev : level t i≤2*Nat.log 2 n) :
    m<n ∧ days t m+(1+2*(outerBits n/t)+2^i)+1≤steps t n := by
  have sl := log_small (by omega : 128≤Nat.log 2 n) small
  constructor
  · by_contra! z
    have h := Nat.log_mono_right (b:=2) z
    omega
  unfold days steps outerBits bits
  rw [show 1+128*Nat.log 2 m/t+(1+2*((2*(Nat.log 2 n+1))/t)+2^i)+1 =
    1+(128*Nat.log 2 m/t+(1+2*((2*(Nat.log 2 n+1))/t)+2^i)+1) by omega]
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by omega : 0<t)).mpr
  have a := Nat.div_mul_le_self (128*Nat.log 2 m) t
  have b := Nat.div_mul_le_self (2*(Nat.log 2 n+1)) t
  unfold level at lev
  linarith only [lo,big,sl,lev,a,b]

lemma split_days (p : 0<t) (dpos : 0<d) (apos : 0<a) (hit : 2^t≤d) (le : m≤d)
    (size : a*d=n) :
    a<n ∧ 1+(steps t m+days t a) ≤ days t n := by
  have h : t ≤ Nat.log 2 d := (Nat.pow_le_iff_le_log (by decide : 1<2) dpos.ne').mp hit
  have top := Nat.log_mono_right (b:=2) le
  have l := (log_product apos dpos).trans_eq (congrArg (Nat.log 2) size)
  constructor
  · by_contra! z
    have := Nat.log_mono_right (b:=2) z
    omega
  unfold days steps
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le p).mpr
  have x := Nat.div_mul_le_self (64*Nat.log 2 m) t
  have y := Nat.div_mul_le_self (128*Nat.log 2 a) t
  linarith only [x,y,h,top,l,p]

end
end DFA.Revision
