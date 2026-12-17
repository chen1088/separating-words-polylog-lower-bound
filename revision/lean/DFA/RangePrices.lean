import DFA.FieldLimit
import DFA.HighMask

/-!
# The price of the high ranks

Each occurrence of a logarithm in a single-group row bound is
accounted for. A fixed power of a logarithm is harmless here,
since the logarithmic divisor is paid against the quadratic budget
for the large orders.
-/
namespace DFA.Revision
noncomputable section
open Classical Verification Sampling Assembly Bounds
variable {r g t k n c j z a b : ℕ}

def logFactor (j : ℕ) := (j+1)^j

lemma log_power (r j : ℕ) : Revision.gain r^j ≤ logFactor j*(r+1) := by
  let n := Nat.log 2 (r+1)
  have one : 0<j+1 := Nat.succ_pos _
  have low : Revision.gain r ≤ (j+1)*(2^(n/(j+1))) :=
    (Nat.lt_mul_div_succ n one).trans_le (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  apply (Nat.pow_le_pow_left low j).trans
  rw [mul_pow,← pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_log_le_self 2 (by omega))
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (Nat.le_succ j)).trans (Nat.div_mul_le_self _ _)

def rowAmount (c j z : ℕ) := c*(z+1)*gain z^j
def rowRate (c j : ℕ) := 2+c*49*98^j*(1+logFactor (2*j+1))
def rowCap (c j r g t : ℕ) := rowRate c j*(r+1+g^2/t)
def work (r g t : ℕ) := r+1+g^2/t

lemma Range.bridge (a : Range r g t) (j : ℕ) :
    g*Revision.gain r^j ≤ (1+logFactor (2*j+1))*work r g t := by
  have kp := log_power r (2*j+1)
  rw [pow_succ,pow_mul',sq (Revision.gain r^j)] at kp
  have h : t*(Revision.gain r^j*Revision.gain r^j) ≤ logFactor (2*j+1)*work r g t := by
    apply (Nat.mul_le_mul_right _ a.gain).trans
    rw [mul_comm]
    exact kp.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  by_cases lt : g≤t*Revision.gain r^j
  · rw [add_mul]
    apply le_add_left
    exact (Nat.mul_le_mul_right _ lt).trans ((mul_assoc _ _ _).le.trans h)
  apply le_trans _ (Nat.le_mul_of_pos_left (work r g t) (show 0<1+logFactor (2*j+1) by omega))
  apply Nat.le_of_mul_le_mul_left _ a.pos
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (le_of_not_ge lt)).trans ((sq _).ge.trans a.scaled)

lemma row_bound (a : Range r g t) (weight : z≤48*g) (c j : ℕ) :
    rowAmount c j z ≤ rowCap c j r g t := by
  have p := a.positive
  have h := a.high
  have l : gain z≤98*Revision.gain r := gain_up (c:=97) (d:=1) (by rw [pow_one]; omega)
  have e : z+1 ≤ 49*g := by omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left c e) (Nat.pow_le_pow_left l j)).trans
  rw [mul_pow,show c*(49*g)*(98^j*Revision.gain r^j)=c*49*98^j*(g*Revision.gain r^j) by ring]
  apply (Nat.mul_le_mul_left _ (a.bridge j)).trans
  unfold rowCap rowRate work
  rw [add_mul 2,← mul_assoc]
  exact Nat.le_add_left _ _

lemma row_low (c j r g t : ℕ) : periodLog r ≤ rowCap c j r g t := by
  unfold rowCap rowRate periodLog
  rw [add_mul]
  have := Nat.zero_le (g^2/t)
  omega

lemma type_low (a : Range r g t) : typeCap r t ≤ groupBits r g := by
  have w : t≤g^2 := a.low.trans (by nlinarith [a.positive])
  have h := gain_le r
  have := a.space
  unfold typeCap groupBits
  omega

lemma group_low (r g : ℕ) : wide r≤groupBits r g := by unfold groupBits wide; omega

lemma cut_low (r g : ℕ) : 2*groupBits r g ≤ Assembly.cut r (8*g) := by
  unfold Assembly.cut groupBits
  rw [mul_pow]
  omega

def listRate := 4161*10258*(1+logFactor 2)*2

lemma list_bound (a : Range r g t) : (groupBits r g+1)*(typeCap r t+1) ≤ listRate*price r g t := by
  have i : groupBits r g+1 ≤ 4161*(r+1+g^2) := by unfold groupBits; omega
  have j : typeCap r t+1 ≤ 10258*Revision.gain r := by
    unfold typeCap
    have := a.gain
    have := gain_pos r
    omega
  have l : r+1+g^2 ≤ 2*(t*work r g t) := by
    have hi : g^2≤t*work r g t := a.scaled
    have e := (show r+1≤work r g t from Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_left _ a.pos)
    omega
  have k : t*Revision.gain r ≤ (1+logFactor 2)*(r+1) := by
    apply (Nat.mul_le_mul_right _ a.gain).trans
    rw [← sq]
    exact (log_power r 2).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  apply (Nat.mul_le_mul (i.trans (Nat.mul_le_mul_left _ l)) j).trans
  rw [show 4161*(2*(t*work r g t))*(10258*Revision.gain r)=4161*10258*2*work r g t*(t*Revision.gain r) by ring]
  apply (Nat.mul_le_mul_left _ k).trans
  exact le_of_eq (by unfold price listRate work; ring)

def compareRate (c j : ℕ) := Reading.factor*(3*(rowRate c j+1)+listRate)

lemma mask_bound (a : Range r g t) (c j : ℕ) :
    Reading.cost (periodLog r) (rowCap c j r g t) (groupBits r g) (typeCap r t) ≤
      compareRate c j*price r g t := by
  apply (Reading.cost_le (row_low c j _ _ _) _ _).trans
  rw [compareRate,mul_assoc,add_mul _ listRate]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add _ (list_bound a)
  have h : periodLog r+1≤3*(r+1) := by unfold periodLog; omega
  have z : rowCap c j r g t+1 ≤ (rowRate c j+1)*work r g t := by
    unfold rowCap work
    rw [Nat.succ_mul]
    have := Nat.zero_le (g^2/t)
    omega
  apply (Nat.mul_le_mul h z).trans
  exact le_of_eq (by unfold price work; ring)

lemma prepare_high (a : Range r g t) : prep r (8*g) ≤ 51200*price r g t := by
  have z := prep_bound (g:=8*g)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2*t≤512*t)).trans a.room)
  apply Nat.le_of_mul_le_mul_left _ a.pos
  apply z.trans
  have e := (show r+1≤work r g t from Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ a.pos)
  have l : r+1+(8*g)^2 ≤ 128*(t*work r g t) := by
    have hi : g^2≤t*work r g t := a.scaled
    rw [mul_pow]
    omega
  apply (Nat.mul_le_mul_left _ l).trans
  exact le_of_eq (by unfold price work; ring)

end
end DFA.Revision
