import DFA.Transfer
import DFA.Search

/-!
# All-length inversion, the fourth power, and balanced witnesses
-/

/-!
All-lengths inversion, using only integer arithmetic. The permutation input
below is an explicit hypothesis. A bound only at powers of two suffices.
-/
namespace DFA
open Classical

def PermutationInput : Prop :=
  ∃ a d r₀ : ℕ, ∀ r ≥ r₀, hS (2^r) ≤ 2^(a*(r+1)^d)

def SuperPolylog (f : ℕ → ℕ) :=
  ∀ p M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 1)^p < f n

namespace Inverse

lemma two_le {r : ℕ} (hr : 1 ≤ r) : 2 ≤ 2^r := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr

lemma overhead_exp (r : ℕ) : overhead (2^r) ≤ 2^(546*(r+1)^2) := by
  rw [overhead,Nat.clog_pow _ _ (by decide),← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

lemma dyadic (h : PermutationInput) :
    ∃ c d b : ℕ, 0 < c ∧ 0 < d ∧
      ∀ r ≥ b, hT (2^r) ≤ 2^(c*(r+1)^d) := by
  obtain ⟨a,e,r₀,law⟩ := h
  refine ⟨546+a,2+e,r₀+1,by omega,by omega,?_⟩
  intro r hr
  have x : 2 ≤ 2^r := two_le (by omega)
  have first : hT (2^r) ≤ overhead (2^r) * hS (2^r) := (shortest_transfer x).2
  apply (first.trans (Nat.mul_le_mul (overhead_exp r) (law r (by omega)))).trans
  rw [← pow_add,add_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Divide r into d+1 equal blocks. On each block the exponential
    exceeds its length, with one factor left over for the coefficient. -/
lemma beyond (c d : ℕ) : ∃ b : ℕ, ∀ r ≥ b, c * (r+1)^d ≤ 2^r := by
  refine ⟨(c*(d+1)^d)*(d+1),?_⟩
  intro r hr
  let s := r/(d+1)
  have large : c*(d+1)^d ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  have lo : (d+1)*s ≤ r := Nat.mul_div_le r (d+1)
  have hi : r+1 ≤ (d+1)*(s+1) := Nat.lt_mul_div_succ r (by omega)
  calc
    _ ≤ c * ((d+1)*(s+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi d)
    _ = (c*(d+1)^d)*(s+1)^d := by rw [mul_pow,mul_assoc]
    _ ≤ (s+1)*(s+1)^d := Nat.mul_le_mul_right _ (by omega)
    _ = (s+1)^(d+1) := (pow_succ' _ _).symm
    _ ≤ (2^s)^(d+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ ≤ 2^r := by
      rw [← pow_mul,Nat.mul_comm s]
      exact Nat.pow_le_pow_right (by decide) lo

lemma locate {c d n b : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hn : 2^(c*(b+1)^d) ≤ n) :
    ∃ r ≥ b, 2^(c*(r+1)^d) ≤ n ∧ Nat.log 2 n + 1 ≤ c*(r+2)^d := by
  have huge : n < 2^(c*(n+1)^d) := by
    have a : n ≤ (n+1)^d := (Nat.le_succ _).trans (Nat.le_self_pow hd.ne' _)
    exact lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (a.trans (Nat.le_mul_of_pos_left _ hc)))
  have existsAbove : ∃ i : ℕ, n < 2^(c*(i+1)^d) := ⟨n,huge⟩
  have above := Nat.find_spec existsAbove
  have low : b < Nat.find existsAbove := by
    by_contra! le
    have le' := Nat.pow_le_pow_left (Nat.succ_le_succ le) d
    exact (not_le.mpr above)
      ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c le')).trans hn)
  obtain ⟨r,h⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find existsAbove ≠ 0 by omega)
  have rlt : r < Nat.find existsAbove := by omega
  have hl := le_of_not_gt (Nat.find_min existsAbove rlt)
  have nz : n ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hn).ne'
  rw [h] at above
  exact ⟨r,by omega,hl,Nat.log_lt_of_lt_pow nz above⟩

end Inverse

/-- Growth beyond every fixed power of the logarithm, for all large lengths. -/
theorem lower_bound_of_permutation_input (h : PermutationInput) :
    SuperPolylog separationNumber := by
  obtain ⟨c,d,b,hc,hd,dyad⟩ := Inverse.dyadic h
  intro p M
  obtain ⟨b',eventual⟩ := Inverse.beyond (M*(c*2^d)^p) (d*p)
  refine ⟨2^(c*(max b b'+1)^d),?_⟩
  intro n hn
  obtain ⟨r,lo,ge,le⟩ := Inverse.locate hc hd hn
  have big : 2^r < separationNumber n :=
    separation_threshold.mpr ((dyad r ((le_max_left b b').trans lo)).trans ge)
  have log : Nat.log 2 n + 1 ≤ (c*2^d)*(r+1)^d := by
    rw [mul_assoc,← mul_pow]
    exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  apply lt_of_le_of_lt _ big
  apply (Nat.mul_le_mul_left M (Nat.pow_le_pow_left log p)).trans
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact eventual _ ((le_max_right b b').trans lo)

end DFA

/-! Quantitative, dyadic formulation of the permutation estimate.
    The implication below needs no analytic logarithms or rounding limits. -/
namespace DFA
open Classical

def scale (e r : ℕ) := (r+1)^e * (Nat.log 2 (r+1) + 1)

def SharpInput (e : ℕ) :=
  ∃ a b : ℕ, ∀ r ≥ b, hS (2^r) ≤ 2^(a*scale e r)

def SharpConclusion (e : ℕ) :=
  ∃ c N : ℕ, ∀ n ≥ N, Nat.log 2 n <
    c * (Nat.log 2 (separationNumber n))^e * (Nat.log 2 (Nat.log 2 n) + 1)

lemma SharpInput.qualitative {e : ℕ} (h : SharpInput e) : PermutationInput := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a*2,e+1,b,?_⟩
  intro r hr
  apply (h r hr).trans
  apply Nat.pow_le_pow_right (by decide)
  have sm : Nat.log 2 (r+1)+1 ≤ 2*(r+1) := by
    have := Nat.log_le_self 2 (r+1)
    omega
  unfold scale
  apply (Nat.mul_le_mul_left a (Nat.mul_le_mul_left _ sm)).trans
  exact le_of_eq (by ring)

lemma SharpInput.dyadic {e : ℕ} (h : SharpInput e) (he : 2 ≤ e) :
    ∃ c b : ℕ, 1 ≤ c ∧ 1 ≤ b ∧ ∀ r ≥ b, hT (2^r) ≤ 2^(c*scale e r) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨546+a,b+1,by omega,by omega,?_⟩
  intro r hr
  have z : 2 ≤ 2^r := Inverse.two_le (by omega)
  have first : hT (2^r) ≤ overhead (2^r) * hS (2^r) := (shortest_transfer z).2
  apply (first.trans (Nat.mul_le_mul (Inverse.overhead_exp r) (h r (by omega)))).trans
  rw [← pow_add,add_mul]
  have small : (r+1)^2 ≤ scale e r := by
    apply (Nat.pow_le_pow_right (by omega : 0 < r+1) he).trans
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add (Nat.mul_le_mul_left _ small) le_rfl)

/-- Equivalent to a stretched exponential lower bound after taking a
    root of degree e. All logs here are floors to base two. -/
theorem sharp_inverse {e : ℕ} (he : 2 ≤ e) (h : SharpInput e) : SharpConclusion e := by
  obtain ⟨c,b,hc,hb,law⟩ := h.dyadic he
  refine ⟨c*3^e,2^(c*scale e b),?_⟩
  intro n hn
  have pn : n ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hn).ne'
  let s := separationNumber n
  let j := Nat.log 2 s
  let L := Nat.log 2 n
  have g : 2^b < s := separation_threshold.mpr ((law b le_rfl).trans hn)
  have pj : 0 < s := Nat.zero_lt_of_lt g
  have bj : b ≤ j := (Nat.pow_le_iff_le_log (by decide : 1 < 2) pj.ne').mp g.le
  have large : s < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have no : n < hT (2^(j+1)) := by
    by_contra! le
    exact (not_le.mpr (separation_threshold.mpr le)) large.le
  have log : L < c*scale e (j+1) :=
    Nat.log_lt_of_lt_pow pn (no.trans_le (law _ (by omega)))
  change L < c*3^e * j^e * (Nat.log 2 L+1)
  have mag : j+1+1 ≤ 3*j := by omega
  have f : c*3^e * j^e = c*(3*j)^e := by ring
  rw [f]
  by_cases key : j+1+1 ≤ L
  · apply log.trans_le
    rw [scale,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mag _))
      (Nat.succ_le_succ (Nat.log_mono_right key))
  · apply lt_of_lt_of_le (show L < 3*j by omega)
    apply (Nat.le_self_pow (show e ≠ 0 by omega) (3*j)).trans
    exact (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Doubling gives balance unconditionally, even for a shortest
    transformation identity whose letter counts may be different. -/
theorem balanced (k : ℕ) :
    ∃ u v : Word, u ≠ v ∧ u.length = 2*hT k ∧ v.length = 2*hT k ∧
      (∀ a : Bool, u.count a = v.count a) ∧ TransformationLaw k u v := by
  obtain ⟨u,v,d,a,b,p⟩ := shortest_transformation k
  refine ⟨u++v,v++u,?_,by simp [a,b,two_mul],by simp [a,b,two_mul],?_,?_⟩
  · exact fun eq => d (List.append_inj_left eq (a.trans b.symm))
  · intro x
    simp only [List.count_append,Nat.add_comm]
  · intro E fe he t x
    rw [run_append,run_append,p E he t x,p E he t]

end DFA

/-! Direct witness statement for every sufficiently large length.
The two binary words also have identical letter counts. -/
namespace DFA

def BalancedHard (k n : ℕ) :=
  ∃ u v : Word, u≠v ∧ u.length=n ∧ v.length=n ∧
    (∀ b : Bool, u.count b=v.count b) ∧ TransformationLaw k u v

theorem balanced_half {k n : ℕ} (short : k < separationNumber (n/2)) :
    BalancedHard k n := by
  have size := separation_threshold.mp short
  obtain ⟨u,v,ne,lu,lv,same,law⟩ := balanced k
  let z := List.replicate (n-2*hT k) false
  refine ⟨u++z,v++z,fun h => ne (List.append_cancel_right h),?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,lu]; omega
  · rw [List.length_append,List.length_replicate,lv]; omega
  · intro b
    rw [List.count_append,List.count_append,same b]
  intro E _ le t x
  rw [run_append,run_append,law E le t x]

lemma half_log {n : ℕ} (pos : 0<n) :
    Nat.log 2 n+1 ≤ 2*(Nat.log 2 (n/2)+1) := by
  have small := Nat.lt_pow_succ_log_self (by decide : 1<2) (n/2)
  have h : n<2^(Nat.log 2 (n/2)+1+1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow pos.ne' h
  omega

lemma balanced_of_growth (h : SuperPolylog separationNumber) (p M : ℕ) :
    ∃ N, ∀ n≥N, BalancedHard (M*(Nat.log 2 n+1)^p) n := by
  obtain ⟨B,large⟩ := h p (M*2^p)
  refine ⟨2*B+1,?_⟩
  intro n le
  apply balanced_half
  apply lt_of_le_of_lt _ (large (n/2) (by omega))
  apply (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (half_log (by omega : 0<n)) p)).trans
  rw [mul_pow,← Nat.mul_assoc]

end DFA

/-! One computable choice of a pair at each length, independent of the
target exponent, multiplier, state count or external constants. -/
namespace DFA.Search
variable {k n : ℕ}

/-- Swap the two blocks of a hardest pair at half length, then pad on the right. -/
def pair (n : ℕ) : Word × Word :=
  let p := worst (n/2)
  let z := List.replicate (n%2) false
  (p.1++p.2++z,p.2++p.1++z)

theorem pair_valid (h : 2≤n) :
    (pair n).1≠(pair n).2 ∧ (pair n).1.length=n ∧ (pair n).2.length=n ∧
    ∀ b : Bool, (pair n).1.count b=(pair n).2.count b := by
  obtain ⟨ne,a,b⟩ := worst_valid (by omega : 0<n/2)
  unfold pair
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have e := congrArg (List.take (n/2)) (List.append_cancel_right eq)
    rw [List.take_left' a,List.take_left' b] at e
    exact ne e
  · rw [List.length_append,List.length_append,List.length_replicate,a,b]; omega
  · rw [List.length_append,List.length_append,List.length_replicate,a,b]; omega
  · intro x
    simp only [List.count_append]
    omega

theorem pair_law (h : 2≤n) (small : k<separationNumber (n/2)) :
    TransformationLaw k (pair n).1 (pair n).2 := by
  have law := worst_law (by omega : 0<n/2) small
  intro E _ size t x
  simp only [pair,run_append,law E size]

/-- The true least number of states, computed on this one sequence. -/
def states (n : ℕ) : ℕ := value (pair n)

theorem bounds (h : 2≤n) :
    separationNumber (n/2) ≤ states n ∧ states n ≤ separationNumber n := by
  obtain ⟨ne,a,b,_⟩ := pair_valid h
  refine ⟨?_,price_le ne a b⟩
  by_contra! lt
  exact (lt_irrefl (states n)) ((price_iff ne (a.trans b.symm)).mpr (pair_law h lt))

theorem states_growth (growth : SuperPolylog separationNumber) : SuperPolylog states := by
  intro p M
  obtain ⟨N,large⟩ := growth p (M*2^p)
  refine ⟨2*N+2,?_⟩
  intro n le
  refine lt_of_le_of_lt ?_ ((large (n/2) (by omega)).trans_le (bounds (by omega : 2≤n)).1)
  apply (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (half_log (by omega : 0<n)) p)).trans
  rw [mul_pow,←Nat.mul_assoc]

theorem states_sharp {e : ℕ} (growth : SharpConclusion e) :
    ∃ C N : ℕ, ∀ n≥N, Nat.log 2 n <
        C * (Nat.log 2 (states n))^e * (Nat.log 2 (Nat.log 2 n) + 1) := by
  obtain ⟨c,N,large⟩ := growth
  refine ⟨2*c,2*N+2,?_⟩
  intro n hn
  have atHalf := large (n/2) (by omega)
  have comp := half_log (by omega : 0<n)
  have step : Nat.log 2 n < 2*(c*(Nat.log 2 (separationNumber (n/2)))^e*
      (Nat.log 2 (Nat.log 2 (n/2))+1)) := by omega
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at step
  refine step.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e))
    (Nat.add_le_add_right ?_ 1))
  · exact Nat.log_mono_right (bounds (by omega : 2≤n)).1
  · exact Nat.log_mono_right (Nat.log_mono_right (Nat.div_le_self n 2))

end DFA.Search
