import DFA.FiniteBias

/-!
# Squaring the bias and extracting square roots

Polarization over the rationals suffices. We need the reverse
direction as well, to pass from high powers of a uniform
commutator walk to a bound on a single step.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

omit [Group H] [Fintype H] in
lemma Agrees.symm (h : Agrees L M) : Agrees M L := fun f => (h f).symm

omit [Fintype H] in
lemma Agrees.sym (h : Agrees L M) (k : Sym L) : Sym M := by
  intro f
  rw [← h,← h f,k]

lemma Agrees.bias (h : Agrees L M) (k : Bias L b) : Bias M b := by
  intro f
  rw [average,← h]
  simpa only [average] using k f

lemma cross_bound (h : Sym L) (k : Bias L b) (f g : H → ℚ) :
    2*|dot f (diff L g)| ≤ b*(mass f+mass g) := by
  have p := abs_le.mp (k (f+g))
  have n := abs_le.mp (k (f-g))
  rw [mass_add,diff_add,dot_add,dot_comm (f+g) _,dot_comm (f+g) _,dot_add,dot_add,
    dot_comm (diff L f) g,self_adjoint h g f,dot_comm (diff L g) f] at p
  rw [mass_sub,diff_sub,dot_sub,dot_comm (f-g) _,dot_comm (f-g) _,dot_sub,dot_sub,
    dot_comm (diff L f) g,self_adjoint h g f,dot_comm (diff L g) f] at n
  rcases le_total 0 (dot f (diff L g)) with pos|neg
  · rw [abs_of_nonneg pos]; linarith
  rw [abs_of_nonpos neg]; linarith

lemma square_form (h : Sym L) (f : H → ℚ) : dot f (diff (times L L) f)=mass (diff L f) := by
  rw [diff_times,self_adjoint h]
  rfl

lemma square_bias (h : Sym L) (k : Bias L b) (p : 0<b) : Bias (times L L) (b^2) := by
  intro f
  rw [square_form h,abs_of_nonneg (mass_nn _)]
  have e := cross_bound h k (b • f) (diff L f)
  rw [dot_comm,dot_scale,dot_comm,self_adjoint h,mass_scale,← show mass (diff L f)=dot (diff L f) (diff L f) from rfl,
    abs_of_nonneg (mul_nonneg p.le (mass_nn _))] at e
  apply le_of_mul_le_mul_left _ p
  linarith

lemma root_bias (h : Sym L) (k : Bias (times L L) (b^2)) (p : 0<b) : Bias L b := by
  intro f
  have e := young (b • f) (diff L f)
  have m := k f
  rw [square_form h,abs_of_nonneg (mass_nn _)] at m
  rw [dot_comm,dot_scale,dot_comm,abs_mul,abs_of_pos p,mass_scale] at e
  apply le_of_mul_le_mul_left _ p
  linarith

omit [Fintype H] in
lemma power_two (L : Law H) (n : ℕ) :
    Agrees (repeated L (2^(n+1))) (times (repeated L (2^n)) (repeated L (2^n))) := by
  rw [pow_succ,mul_two]
  exact repeated_add L _ _

omit [Fintype H] in
lemma power_one (L : Law H) : Agrees (repeated L 1) L := by
  intro f
  change L.avg (fun x => f (x*1))=L.avg f
  simp only [mul_one]

lemma sym_power (h : Sym L) (n : ℕ) : Sym (repeated L (2^n)) := by
  induction n with
  | zero => exact (power_one L).symm.sym h
  | succ n ih => exact (power_two L n).symm.sym (sym_square ih)

theorem power_bias (h : Sym L) (n : ℕ) (p : 0<b) :
    Bias (repeated L (2^n)) (b^(2^n)) ↔ Bias L b := by
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact ⟨(power_one L).bias,(power_one L).symm.bias⟩
  | succ n ih =>
    rw [← ih,show b^(2^(n+1))=(b^(2^n))^2 by rw [← pow_mul,pow_succ]]
    exact ⟨fun k => root_bias (sym_power h n) ((power_two L n).bias k) (by positivity),
      fun k => (power_two L n).symm.bias (square_bias (sym_power h n) k (by positivity))⟩

end
end DFA.Averaging
