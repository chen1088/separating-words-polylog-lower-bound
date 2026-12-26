import DFA.CommutatorWidth
import DFA.BiasAtoms

/-!
# The uniform commutator walk on rational functions

We pass from pointwise trace estimates for the complex operator to
an estimate for rational correlation. The elementary square-root
argument avoids any choice of orthonormal basis.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
variable [Fintype H] {L M : Law H} {b : ℚ}

open Entropy CommWidth Module

def braced (L : Law H) := L.bind (fun x => L.map fun y => ⁅x,y⁆)

lemma sym_braced (L : Law H) : Sym (braced L) := by
  intro f
  change L.avg (fun x => L.avg (fun y => f ⁅x,y⁆⁻¹))=L.avg (fun x => L.avg fun y => f ⁅x,y⁆)
  rw [swap L L]
  simp only [commutatorElement_inv]

def complex (f : H → ℚ) : Space H := fun x => (f x:ℂ)

lemma flat_cast (f : H → ℚ) :
    ((flat H).avg f:ℂ) = invSize H * ∑ x, (f x:ℂ) := by
  simp [flat,Law.uniform,invSize,div_eq_mul_inv,mul_comm]

lemma reindex (v : H → ℚ) (x : H) :
    feed (braced (flat H)) v x =
      (flat H).avg (fun g => (flat H).avg fun y => v (x * ⁅x⁻¹*g,y⁻¹⁆)) := by
  change (flat H).avg (fun g => (flat H).avg fun y => v (⁅g,y⁆*x))=_
  rw [← flat_perm (Equiv.mulRight x⁻¹) (fun g => (flat H).avg fun y => v (⁅g,y⁆*x))]
  apply Law.congr
  intro g _
  let e := (Equiv.inv H).trans (MulAut.conj x).toEquiv
  rw [← flat_perm e (fun y => v (⁅_,y⁆*x))]
  apply Law.congr
  intro y _
  change v (⁅g*x⁻¹,x*y⁻¹*x⁻¹⁆*x)=_
  congr 1
  simp only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,
    mul_inv_cancel,inv_mul_cancel,mul_one,one_mul,mul_inv_cancel_left]

lemma jump_feed (v : H → ℚ) :
    jump H (complex v)=complex (feed (braced (flat H)) v) := by
  ext x
  rw [jump_apply,complex,reindex]
  simp only [flat_cast,complex]

lemma flat_feed (L : Law H) (v : H → ℚ) :
    (flat H).avg (feed L v)=(flat H).avg v := by
  unfold feed
  rw [flat_swap]
  have e (x : H) : (flat H).avg (fun t => v (x*t))=(flat H).avg v :=
    flat_perm (Equiv.mulLeft x) v
  simp only [e,Law.fixed]

lemma jump_repeat (v : H → ℚ) (k : ℕ) :
    (jump H^k) (complex v)=complex (feed (repeated (braced (flat H)) k) v) := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,End.one_apply]
    funext t
    simp [complex,repeated,feed,Law.point]
  | succ k ih =>
    rw [pow_succ,End.mul_apply,jump_feed,ih,repeated]
    funext t
    simp only [complex,feed,times_avg,mul_assoc]
    rw [swap (braced (flat H))]

lemma diagonal_entry (k : ℕ) (p : 0<k) (x t : H) :
    (left t * error H^k) (Pi.single x 1) x=
      ((atom (repeated (braced (flat H)) k) t - (Fintype.card H:ℚ)⁻¹ : ℚ):ℂ) := by
  let v (z : H) := bit (z=x)
  have eq : (Pi.single x 1 : Space H)=complex v := by
    ext y
    by_cases e : y=x <;> simp [complex,v,Pi.single_apply,bit,e]
  have e : feed (repeated (braced (flat H)) k) v (t⁻¹*x)=
      atom (repeated (braced (flat H)) k) t := by
    apply Law.congr
    intro g _
    simp [v,← mul_assoc,mul_inv_eq_one]
  rw [eq,End.mul_apply,left_apply,pow_error H p,LinearMap.sub_apply,Pi.sub_apply,jump_repeat,
    mean_apply,complex,e]
  unfold complex
  rw [← flat_cast v]
  rw [show (flat H).avg v=_ from atom_flat x,Rat.cast_sub]

lemma comm_atom (pf : commutator H=⊤) (k : ℕ) (p : 0<k) (t : H) :
    |atom (repeated (braced (flat H)) k) t - (Fintype.card H:ℚ)⁻¹| ≤ (1/2:ℚ)^k := by
  have est := trace_bound (left t * error H^k) ((1/2:ℝ)^k) (by positivity)
    (fun _ => translated pf t)
  rw [diagonal] at est
  simp only [diagonal_entry k p _,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    smul_eq_mul,norm_mul,Complex.norm_natCast,Complex.norm_ratCast,← Rat.cast_abs] at est
  have h := le_of_mul_le_mul_left est (show (0:ℝ)<Fintype.card H by positivity)
  rw [← Rat.cast_le (K:=ℝ)]
  simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

theorem uniform_bound (pf : commutator H=⊤) : Bias (braced (flat H)) (17/32) := by
  let n := 16*Fintype.card H
  rw [← power_bias (sym_braced (flat H)) n (by norm_num : (0:ℚ)<17/32)]
  apply bias_mono (bias_atoms (comm_atom pf (2^n) (by positivity)))
  have h : (Fintype.card H : ℚ) ≤ (1+1/16:ℚ)^(2^n) := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℚ)≤1/16) _)
    have e : 16*(Fintype.card H:ℚ)≤(↑(2^n:ℕ):ℚ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    linarith
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ)≤(1/2:ℚ)^(2^n))).trans
  rw [← mul_pow]
  exact le_of_eq (by congr 1; norm_num)

end
end DFA.Averaging
