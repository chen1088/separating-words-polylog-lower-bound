import DFA.SupportSplit
import DFA.LogEstimates
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The splitting lemma for arbitrary doubly transitive groups

This gives the real-logarithm form of the splitting lemma in the
group note with a common absolute constant, including small degrees.
Products are of exactly the indicated length. The identity belongs to
the generating set and supplies any necessary padding.
-/

namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv
open scoped Pointwise

variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {B : Finset E} {n : ℕ}

omit [Fintype E] [DecidableEq E] in
lemma mem_power {g : Perm E} (one : 1 ∈ S) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (h : Sampling.Cost S n g) : g ∈ S^n := by
  obtain ⟨w,rfl,len,letters⟩ := h
  apply Set.pow_subset_pow_right one len
  clear len
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    apply Set.mul_mem_mul _ (ih (fun t ht => letters t (List.mem_cons_of_mem _ ht)))
    rcases letters a List.mem_cons_self with p|p
    · exact p
    simpa using sym _ p

lemma split_radius {C : ℕ} (lo : 2≤n) (hc : 45≤C) : splitLength n ≤ n^C := by
  have sq : 4 ≤ n^2 := Nat.pow_le_pow_left lo 2
  have p : 1 ≤ n^43 := Nat.one_le_pow _ _ (by omega)
  have step : 2*n^43+2 ≤ n^43*n^2 :=
    (show 2*n^43+2≤n^43*4 by omega).trans (Nat.mul_le_mul_left _ sq)
  rw [← pow_add] at step
  exact step.trans (Nat.pow_le_pow_right (show 0<n by omega) hc)

lemma gap_nonempty (h : PairAction S) (lo : 2 ≤ Fintype.card E)
    (gap : ∀ a, 20*(targets S (splitLength (Fintype.card E)) B a).card
      ≤ 19*Fintype.card E) : 0<B.card := by
  by_contra! bad
  have e : B=∅ := card_eq_zero.mp (by omega)
  subst B
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card E)
  have reach : targets S (splitLength (Fintype.card E)) ∅ x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g,hg,act⟩ := h.single lo x y
    obtain ⟨a,c,eq⟩ := short_tuple (MonoidHom.id (Perm E)) (fun _ : Unit => x) hg
    have cost := Nat.le_self_pow (by decide : (43:ℕ)≠0) (Fintype.card E)
    rw [Fintype.card_unit,pow_one] at c
    exact mem_filter.mpr ⟨mem_univ _,a,c.weaken (by unfold splitLength; omega),
      by simp,(eq ()).trans act⟩
  have b := gap x
  rw [reach,card_univ] at b
  omega

theorem splitting_all_degrees (h : PairAction S) (lo : 2 ≤ Fintype.card E)
    (gap : ∀ a, 20*(targets S (splitLength (Fintype.card E)) B a).card
      ≤ 19*Fintype.card E) :
    Fintype.card S ≤ Fintype.card E ^ (B.card * (300*(Nat.log 2 (Fintype.card E)+1))) := by
  by_cases big : 100≤Fintype.card E
  · exact pair_splitting h big gap
  have pos := gap_nonempty h lo gap
  have price := Fintype.card_le_of_injective (fun p : S => (p.val : E → E))
    (fun _ _ eq => Subtype.ext (Perm.ext (congrFun eq)))
  rw [Fintype.card_fun] at price
  have expand := Nat.le_mul_of_pos_left (300*(Nat.log 2 (Fintype.card E)+1)) pos
  exact price.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Images under the pointwise stabilizer of B in S raised to power n. -/
def powerTargets (S : Set (Perm E)) (n : ℕ) (B : Finset E) (x : E) : Finset E :=
  univ.filter fun y => ∃ g ∈ S^n, (∀ b ∈ B, g b=b) ∧ g x=y

/-- Lemma 4.6 in the group note, with the absolute constant 1200. -/
theorem splitting_log (h : PairAction S) (lo : 2 ≤ Fintype.card E)
    (one : 1 ∈ S) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (gap : ∀ a, 20*(powerTargets S (Fintype.card E^1200) B a).card < 19*Fintype.card E) :
    Real.log (Fintype.card S) ≤ 1200*(B.card:ℝ)*(Real.log (Fintype.card E))^2 := by
  have small (a : E) : targets S (splitLength (Fintype.card E)) B a ⊆
      powerTargets S (Fintype.card E^1200) B a := by
    intro y hy
    obtain ⟨all,g,c,fix,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨all,g,mem_power one sym (c.weaken (split_radius lo (by decide : 45≤1200))),fix,e⟩
  have bound := splitting_all_degrees (B:=B) h lo fun a =>
    (Nat.mul_le_mul_left 20 (card_le_card (small a))).trans (gap a).le
  have pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨1,one⟩
  let r := Fintype.card E
  have low : (1:ℝ)/2 ≤ Real.log r := LogEstimates.half.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast lo))
  have ratio : (Nat.log 2 r : ℝ)+1 ≤ 4*Real.log r := by
    linarith [LogEstimates.lower r]
  have start : (Fintype.card S:ℝ) ≤
      (r:ℝ)^(B.card * (300*(Nat.log 2 r+1))) := by exact_mod_cast bound
  apply (Real.log_le_log (by positivity) start).trans
  rw [Real.log_pow]
  push_cast
  have nonneg : 0 ≤ Real.log r := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ratio (by norm_num : (0:ℝ)≤300))
      (Nat.cast_nonneg B.card)) nonneg)
  change _ ≤ 1200*(B.card:ℝ)*(Real.log r)^2
  exact le_of_eq (by ring)

end
end DFA.DiameterProof
