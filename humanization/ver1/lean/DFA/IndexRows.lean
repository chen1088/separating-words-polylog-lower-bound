import DFA.BlockIndex
import DFA.SimpleGroupData
import DFA.TableChecks

/-!
# Automorphism orders compared to subgroup indices
-/

/-! The quantitative bound used for each factor in the verification
of the primitive action theorem. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical
variable {a i j o b : ℕ}

/-- Two alternatives, with an absolute sixth power for the small cases. -/
def Within (a i : ℕ) := a < i^(Nat.log 2 i+1) ∨ a ≤ 2*i^6

lemma Within.weaken (h : Within a i) {a' : ℕ} (le : a'≤a) : Within a' i :=
  h.imp (lt_of_le_of_lt le) (le.trans)

lemma Within.raise (h : Within a i) (pos : 1 ≤ i) (ge : i ≤ j) : Within a j := by
  rcases h with h|h
  · exact .inl (h.trans_le ((Nat.pow_le_pow_right pos
      (Nat.succ_le_succ (Nat.log_mono_right ge))).trans (Nat.pow_le_pow_left ge _)))
  exact .inr (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge 6)))

lemma quartic_step (lo : 9≤a) : (a+1)^4 ≤ 2^(2*a+1) := by
  induction a, lo using Nat.le_induction with
  | base => decide
  | succ x ge ih =>
    have inc : (x+1+1)^2 ≤ 2*(x+1)^2 := by nlinarith
    have q := Nat.pow_le_pow_left inc 2
    rw [mul_pow,←pow_mul,←pow_mul] at q
    rw [show 2*(x+1)+1=2+(2*x+1) by omega,pow_add]
    exact q.trans (Nat.mul_le_mul_left _ ih)

lemma factorial_quartic (lo : 9≤a) : a.factorial^4 < 2^(a^2) := by
  induction a, lo using Nat.le_induction with
  | base => decide
  | succ x ge ih =>
    rw [Nat.factorial_succ,mul_pow,show (x+1)^2=2*x+1+x^2 by ring,pow_add]
    exact (Nat.mul_le_mul_right _ (quartic_step ge)).trans_lt
      (Nat.mul_lt_mul_of_pos_left ih (by positivity))

lemma alternating_price (lo : 9≤a) (bound : 2^a ≤ i^2) : Within a.factorial i := by
  have pos : 0< i := Nat.pos_of_ne_zero (fun e => by
    rw [e] at bound
    exact not_le_of_gt (Nat.two_pow_pos _) bound)
  have half : a ≤ 2*(Nat.log 2 i+1) := by
    have lim := bound.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) i).le 2)
    rw [←pow_mul,mul_comm (Nat.log 2 i+1)] at lim
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lim
  have h : a.factorial^4 < (i^(Nat.log 2 i+1))^4 := by
    apply (factorial_quartic lo).trans_le
    rw [pow_two a,pow_mul]
    apply (Nat.pow_le_pow_left bound a).trans
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  exact .inl (lt_of_not_ge (fun e => not_le_of_gt h (Nat.pow_le_pow_left e 4)))

lemma within_field {q k v : ℕ} (base : 2≤q) (size : a≤q^v) (low : q^k≤ i)
    (test : v≤6*k ∨ 2^v≤q^(k^2)) : Within a i := by
  rcases test with le|le
  · right
    apply size.trans ((Nat.pow_le_pow_right (by omega : 0<q) le).trans ?_)
    rw [mul_comm 6 k,pow_mul]
    exact (Nat.pow_le_pow_left low _).trans (Nat.le_mul_of_pos_left _ (by decide))
  by_cases zero : k=0
  · subst k
    have : v≤0 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by simpa using le : 2^v ≤ 2^0)
    rw [show v=0 by omega,pow_zero] at size
    simp at low
    exact .inr (size.trans ((show 1≤ i^6 from Nat.pow_pos low).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  left
  have upper : q^k < 2^(Nat.log 2 i+1) :=
    low.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  have strict := Nat.pow_lt_pow_left upper zero
  rw [←pow_mul,←pow_mul,←pow_two] at strict
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt strict)
  have b := (Nat.pow_lt_pow_iff_right (show 1<q by omega)).mpr lt
  rw [mul_comm _ k,pow_mul] at b
  exact size.trans_lt (b.trans_le (Nat.pow_le_pow_left low _))

end
end DFA.Verification.Primitive

/-! The binary special linear groups lie close to the numerical
threshold. The first two nontrivial factors of the order product are
already enough to deal with the index 2^d - 1. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical
variable {q d a i : ℕ}

lemma subtract_one (a n : ℕ) (p : 1 ≤ a) :
    a^n*a ≤ (a-1)^n*a+n*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have loss : (a-1)^n ≤ a^n := Nat.pow_le_pow_left (by omega) _
    have h := Nat.mul_le_mul_right a ih
    have t := Nat.mul_le_mul_right a loss
    rw [pow_succ,pow_succ]
    have e : (a-1)^n * (a-1) + (a-1)^n=(a-1)^n*a := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p]
    nlinarith [congrArg (fun x : ℕ => x*a) e]

lemma binary_price (lo : 5≤d) (order : 32*a ≤ 21*2^(d^2)) (idx : 2^d ≤ i+1) :
    Within a i := by
  have lt : 4*d ≤ 2^d := by
    clear order idx
    induction d, lo using Nat.le_induction with
    | base => decide
    | succ t ge ih =>
      rw [pow_succ]
      omega
  have b := subtract_one (2^d) d (Nat.two_pow_pos d)
  have p : 0<2^d := Nat.two_pow_pos d
  have c : 3*(2^d)^d ≤ 4*(2^d-1)^d := by
    apply Nat.le_of_mul_le_mul_right _ p
    nlinarith only [b,Nat.mul_le_mul_right ((2^d)^d) lt]
  rw [←pow_mul,←pow_two] at c
  have e := Nat.pow_le_pow_left (show 2^d-1 ≤ i by omega) d
  have pos := Nat.two_pow_pos (d^2)
  have lower : a < i^d := by omega
  have step : 2^d ≤ 2^(Nat.log 2 i+1) :=
    idx.trans (Nat.lt_pow_succ_log_self (by decide : 1<2) i)
  exact .inl (lower.trans_le (Nat.pow_le_pow_right (by omega)
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp step)))

lemma linear_price (base : 3≤q) (lo : 3≤d) (size : a≤q^(d^2))
    (idx : q^(d-1) ≤ i) : Within a i := by
  apply within_field (by omega : 2≤q) size idx
  by_cases small : d≤4
  · exact .inl (by interval_cases d <;> decide)
  right
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤d by omega)
  rw [show 5+t-1=4+t by omega]
  have num : 16*(5+t)^2≤25*(4+t)^2 := by nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : (16:ℕ)≠0)).mp
  rw [←pow_mul,←pow_mul,mul_comm _ 16,mul_comm ((4+t)^2) 16]
  apply (Nat.pow_le_pow_right (by decide : 0<2) num).trans
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((by decide : 2^25 ≤ 3^16).trans (Nat.pow_le_pow_left base 16)) _

end
end DFA.Verification.Primitive

/-! Additional data for verifying the primitive theorem itself.
These rows bound the automorphism order A and the index i of any proper
subgroup. They are not used in the proof from StandardData. -/
namespace DFA.Verification
noncomputable section
open Classical Reference

inductive ActionRow (A i : ℕ) : Prop
  | finite (h :
        (A≤1440 ∧ 5≤ i) ∨ (A≤40320 ∧ 7≤ i) ∨ (A≤2^18 ∧ 11≤ i) ∨
        (A≤2^24 ∧ 22≤ i) ∨ (A≤2^28 ∧ 24≤ i) ∨ (A≤2^48 ∧ 256≤ i) ∨
        (A≤2^181 ∧ 2^14≤ i))
  | projective (q : ℕ) (base : 7≤q) (size : A≤q^4) (idx : q≤ i)
  | binary (d : ℕ) (rank : 5≤d) (size : 32*A ≤ 21*2^(d^2)) (idx : 2^d ≤ i+1)
  | linear (q d : ℕ) (base : 3≤q) (rank : 3≤d) (size : A≤q^(d^2)) (idx : q^(d-1) ≤ i)
  | unitary (q d : ℕ) (base : 2≤q) (rank : 3≤d) (size : A≤q^(d^2)) (idx : q^d ≤ i)
  | symplectic (q t : ℕ) (base : 3≤q) (rank : 2≤t)
      (size : A≤q^(2*t^2+t+1)) (idx : q^(2*t-1) ≤ i)
  | binarySymplectic (t : ℕ) (rank : 3≤t)
      (size : A≤2^(2*t^2+t)) (idx : 2^(2*t-2) ≤ i)
  | orthogonal (q t : ℕ) (base : 2≤q) (rank : 4≤t)
      (size : A≤q^(2*t^2-t+4)) (idx : q^(2*t-2) ≤ i)
  | exceptionalType (q k w : ℕ) (base : 2≤q) (data : exceptional q k w)
      (size : A≤q^(w+3)) (idx : q^k ≤ i)

/-- An enriched version of SimpleGroupData. We use only order data and
bounds on the minimum indices. In particular no property of a primitive
action or a generating set is part of the input. -/
def ActionData : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    32 ≤ Nat.card T ∧
    ((∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∀ B : Subgroup T, B ≠ ⊤ →
      Row (Fintype.card T) (inner T).index B.index ∧
      ActionRow (Nat.card (MulAut T)) B.index)

theorem ActionData.tables (h : ActionData) : SimpleGroupData := by
  intro T _ _ _ a
  exact (h T a).2.imp id (fun f B proper => (f B proper).1)

open Primitive
theorem ActionRow.price {A i : ℕ} (row : ActionRow A i) : Within A i := by
  cases row with
  | finite h =>
    rcases h with ⟨s,p⟩|⟨s,p⟩|⟨s,p⟩|⟨s,p⟩|⟨s,p⟩|⟨s,p⟩|⟨s,p⟩
    · exact .inr (s.trans ((by decide : 1440≤2*5^6).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))))
    · exact .inr (s.trans ((by decide : 40320≤2*7^6).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))))
    · exact .inr (s.trans ((by decide : 2^18≤2*11^6).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))))
    · exact .inr (s.trans ((by decide : 2^24≤2*22^6).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))))
    · exact .inr (s.trans ((by decide : 2^28≤2*24^6).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))))
    · exact within_field (k:=8) le_rfl s p (.inr (square_level le_rfl (by decide)))
    · exact within_field le_rfl s p (.inr (square_level le_rfl (by decide)))
  | projective q base s p =>
    exact within_field (k:=1) (by omega) s (by rwa [pow_one]) (.inl (by decide))
  | binary d rank s p => exact binary_price rank s p
  | linear q d base rank s p => exact linear_price base rank s p
  | unitary q d base _ s p => exact within_field base s p (.inr (square_level base le_rfl))
  | symplectic q t base rank s p =>
    apply within_field (by omega) s p
    apply Or.inr
    apply triple_level base
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2*(2+z)-1=3+2*z by omega]
    nlinarith
  | binarySymplectic t rank s p =>
    apply within_field le_rfl s p
    by_cases e : t=3
    · subst t; exact .inl (by decide)
    apply Or.inr
    apply square_level le_rfl
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤t by omega)
    rw [show 2*(4+z)-2=6+2*z by omega]
    nlinarith
  | orthogonal q t base rank s p =>
    apply within_field base s p
    apply Or.inr
    apply square_level base
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rank
    rw [show 2*(4+z)-2=6+2*z by omega]
    have hh : 2*(4+z)^2+4 ≤ (6+2*z)^2 := by nlinarith
    omega
  | exceptionalType q k w base data s p =>
    apply within_field base s p
    rcases data with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact .inl (by decide) | exact .inr (square_level base (by decide))

end
end DFA.Verification
