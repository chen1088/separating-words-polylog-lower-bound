import DFA.OrbitRecords
import DFA.UpdateOrder

/-!
# Size, primes and changes in a faithful representation

The primes in a projective quotient are bounded by the number
of vectors. For changes the same exponent works in every
coordinate, no matter how large the simultaneous product is.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Sampling Matrix Bounds
variable {F I J K C T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [Group K] [Group C] [Group T]
    {a : C →* K} {ρ : K →* Square I F}

def onVectors (ρ : K →* Square I F) : K →* Equiv.Perm (I → F) where
  toFun x := {
    toFun := run ρ x
    invFun := run ρ x⁻¹
    left_inv := fun v => by rw [← run_mul,inv_mul_cancel,run_one]
    right_inv := fun v => by rw [← run_mul,mul_inv_cancel,run_one]
  }
  map_one' := Equiv.ext (run_one ρ)
  map_mul' g h := Equiv.ext (run_mul ρ g h)

lemma vectors_injective (faith : Injective ρ) : Injective (onVectors ρ) := by
  intro x y h
  apply faith
  ext i j
  rw [← run_entry,← run_entry]
  exact congrArg (fun u : Equiv.Perm (I → F) => u (Pi.single j 1) i) h

variable [Fintype K] [Fintype F] {q d k b : ℕ}

omit [Fintype K] in
lemma prime [Fintype T] (faith : Injective ρ) {p : K →* T} (onto : Surjective p)
    (l : ℕ) (hl : l.Prime) (dv : l ∣ Fintype.card T) :
    l≤Fintype.card F^Fintype.card I := by
  rw [← Nat.card_eq_fintype_card] at dv
  have e := (dv.trans (Subgroup.card_dvd_of_surjective p onto)).trans
    (Subgroup.card_dvd_of_injective _ (vectors_injective faith))
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fun] at e
  exact hl.dvd_factorial.mp e

lemma group_size (faith : Injective ρ) :
    Fintype.card K≤Fintype.card F^(Fintype.card I*Fintype.card I) :=
  (Fintype.card_le_of_injective ρ faith).trans (count I I F).le

def classLimit (q m d : ℕ) := q^(2*(m+m)*d)

lemma changes [DecidableEq J] (faith : Injective ρ) (D : Factors a ρ J) :
    Orbit.Changes a (classLimit (Fintype.card F) (Fintype.card J) (Fintype.card I))
      (exponent F (J ⊕ J)) := by
  have update (x : K) (mem : x∈Orbit.letters a) (y : K) : Update (J ⊕ J) (ρ ⁅x,y⁆) := by
    obtain ⟨g,c,rfl⟩ := mem
    exact ((show Update J (ρ (a c)) from ⟨D.U c,D.V c,D.eq c⟩).conjugate g).change y
  refine ⟨fun x mem y => ?_,exponent_pos _ _,fun x mem y => ?_⟩
  · simpa only [Fintype.card_sum,classLimit] using (update x mem y).class_size faith
  apply faith
  rw [map_pow,map_one]
  exact (update x mem y).order (N:=ρ (⁅x,y⁆⁻¹)) (by rw [← map_mul,mul_inv_cancel,map_one])

lemma field_size (q : ℕ) : q≤2^gain q :=
  (Nat.le_succ q).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le

lemma vectors (q d : ℕ) : q^d≤2^weight q d := by
  apply (Nat.pow_le_pow_left (field_size q) d).trans
  rw [← pow_mul,weight,mul_comm (gain q)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma matrices (q d : ℕ) : q^(d*d)≤2^((weight q d+1)^2) := by
  rw [pow_mul]
  apply (Nat.pow_le_pow_left (vectors q d) d).trans
  rw [← pow_mul,pow_two]
  have le : d≤weight q d := (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ (gain_pos _))
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ _) (by omega))

lemma fields (q d k : ℕ) : Upper (weight q d) k (q^k) := by
  constructor
  refine (Nat.pow_le_pow_left (field_size q) _).trans ?_
  rw [← pow_mul,mul_comm (gain q)]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans (Nat.le_succ _))

lemma lists (q d k : ℕ) : Upper (weight q d) k (q^(k*d)) := by
  rw [Nat.mul_comm k,pow_mul]
  refine ⟨(Nat.pow_le_pow_left (vectors q d) _).trans ?_⟩
  rw [← pow_mul,Nat.mul_comm (weight q d)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ _))

def recordBits (q d s m : ℕ) := gain q*q^(Factors.countRate s m*d)

lemma record_size [Fintype C] (D : Factors a ρ J) (faith : Injective ρ) :
    Fintype.card (Orbit.system a) ≤ 2^recordBits
      (Fintype.card F) (Fintype.card I) (Fintype.card C) (Fintype.card J) := by
  rw [recordBits,pow_mul]
  exact (D.card faith).trans (Nat.pow_le_pow_left (field_size _) _)

lemma records (q d s m : ℕ) :
    Upper (weight q d) (1+Factors.countRate s m) (recordBits q d s m) := by
  apply Upper.mul _ (lists q d _)
  apply Upper.initial
  have h : gain q ≤ weight q d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact h.trans Nat.lt_two_pow_self.le

end
end DFA.Revision.MatrixGroup
