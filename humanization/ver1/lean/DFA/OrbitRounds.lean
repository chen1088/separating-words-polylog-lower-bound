import DFA.DiameterRecursion

/-!
# Repeated splitting, growth of the list, and the total cost
-/

/-! A clock counts bits of word length. In one round the initial cost
is at most H². Each further application of splitting costs at most H.
An admissible list, or a proof of termination, will witness P. -/
namespace DFA.DiameterProof
variable {H m t : ℕ} {P : ℕ → ℕ → Prop}

/-- The auxiliary predicate records the lists that retain the original
points. Once a diameter bound is reached, arbitrary lengths are admitted. -/
def Refine (H : ℕ) (P : ℕ → ℕ → Prop) (t m : ℕ) : Prop :=
  ∃ Q : ℕ → ℕ → Prop, Q 0 m ∧
    (∀ i d, i ≤ H → Q i d → P (t+H^2+i*H) d) ∧
    ∀ i d, i < H → m ≤ d → Q i d → H*(d-m) < m*Nat.log 2 m →
      ∃ e ≥ d, Q (i+1) e ∧ m*Nat.log 2 m ≤ H^2 * (e-d)

def Longer (H : ℕ) (P : ℕ → ℕ → Prop) (t m : ℕ) : Prop :=
  ∃ e ≥ m, P (t+2*H^2) e ∧ m*Nat.log 2 m ≤ H*(e-m)

lemma split_sum {Q : ℕ → ℕ → Prop} {a : ℕ} (start : Q 0 m)
    (step : ∀ i d, i < H → m ≤ d → Q i d → H*(d-m) < a →
      ∃ e ≥ d, Q (i+1) e ∧ a ≤ H^2 * (e-d))
    (i : ℕ) (hi : i ≤ H) :
    (∃ j ≤ i, ∃ d ≥ m, Q j d ∧ a ≤ H*(d-m)) ∨
    ∃ d ≥ m, Q i d ∧ i*a ≤ H^2*(d-m) := by
  induction i with
  | zero => exact .inr ⟨m,le_rfl,start,by simp⟩
  | succ i ih =>
    rcases ih (by omega) with ⟨j,le,h⟩|⟨d,lo,h,amt⟩
    · exact .inl ⟨j,by omega,h⟩
    by_cases done : a ≤ H*(d-m)
    · exact .inl ⟨i,by omega,d,lo,h,done⟩
    obtain ⟨e,ge,q,add⟩ := step i d hi lo h (lt_of_not_ge done)
    refine .inr ⟨e,lo.trans ge,q,?_⟩
    rw [Nat.succ_mul,show e-m=d-m+(e-d) by omega,Nat.mul_add]
    exact Nat.add_le_add amt add

theorem Refine.repeat (h : Refine H P t m) (p : 0 < H)
    (mono : ∀ d, Monotone (fun u => P u d)) : Longer H P t m := by
  obtain ⟨Q,q,sub,step⟩ := h
  have times (i : ℕ) (le : i≤H) : t+H^2+i*H ≤ t+2*H^2 := by
    have exactTime : t+H^2+H*H = t+2*H^2 := by ring
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans_eq exactTime
  rcases split_sum q step H le_rfl with ⟨i,le,d,lo,v,amt⟩|⟨d,lo,v,amt⟩
  · exact ⟨d,lo,mono d (times i le) (sub i _ le v),amt⟩
  rw [pow_two,Nat.mul_assoc] at amt
  exact ⟨d,lo,mono d (times H le_rfl) (sub H _ le_rfl v),
    Nat.le_of_mul_le_mul_left amt p⟩

end DFA.DiameterProof

/-! Doubling the logarithm of the length of the list in O(H) rounds,
each costing O(H²) bits. No estimate of a real-valued derivative is used. -/
namespace DFA.DiameterProof
variable {H s m t : ℕ} {P : ℕ → ℕ → Prop}

def Progress (H : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ t m, P t m → Longer H P t m

lemma Progress.accumulate (step : Progress H P) (start : P t m) (ms : 2^s ≤ m) (i : ℕ) :
    ∃ d ≥ m, P (t+i*(2*H^2)) d ∧ i*(m*s) ≤ H*(d-m) := by
  induction i with
  | zero => exact ⟨m,le_rfl,by simpa using start,by simp⟩
  | succ i ih =>
    obtain ⟨d,md,h,sum⟩ := ih
    obtain ⟨e,de,ok,add⟩ := step _ d h
    have pos : 0 < d := lt_of_lt_of_le (by positivity) (ms.trans md)
    have ds := (Nat.pow_le_iff_le_log (by decide : 1<2) pos.ne').mp (ms.trans md)
    refine ⟨e,md.trans de,?_,?_⟩
    · rwa [Nat.succ_mul,← Nat.add_assoc]
    rw [Nat.succ_mul,show e-m=d-m+(e-d) by omega,Nat.mul_add]
    exact Nat.add_le_add sum ((Nat.mul_le_mul md ds).trans add)

lemma Progress.double (step : Progress H P) (start : P t m) (ms : 2^s ≤ m)
    (p : 0 < H) (hs : 0 < s) :
    ∃ d, 2*m ≤ d ∧ P (t+(H/s+1)*(2*H^2)) d := by
  obtain ⟨d,md,h,amt⟩ := step.accumulate start ms (H/s+1)
  refine ⟨d,?_,h⟩
  have up : H ≤ (H/s+1)*s := by
    rw [Nat.succ_mul]
    have := Nat.mod_add_div H s
    have := Nat.mod_lt H hs
    rw [Nat.mul_comm (H/s)]
    omega
  have l : H*m ≤ H*(d-m) := calc
    H*m ≤ (H/s+1)*s*m := Nat.mul_le_mul_right _ up
    _ = (H/s+1)*(m*s) := by ring
    _ ≤ _ := amt
  have := Nat.le_of_mul_le_mul_left l p
  omega

lemma Progress.phase (step : Progress H P) (start : P t m) (ms : 2^s ≤ m)
    (hs : 0 < s) (sh : s ≤ H) (mono : ∀ d, Monotone (fun u => P u d)) :
    ∃ d, 2^(2*s) ≤ d ∧ P (t+4*H^3) d := by
  have phases (i : ℕ) :
      ∃ d, 2^(s+i) ≤ d ∧ P (t+i*((H/s+1)*(2*H^2))) d := by
    induction i with
    | zero => exact ⟨m,ms,by simpa using start⟩
    | succ i ih =>
      obtain ⟨a,lo,h⟩ := ih
      have ms' := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right s i)).trans lo
      obtain ⟨d,hd,ok⟩ := step.double h ms' (hs.trans_le sh) hs
      refine ⟨d,?_,?_⟩
      · rw [← Nat.add_assoc,pow_succ']
        exact le_trans (Nat.mul_le_mul_left 2 lo) hd
      rwa [Nat.succ_mul,←Nat.add_assoc]
  obtain ⟨d,lo,h⟩ := phases s
  have lim : s*(H/s+1) ≤ 2*H := by
    rw [Nat.mul_succ,two_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) sh
  refine ⟨d,by rwa [two_mul],mono d ?_ h⟩
  apply Nat.add_le_add_left
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ lim).trans_eq (by ring)

def rounds (H : ℕ) := (Nat.log 2 H + 1) * (4*H^3)

/-- A list with at least 2^H points would be longer than the degree.
For the application the second disjunct (termination) in P must hold. -/
theorem finish_rounds (p : 0 < H) (start : P t m) (big : 2 ≤ m)
    (mono : ∀ d, Monotone (fun u => P u d))
    (refine : ∀ u d, P u d → Refine H P u d) :
    ∃ d, 2^H ≤ d ∧ P (t+rounds H) d := by
  have step : Progress H P := fun u d h => (refine u d h).repeat p mono
  have all (i : ℕ) (hi : i ≤ Nat.log 2 H + 1) :
      ∃ d, 2^(2^i) ≤ d ∧ P (t+i*(4*H^3)) d := by
    induction i with
    | zero => exact ⟨m,by simpa using big,by simpa using start⟩
    | succ i ih =>
      obtain ⟨d,lo,h⟩ := ih (by omega)
      have sh : 2^i ≤ H :=
        (Nat.pow_le_iff_le_log (by decide : 1<2) p.ne').mpr (by omega)
      rw [pow_succ' 2 i,Nat.succ_mul i,←Nat.add_assoc]
      exact step.phase h lo (Nat.two_pow_pos _) sh mono
  obtain ⟨d,lo,h⟩ := all _ le_rfl
  exact ⟨d,le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.lt_pow_succ_log_self (by decide) H).le) lo,h⟩

end DFA.DiameterProof

/-! The group-theoretic task for one generating set. All constants and
the initial degree are uniform over the generating set. -/
namespace DFA.DiameterProof
open Classical Sampling Ranking Assembly
variable {n H c t u : ℕ} {X : Set (A n)}

/-- A terminal estimate, permitting one product of smaller diameters. -/
def Closed (X : Set (A n)) (t : ℕ) : Prop :=
  ∃ L : List ℕ, (∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*n) ∧ L.prod ≤ n ∧
    Diameter X (2^t * (L.map worst).prod)

lemma Closed.weaken (h : Closed X t) (le : t ≤ u) : Closed X u := by
  obtain ⟨L,down,fit,diam⟩ := h
  exact ⟨L,down,fit,diam.weaken (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) le))⟩

def ListAlternative (H : ℕ) (X : Set (A n)) : Prop :=
  ∃ P : ℕ → ℕ → Prop, (∃ m ≥ 2, P (H^3) m) ∧
    (∀ d, Monotone (fun u => P u d)) ∧
    (∀ t m, P t m → Refine H P t m) ∧
    ∀ t m, 2^H ≤ m → P t m → Closed X (t+H^3)

lemma ListAlternative.close (a : ListAlternative H X) (p : 0 < H) :
    Closed X (H^3+rounds H+H^3) := by
  obtain ⟨_,⟨m,big,start⟩,mono,step,last⟩ := a
  obtain ⟨d,lo,h⟩ := finish_rounds p start big mono step
  exact last _ _ lo h

lemma round_cost (hc : 0 < c) (big : 2 ≤ n) :
    (c*rank n)^3 + rounds (c*rank n) + (c*rank n)^3 ≤
      (2+4*(c+1))*c^3 * tax n := by
  have pr := rank_pos big
  have up : c*rank n < 2^(c+(Nat.log 2 (rank n)+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt Nat.lt_two_pow_self.le
      (Nat.lt_pow_succ_log_self (by decide) _) (Nat.two_pow_pos _)
  have h := Nat.log_lt_of_lt_pow (Nat.mul_pos hc pr).ne' up
  have sc : Nat.log 2 (c*rank n) + 1 ≤ (c+1)*(Nat.log 2 (rank n)+1) := by nlinarith
  have cost : 2 + 4*(Nat.log 2 (c*rank n)+1) ≤ (2+4*(c+1))*(Nat.log 2 (rank n)+1) := by
    nlinarith
  calc
    _ = (2 + 4*(Nat.log 2 (c*rank n)+1))*(c*rank n)^3 := by unfold rounds; ring
    _ ≤ (2+4*(c+1))*(Nat.log 2 (rank n)+1)*(c*rank n)^3 := Nat.mul_le_mul_right _ cost
    _ = _ := by unfold tax; ring

lemma recurrence_at (h : ∀ X : Set (A n), Subgroup.closure X = ⊤ → Closed X t)
    (p : 0 < n) :
    ∃ L : List ℕ, (∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*n) ∧ L.prod ≤ n ∧
      worst n ≤ 2^t * (L.map worst).prod := by
  by_cases z : worst n = 0
  · exact ⟨[],by simp,by simpa using p,by simp [z]⟩
  have no : ¬ universal n (worst n - 1) := by
    intro a
    have := worst_le a
    omega
  unfold universal at no
  push_neg at no
  obtain ⟨X,gen,bad⟩ := no
  obtain ⟨L,down,fit,diam⟩ := h X gen
  refine ⟨L,down,fit,?_⟩
  by_contra! lt
  exact bad (diam.weaken (by omega))

theorem recurrence_of_lists (hc : 0 < c) {N : ℕ}
    (h : ∀ n ≥ N, ∀ X : Set (A n), Subgroup.closure X = ⊤ →
      ListAlternative (c*rank n) X) : Recurrence := by
  refine ⟨(2+4*(c+1))*c^3,N+2,?_⟩
  intro n hn
  have big : 2 ≤ n := by omega
  apply recurrence_at _ (by omega)
  intro X gen
  exact ((h n (by omega) X gen).close (Nat.mul_pos hc (rank_pos big))).weaken (round_cost hc big)

theorem diameter_of_lists (hc : 0 < c) {N : ℕ}
    (h : ∀ n ≥ N, ∀ X : Set (A n), Subgroup.closure X = ⊤ →
      ListAlternative (c*rank n) X) : ∃ C, DiameterBound C :=
  diameter_of_recurrence (recurrence_of_lists hc h)

end DFA.DiameterProof
