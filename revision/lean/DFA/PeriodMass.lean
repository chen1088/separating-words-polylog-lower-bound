import DFA.WeightedFork

/-!
# The weight of the exceptional descendants

A key is a period and a bound on the number of remaining drops in
group order. We allow every divisor and every strictly smaller rank
in a drop. No section test is needed by the tree.
-/
namespace DFA.Splitting.Resilient
noncomputable section
open Classical Finset

lemma divisor_mass (h : ℕ) (pos : 0<h) :
    ∑ d ∈ h.divisors, d^2 ≤ 2*h^2 := by
  let u : ℕ → ℚ := fun i => 2*(h:ℚ)^2 / (i+1)
  let t := fun i => u i - u (i+1)
  let v := fun d => h/d-1
  have sub : h.divisors.image v ⊆ range h := by
    intro i hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by unfold v; have := Nat.div_le_self h d; omega)
  have inv (d) (hd : d ∈ h.divisors) : h/(v d+1)=d := by
    obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp hd
    have p := Nat.div_pos (Nat.le_of_dvd pos dv) (Nat.pos_of_mem_divisors hd)
    rw [show v d+1=h/d by unfold v; omega,Nat.div_div_self dv ne]
  have inj : Set.InjOn v (h.divisors : Set ℕ) := by
    intro d hd e he eq
    exact (inv d hd).symm.trans ((congrArg (fun i => h/(i+1)) eq).trans (inv e he))
  have each (d) (hd : d∈h.divisors) : (d:ℚ)^2 ≤ t (v d) := by
    have eq : (v d+1)*d=h := by
      have dv := (Nat.mem_divisors.mp hd).1
      have p := Nat.div_pos (Nat.le_of_dvd pos dv) (Nat.pos_of_mem_divisors hd)
      rw [show v d+1=h/d by unfold v; omega,Nat.div_mul_cancel dv]
    have e : ((v d:ℚ)+1)*d=h := by exact_mod_cast eq
    unfold t u
    push_cast
    rw [← e]
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [show (0:ℚ)≤(v d:ℚ)*d^2 by positivity,
      show (0:ℚ)≤(v d:ℚ)^2*d^2 by positivity]
  have total : (∑ d ∈ h.divisors, (d:ℚ)^2) ≤ 2*(h:ℚ)^2 := by
    apply (sum_le_sum each).trans
    rw [← sum_image inj]
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => ?_)).trans
    · unfold t
      rw [sum_range_sub']
      simp only [u,Nat.cast_zero,zero_add,div_one]
      exact sub_le_self _ (by positivity)
    unfold t u
    apply sub_nonneg.mpr
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact_mod_cast total

abbrev Key := ℕ × ℕ
def below (a b : Key) := a.1 ∣ b.1 ∧ a.2 < b.2
def stays (P : Finset Key) (a : Key) := ∃ b ∈ P, below a b
def lower (P : Finset Key) := P.filter (stays P)
def keep (P : Finset Key) (S : Finset ℕ) := P.filter fun a => a.1 ∈ S
def go (P : Finset Key) (S : Finset ℕ) := keep P S ∪ lower P
def wt (E : ℕ) (a : Key) := a.1^2 * 2^((2*E+8)*a.2)
def mass (E : ℕ) (P : Finset Key) := ∑ a ∈ P, wt E a

variable {r E : ℕ} {P Q : Finset Key} {S T : Finset ℕ} {a b : Key}

lemma goes : a ∈ go P S ↔ a∈P ∧ (a.1∈S ∨ stays P a) := by
  simp only [go,keep,lower,mem_union,mem_filter]
  tauto

lemma inside : go P S ⊆ P := fun _ h => (goes.mp h).1
lemma lower_sub : lower P ⊆ P := filter_subset _ _
lemma mono (h : P ⊆ Q) : mass E P ≤ mass E Q := sum_le_sum_of_subset h

lemma mass_below (pos : 0<b.1) (le : b.2≤E) :
    2^(E+6) * mass E (P.filter fun a => below a b) ≤ wt E b := by
  have sub : (P.filter fun a => below a b) ⊆ b.1.divisors ×ˢ range b.2 := by
    intro a ha
    obtain ⟨_,dvd,lt⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd,pos.ne'⟩,mem_range.mpr lt⟩
  apply (Nat.mul_le_mul_left _ (mono sub)).trans
  by_cases z : b.2=0
  · simp [mass,z]
  rw [mass,sum_product,mul_sum]
  have per (d : ℕ) : 2^(E+6) * ∑ j∈range b.2, wt E (d,j) ≤
      d^2 * 2^((2*E+8)*b.2-1) := by
    rw [mul_sum]
    have cap (j) (hj : j ∈ range b.2) :
        2^(E+6)*wt E (d,j) ≤ d^2*2^((2*E+8)*b.2-1-E) := by
      rw [wt,mul_left_comm,← pow_add]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      dsimp only
      have p := Nat.mul_le_mul_left (2*E+8) (mem_range.mp hj)
      rw [Nat.mul_succ] at p
      omega
    apply (sum_le_card_nsmul _ _ _ cap).trans
    rw [card_range,smul_eq_mul,mul_left_comm]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ (le.trans Nat.lt_two_pow_self.le)).trans
    rw [← pow_add]
    have t := Nat.le_mul_of_pos_right (2*E+8) (Nat.pos_of_ne_zero z)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (sum_le_sum fun d _ => per d).trans
  rw [← sum_mul]
  apply (Nat.mul_le_mul_right _ (divisor_mass b.1 pos)).trans
  have t := Nat.le_mul_of_pos_right (2*E+8) (Nat.pos_of_ne_zero z)
  rw [wt,mul_comm 2,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]


structure Valid (r E : ℕ) (P : Finset Key) : Prop where
  bound : ∀ a∈P, a.2≤E
  pos : ∀ a∈P, 0<a.1
  le : ∀ a∈P, a.1≤2^r
  rough : ∀ a∈P, Phases.Rough (64*(r+1)) a.1

lemma Valid.sub (v : Valid r E P) (inc : Q ⊆ P) : Valid r E Q :=
  ⟨fun _ h => v.bound _ (inc h),fun _ h => v.pos _ (inc h),
   fun _ h => v.le _ (inc h),fun _ h => v.rough _ (inc h)⟩

lemma Valid.positive (v : Valid r E P) (ne : P.Nonempty) : 0<mass E P := by
  apply sum_pos _ ne
  intro a ha
  exact Nat.mul_pos (pow_pos (v.pos _ ha) _) (by positivity)

lemma Valid.discount (v : Valid r E P) : 2^(E+6) * mass E (lower P) ≤ mass E P := by
  have many : mass E (lower P) ≤ ∑ b ∈ P, mass E (P.filter fun a => below a b) := by
    unfold mass lower
    simp only [sum_filter]
    rw [sum_comm (s:=P) (t:=P) (f:=fun b a => if below a b then wt E a else 0)]
    apply sum_le_sum
    intro a ha
    split
    · rename_i h
      obtain ⟨b,hb,ab⟩ := h
      exact le_trans (le_of_eq (if_pos ab).symm)
        (single_le_sum (f:=fun b => if below a b then wt E a else 0)
          (fun _ _ => Nat.zero_le _) hb)
    exact Nat.zero_le _
  apply (Nat.mul_le_mul_left _ many).trans
  rw [mul_sum]
  exact sum_le_sum fun b h => mass_below (v.pos _ h) (v.bound _ h)

abbrev Copy := Σ _a : Key, ℕ
def copies (E : ℕ) (P : Finset Key) : Finset Copy := P.sigma fun a => range (wt E a)
def read (x : Copy) := x.1.1

lemma count (E : ℕ) (P : Finset Key) : (copies E P).card = mass E P := by
  simp only [copies,card_sigma,card_range,mass]

lemma count_side (E : ℕ) (P : Finset Key) (S : Finset ℕ) :
    (Weighted.side (copies E P) read S).card = mass E (keep P S) := by
  rw [← count]
  congr 1
  ext x
  simp only [Weighted.side,copies,read,keep,mem_filter,mem_sigma]
  tauto

lemma cut (v : Valid r E P) (ne : P.Nonempty) :
    Leaf r (P.image Prod.fst) ∨
    ∃ S T F, Fork r (P.image Prod.fst) S T F ∧
      (Leaf r S ∨ 8*mass E (keep P S) ≤ 7*mass E P) ∧
      8*mass E (keep P T) ≤ 7*mass E P := by
  have env : Periods r (P.image Prod.fst) := by
    refine ⟨ne.image _,?_,?_,?_⟩
    · intro _ h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact v.pos a ha
    · intro _ h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact v.le a ha
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact v.rough a ha
  have sample : Weighted.Sample r (P.image Prod.fst) (copies E P) read :=
    ⟨env,card_pos.mp ((v.positive ne).trans_eq (count E P).symm),
      fun i hi => mem_image.mpr ⟨i.1,(mem_sigma.mp hi).1,rfl⟩⟩
  simpa only [count_side,count] using Weighted.branch sample

end
end DFA.Splitting.Resilient
