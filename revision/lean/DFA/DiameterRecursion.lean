import DFA.Stages
import DFA.GroupInputs
import DFA.PrimitiveInput

/-!
# The fourth power from the product recurrence
-/

/-! The loss under a product of smaller degrees. Scaling by 16 before
taking the integer part of the logarithm makes a factor 19/20 save
at least one unit, even across a binary rounding boundary. -/
namespace DFA.DiameterProof
open Classical
variable {n d m : ℕ}

def rank (n : ℕ) := Nat.log 2 (n^16)
def tax (n : ℕ) := rank n ^ 3 * (Nat.log 2 (rank n) + 1)
def budget (n : ℕ) := rank n * tax n

lemma rank_mono (le : d ≤ n) : rank d ≤ rank n :=
  Nat.log_mono_right (Nat.pow_le_pow_left le _)

lemma rank_pos (big : 2 ≤ n) : 0 < rank n := by
  exact lt_of_lt_of_le (by rw [rank,Nat.log_pow (by decide : 1<2)]; decide : 0 < rank 2) (rank_mono big)

lemma rank_product (a : 0 < d) (b : 0 < m) :
    rank d + rank m ≤ rank (d*m) := by
  unfold rank
  rw [mul_pow]
  exact Descent.log_product (Nat.pow_pos a) (Nat.pow_pos b)

lemma rank_saving (a : 0 < d) (split : 20*d ≤ 19*n) : rank d < rank n := by
  have dec : 2*d^16 ≤ n^16 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 19^16)
    have h := Nat.pow_le_pow_left split 16
    rw [mul_pow,mul_pow] at h
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by decide : 19^16*2 ≤ 20^16)) h
  have s := Descent.log_product (by decide : 0 < 2) (Nat.pow_pos a : 0<d^16)
  rw [show Nat.log 2 2=1 by simpa using Nat.log_pow (by decide : 1<2) 1] at s
  rw [Nat.add_comm] at s
  exact s.trans (Nat.log_mono_right dec)

lemma rank_sum (L : List ℕ) (pos : ∀ d ∈ L, 0 < d) :
    (L.map rank).sum ≤ rank L.prod ∧ 0 < L.prod := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have a := pos d List.mem_cons_self
    obtain ⟨h,b⟩ := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    rw [List.prod_cons,List.map_cons,List.sum_cons]
    exact ⟨(Nat.add_le_add_left h _).trans (rank_product a b), Nat.mul_pos a b⟩

/-- The list may be empty. The same overhead is paid only once. -/
theorem budget_saving (big : 2 ≤ n) (L : List ℕ)
    (down : ∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*n) (fit : L.prod ≤ n) :
    tax n + (L.map budget).sum ≤ budget n := by
  let f := rank n ^ 2 * (Nat.log 2 (rank n) + 1)
  have est (d) (h : d ∈ L) : budget d ≤ rank d * ((rank n - 1)*f) := by
    obtain ⟨pos,split⟩ := down _ h
    have lt := rank_saving (by omega) split
    apply Nat.mul_le_mul_left
    unfold tax f
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _)
      (Nat.succ_le_succ (Nat.log_mono_right lt.le)))
  have sum : (L.map budget).sum ≤ (L.map rank).sum * ((rank n - 1)*f) := by
    clear fit down
    induction L with
    | nil => simp
    | cons d L ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (est _ List.mem_cons_self)
        (ih (fun x hx => est x (List.mem_cons_of_mem _ hx)))
  have total := (rank_sum L (fun d h => lt_of_lt_of_le (by decide) (down d h).1)).1.trans
    (rank_mono fit)
  have pos := rank_pos big
  apply le_trans (Nat.add_le_add_left (sum.trans (Nat.mul_le_mul_right _ total)) _)
  rw [budget,show tax n = rank n * f by unfold tax f; ring]
  apply le_of_eq
  calc
    _ = (rank n - 1+1)*(rank n*f) := by ring
    _ = rank n * (rank n*f) := by rw [Nat.sub_add_cancel pos]

end DFA.DiameterProof

/-! Closing the diameter induction with a product of diameters.
The recurrence is the mathematical input to this implication. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Sampling Ranking Assembly
variable {n d C N j : ℕ}

def universal (n d : ℕ) :=
  ∀ X : Set (A n), Subgroup.closure X = ⊤ → Diameter X d

lemma finite (n : ℕ) : universal n (n^n) := by
  intro X gen
  apply (finite_diameter gen).weaken
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    (Descent.perm_size n)

def worst (n : ℕ) := Nat.find (show ∃ d, universal n d from ⟨_,finite n⟩)

lemma realise (n : ℕ) : universal n (worst n) := Nat.find_spec _

lemma worst_le (h : universal n d) : worst n ≤ d := Nat.find_min' _ h

lemma initial (small : n ≤ N) (p : 0 < N) : worst n ≤ N^N :=
  (worst_le (finite n)).trans ((Nat.pow_le_pow_left small _).trans
    (Nat.pow_le_pow_right p small))

def Recurrence : Prop :=
  ∃ B N : ℕ, ∀ n ≥ N, ∃ L : List ℕ,
    (∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*n) ∧ L.prod ≤ n ∧
      worst n ≤ 2^(B*tax n) * (L.map worst).prod

lemma prod_estimate (L : List ℕ) (h : ∀ d ∈ L, worst d ≤ 2^(C*budget d)) :
    (L.map worst).prod ≤ 2^(C*(L.map budget).sum) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,mul_add,pow_add]
    exact Nat.mul_le_mul (h _ List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma close_recurrence (h : Recurrence) :
    ∃ C : ℕ, ∀ n ≥ 5, worst n ≤ 2^(C*budget n) := by
  obtain ⟨B,N,step⟩ := h
  let C := B + N^N
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro big
    by_cases le : N ≤ n
    · obtain ⟨L,down,fit,cost⟩ := step n le
      have parts (d) (hd : d ∈ L) : worst d ≤ 2^(C*budget d) := by
        obtain ⟨lo,hi⟩ := down _ hd
        exact ih d (by omega) lo
      apply (cost.trans (Nat.mul_le_mul_left _ (prod_estimate L parts))).trans
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have save := Nat.mul_le_mul_left C (budget_saving (by omega) L down fit)
      rw [Nat.mul_add] at save
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right B (N^N))) _) save
    have pos := rank_pos (by omega : 2 ≤ n)
    have ink : 0 < budget n := by unfold budget tax; positivity
    exact (initial (show n ≤ N by omega) (by omega)).trans
      ((Nat.le_add_left _ B).trans ((Nat.le_mul_of_pos_right C ink).trans Nat.lt_two_pow_self.le))

lemma rank_top (le : n ≤ 2^j) : rank n ≤ 16*(j+1) := by
  have h := rank_mono le
  unfold rank at h
  rw [← pow_mul,Nat.log_pow (by decide : 1<2)] at h
  unfold rank
  omega

lemma budget_top (le : n ≤ 2^j) :
    budget n ≤ (16^4*5)*(j+1)^4*(Nat.log 2 (j+1)+1) := by
  have e := rank_top le
  have upper : rank n < 2^(4+(Nat.log 2 (j+1)+1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) (j+1)) (by decide : 0<16))
  have h : Nat.log 2 (rank n)+1 ≤ 5*(Nat.log 2 (j+1)+1) := by
    by_cases z : rank n = 0
    · simp [z]; omega
    have := Nat.log_lt_of_lt_pow z upper
    omega
  unfold budget tax
  calc
    _ = rank n ^ 4 * (Nat.log 2 (rank n)+1) := by ring
    _ ≤ (16*(j+1))^4 * (5*(Nat.log 2 (j+1)+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left e _) h
    _ = _ := by ring

theorem diameter_of_recurrence (h : Recurrence) : ∃ C, DiameterBound C := by
  obtain ⟨c,all⟩ := close_recurrence h
  refine ⟨c*(16^4*5),?_⟩
  intro j n big le X gen
  apply (realise n X gen).weaken
  apply (all n (by omega)).trans
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left c (budget_top le)).trans
  exact le_of_eq (by ring)

end
end DFA.DiameterProof
