import DFA.PackedGrowth
import DFA.CubicDiameter
import DFA.RankQuotient

/-!
# Closing the improved diameter bound

Use one saving parameter t for all recursive calls. The auxiliary
linear term pays for degrees with fewer than 2^(256t) bits.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Equiv Perm Sampling Descent Verification Cubic
variable {t b c n m j : ℕ}

def expense (c t j : ℕ) := 100000000*j^3/t + c*2^(512*t)*j

lemma expense_mono (c t : ℕ) (le : j ≤ m) : expense c t j ≤ expense c t m :=
  Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))
    (Nat.mul_le_mul_left _ le)

lemma combine (c t j m : ℕ) :
    expense c t j + expense c t m ≤ expense c t (j+m) := by
  unfold expense
  rw [mul_add (c*_), add_add_add_comm]
  apply Nat.add_le_add_right
  apply (Nat.add_div_le_add_div _ _ _).trans
  rw [←mul_add]
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  linarith [Nat.zero_le (j^2*m),Nat.zero_le (j*m^2)]

lemma charge (L : List ℕ) (large : ∀ d ∈ L, 5 ≤ d) (size : L.prod ≤ m)
    (ih : ∀ d ≤ m, 5 ≤ d → worst d ≤ 2^expense c t (Nat.log 2 d)) :
    (L.map worst).prod ≤ 2^expense c t (Nat.log 2 m) := by
  induction L generalizing m with
  | nil => exact Nat.two_pow_pos _
  | cons d L step =>
    rw [List.prod_cons] at size
    have lo := large d List.mem_cons_self
    have tail : ∀ e ∈ L, 5 ≤ e := fun _ h => large _ (List.mem_cons_of_mem _ h)
    have p := list_pos L tail
    have dm := (Nat.le_mul_of_pos_right _ p).trans size
    have lm := (Nat.le_mul_of_pos_left _ (by omega : 0<d)).trans size
    have a := ih _ dm lo
    have z := step tail le_rfl (fun e he => ih e (he.trans lm))
    rw [List.map_cons,List.prod_cons]
    apply (Nat.mul_le_mul a z).trans
    rw [←pow_add]
    have lg := (log_product (by omega : 0 < d) p).trans (Nat.log_mono_right size)
    exact Nat.pow_le_pow_right (by decide) ((combine _ _ _ _).trans (expense_mono _ _ lg))

theorem smaller (k : Reference.Kohl) (data : DegreeBound 16)
    (length : CoarseLength) (pos : 1 ≤ b)
    (ih : ∀ d < n, 5 ≤ d → worst d ≤ 2^expense c t (Nat.log 2 d)) :
    LocalBound n b (2^(22300*bits n^2 + expense c t (Nat.log 2 n-b))) := by
  intro F _ _ P scale tr
  by_cases zero : Fintype.card F=0
  · intro g _
    have eq : g=1 := Perm.ext (fun _ => Fintype.card_le_one_iff.mp (by omega) _ _)
    rw [eq]
    exact Sampling.Cost.one _ _
  have p : 0 < Fintype.card F := by omega
  have le := scale_down pos scale p
  obtain ⟨L,large,size,price⟩ := transitive k data length p le.le tr
  have h := charge (c:=c) (t:=t) L large size (fun _ d => ih _ (d.trans_lt le))
  have lg := scaled_log p scale
  intro g hg
  apply (price _ hg).weaken
  rw [pow_add]
  apply Nat.mul_le_mul_left
  exact h.trans (Nat.pow_le_pow_right (by decide) (expense_mono _ _ (by omega)))

lemma budget_bound (pos : 1 ≤ t) (pay : t ≤ b) (le : b ≤ Nat.log 2 n) :
    (budget n t b+22300*bits n^2)*t ≤ 100000000*(b*(Nat.log 2 n)^2) := by
  have rt := rate_small (by unfold bits; omega : t ≤ bits n)
  have l : bits n ≤ 2*Nat.log 2 n := by unfold bits; omega
  have x : budget n t b*t ≤ 96000000*(b*(Nat.log 2 n)^2) := by
    have a := Nat.mul_le_mul (show b+1 ≤ 2*b by omega)
      (Nat.mul_le_mul (rt.trans (Nat.mul_le_mul_left 4 l)) l)
    unfold budget beginTime
    linarith only [a]
  have y := Nat.mul_le_mul (Nat.pow_le_pow_left l 2) pay
  rw [add_mul]
  linarith only [x,y,Nat.zero_le (b*(Nat.log 2 n)^2)]

lemma save_expense (pos : 1 ≤ t) (pay : t ≤ b) (le : b ≤ Nat.log 2 n) :
    budget n t b + (22300*bits n^2 + expense c t (Nat.log 2 n-b)) ≤
      expense c t (Nat.log 2 n) := by
  unfold expense
  rw [←add_assoc,←add_assoc]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [add_mul]
  apply (Nat.add_le_add (budget_bound pos pay le) (Nat.div_mul_le_self _ _)).trans
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (Cubic.save _ _ le)

lemma small_expense (c t : ℕ) (low : j ≤ 2^(256*t)) : c*j^3 ≤ expense c t j := by
  have h := Nat.pow_le_pow_left low 2
  rw [←pow_mul,show 256*t*2=512*t by ring] at h
  unfold expense
  rw [pow_succ j 2,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans (Nat.le_add_left _ _)

theorem worst_bound (k : Reference.Kohl) (data : DegreeBound 16) (length : CoarseLength) :
    ∃ c : ℕ, ∀ t ≥ 1, ∀ n ≥ 5, worst n ≤ 2^expense c t (Nat.log 2 n) := by
  obtain ⟨c,old⟩ := worst_cubic k data length (alternating_quotients k)
  refine ⟨c,?_⟩
  intro t pos n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro big
    by_cases low : Nat.log 2 n ≤ 2^(256*t)
    · exact (old _ big).trans (Nat.pow_le_pow_right (by decide) (small_expense c t low))
    have lo : 2^66 ≤ n := by
      have hi : 66 ≤ 2^(256*t) := (by decide : 66≤2^7).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 66≤Nat.log 2 n)).trans
        (Nat.pow_log_le_self _ (by omega))
    apply from_local length pos lo (by unfold bits; omega)
    intro b pay le
    exact ⟨_,smaller k data length (pos.trans pay) ih,save_expense pos pay
      (Nat.le_log_of_pow_le (by decide) le)⟩

theorem alternating (k : Reference.Kohl) (data : DegreeBound 16) (length : CoarseLength) :
    ∃ c : ℕ, ∀ t ≥ 1, ∀ j n : ℕ, 5 ≤ n → n ≤ 2^j → universal n (2^expense c t j) := by
  obtain ⟨c,h⟩ := worst_bound k data length
  refine ⟨c,fun t p j n big size P gen => (realise n P gen).weaken ?_⟩
  exact (h t p n big).trans (Nat.pow_le_pow_right (by decide)
    (expense_mono _ _ (log_cap size)))

theorem connected (k : Reference.Kohl) (data : DegreeBound 16) (length : CoarseLength) :
    ∃ c : ℕ, ∀ t ≥ 1, ∀ (F : Type) [Fintype F] [DecidableEq F] (P : Set (Perm F)),
      Connects P → Within P (2^(22300*bits (Fintype.card F)^2+expense c t (Nat.log 2 (Fintype.card F)))) := by
  obtain ⟨c,h⟩ := worst_bound k data length
  refine ⟨c,?_⟩
  intro t p F _ _ P tr
  by_cases zero : Fintype.card F = 0
  · intro g _
    have eq : g=1 := Perm.ext (fun _ => Fintype.card_le_one_iff.mp (by omega) _ _)
    rw [eq]
    exact Sampling.Cost.one _ _
  obtain ⟨L,large,size,price⟩ := transitive k data length (by omega) le_rfl tr
  have a := charge L large size (c:=c) (t:=t) (fun d _ => h t p d)
  intro g hg
  rw [pow_add]
  exact (price _ hg).weaken (Nat.mul_le_mul_left _ a)

end
end DFA.DiameterProof.Packing
