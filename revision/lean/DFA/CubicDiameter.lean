import DFA.CubicTransitive
import DFA.CubicPhases

/-!
# Closing the cubic diameter induction

For every phase b the total spent outside the recursive product is
at most O(b L²) bits, with L = 1 + floor(log₂ n). The product of
the smaller alternating degrees is at most n / 2^b.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Sampling Descent Verification Ranking
variable {N n m b c : ℕ}

lemma list_pos (L : List ℕ) (large : ∀ d ∈ L, 5 ≤ d) : 1 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (large _ List.mem_cons_self))
      (ih fun _ h => large _ (List.mem_cons_of_mem _ h))

lemma charge_product (L : List ℕ) (large : ∀ d ∈ L, 5 ≤ d) (size : L.prod ≤ m)
    (ih : ∀ d ≤ m, 5 ≤ d → worst d ≤ 2^(c*(Nat.log 2 d)^3)) :
    (L.map worst).prod ≤ 2^(c*(Nat.log 2 m)^3) := by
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
    have t := step tail le_rfl (fun e he => ih e (he.trans lm))
    rw [List.map_cons,List.prod_cons]
    apply (Nat.mul_le_mul a t).trans
    rw [←pow_add,←mul_add]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left
    have lg := (log_product (by omega : 0 < d) p).trans (Nat.log_mono_right size)
    apply le_trans _ (Nat.pow_le_pow_left lg 3)
    linarith [Nat.zero_le ((Nat.log 2 d)^2 * Nat.log 2 L.prod),
      Nat.zero_le (Nat.log 2 d * (Nat.log 2 L.prod)^2)]

lemma scaled_log (p : 0 < m) (size : 2^b*m ≤ n) :
    b + Nat.log 2 m ≤ Nat.log 2 n := by
  have h := (log_product (Nat.two_pow_pos b) p).trans (Nat.log_mono_right size)
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

lemma scale_down (pos : 1 ≤ b) (size : 2^b*m ≤ n) (lo : 0 < m) : m < n := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have r := (Nat.mul_le_mul_right m a).trans size
  omega

lemma local_from_smaller (k : Reference.Kohl) (data : DegreeBound 16)
    (length : PrimitiveLength) (pos : 1 ≤ b)
    (ih : ∀ d < n, 5 ≤ d → worst d ≤ 2^(c*(Nat.log 2 d)^3)) :
    LocalBound n b (2^(20300*bits n^2 + c*(Nat.log 2 n-b)^3)) := by
  intro F _ _ P scale tr
  by_cases zero : Fintype.card F=0
  · intro g _
    have eq : g=1 := Perm.ext (fun _ => Fintype.card_le_one_iff.mp (by omega) _ _)
    rw [eq]
    exact Sampling.Cost.one _ _
  have p : 0 < Fintype.card F := by omega
  have le := scale_down pos scale p
  obtain ⟨L,large,size,price⟩ := transitive k data length p le.le tr
  have h := charge_product (c:=c) L large size (fun _ d => ih _ (d.trans_lt le))
  have lg := scaled_log p scale
  intro g hg
  apply (price _ hg).weaken
  rw [pow_add]
  apply Nat.mul_le_mul_left
  apply h.trans
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

lemma save (k b : ℕ) (le : b ≤ k) : b*k^2 + (k-b)^3 ≤ k^3 := by
  have s := Nat.mul_le_mul_left (k-b) (Nat.pow_le_pow_left (Nat.sub_le k b) 2)
  rw [pow_succ' (k-b) 2,pow_succ' k 2]
  apply (Nat.add_le_add_left s _).trans
  rw [←Nat.add_mul,Nat.add_sub_of_le le]

lemma enough (big : 2 ≤ n) (large : 21000000 ≤ c) (pos : 1 ≤ b) (le : 2^b ≤ n) :
    reserve n b + (20300*bits n^2 + c*(Nat.log 2 n-b)^3) ≤ c*(Nat.log 2 n)^3 := by
  have l := (Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : n ≠ 0)).mp le
  have h : bits n ≤ 2*Nat.log 2 n := by unfold bits; omega
  have e : bits n^2 ≤ 4*(Nat.log 2 n)^2 := by
    apply (Nat.pow_le_pow_left h 2).trans
    rw [mul_pow,show 2^2=4 by decide]
  have u : 20300*bits n^2 ≤ 20300*bits n^2*b := Nat.le_mul_of_pos_right _ pos
  have q := Nat.mul_le_mul_right b e
  have a := Nat.mul_le_mul_right (b*(Nat.log 2 n)^2) large
  have f := Nat.mul_le_mul_left c (save _ _ l)
  unfold reserve
  linarith [Nat.zero_le (b*(Nat.log 2 n)^2)]

/-- This statement concerns all generating sets, with inverses allowed. -/
theorem worst_cubic (k : Reference.Kohl) (data : DegreeBound 16)
    (length : PrimitiveLength) (babai : AlternatingQuotients) :
    ∃ c : ℕ, ∀ n ≥ 5, worst n ≤ 2^(c*(Nat.log 2 n)^3) := by
  suffices h : ∀ N : ℕ, 2^66 ≤ N →
      ∃ c : ℕ, ∀ n ≥ 5, worst n ≤ 2^(c*(Nat.log 2 n)^3) from h _ le_rfl
  intro N ready
  let c := 21000000 + N^N
  refine ⟨c,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro big
    by_cases l : N ≤ n
    · apply cost_of_local babai (ready.trans l)
      intro b p le
      exact ⟨_,local_from_smaller k data length p ih,
        enough (by omega) (Nat.le_add_right _ _) p le⟩
    have r := log_pos (by omega : 2 ≤ n)
    exact (initial (show n ≤ N by omega) (by omega)).trans
      ((Nat.le_add_left _ 21000000).trans ((Nat.le_mul_of_pos_right c
        (Nat.pow_pos r : 0 < (Nat.log 2 n)^3)).trans Nat.lt_two_pow_self.le))

/-- The corresponding estimate with the radius indexed by a bit length. -/
def AlternatingDiameter (c : ℕ) :=
  ∀ n j : ℕ, 5 ≤ n → n ≤ 2^j → universal n (2^(c*(j+1)^3))

theorem alternating_diameter (k : Reference.Kohl) (data : DegreeBound 16)
    (length : PrimitiveLength) (babai : AlternatingQuotients) :
    ∃ c : ℕ, AlternatingDiameter c := by
  obtain ⟨c,h⟩ := worst_cubic k data length babai
  refine ⟨c,?_⟩
  intro n j big size P gen
  apply (realise n P gen).weaken
  exact (h n big).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((log_cap size).trans (Nat.le_succ _)) _)))


/-- Every transitive permutation group, with an arbitrary generating set. -/
theorem transitive_diameter (k : Reference.Kohl) (data : DegreeBound 16)
    (length : PrimitiveLength) (babai : AlternatingQuotients) :
    ∃ C : ℕ, ∀ (F : Type) [Fintype F] [DecidableEq F] (P : Set (Perm F)),
      Connects P → Within P (2^(C*bits (Fintype.card F)^3)) := by
  obtain ⟨c,h⟩ := worst_cubic k data length babai
  refine ⟨20300+c,?_⟩
  intro F _ _ P tr
  by_cases zero : Fintype.card F = 0
  · intro g _
    have eq : g=1 := Perm.ext (fun _ => Fintype.card_le_one_iff.mp (by omega) _ _)
    rw [eq]
    exact Sampling.Cost.one _ _
  obtain ⟨L,large,size,price⟩ := transitive k data length (by omega) le_rfl tr
  have a := charge_product L large size (c:=c) (fun d _ => h d)
  intro g hg
  apply (price _ hg).weaken
  apply (Nat.mul_le_mul_left _ a).trans
  rw [←pow_add,add_mul]
  apply Nat.pow_le_pow_right (by decide)
  have k := bits_pos (Fintype.card F)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right k (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end
end DFA.DiameterProof.Cubic
