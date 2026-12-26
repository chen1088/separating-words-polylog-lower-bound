import SWP.S02Identities.ShortReturns
import SWP.S02Identities.IdentityLengths

namespace SWP
open Growth

/-- A shortest permutation identity has nonzero common length. -/
theorem hS_pos (q : Nat) : 1 ≤ hS q := by
  obtain ⟨u,v,h,hu,hv⟩ := (hS_spec q).1
  rw [← hu] at hv ⊢
  cases u with
  | cons a u => exact Nat.zero_lt_succ _
  | nil =>
    cases v with
    | nil => exact (h.1 rfl).elim
    | cons b v => cases hv

theorem identityBudget_iff_hT (q n : Nat) : IdentityBudget q n ↔ hT q ≤ n := by
  constructor
  · rintro ⟨u,v,h,he,hn⟩
    exact Nat.le_trans ((hT_spec q).2 u v h he) hn
  · intro h
    obtain ⟨u,v,hid,hu,hv⟩ := (hT_spec q).1
    exact ⟨u,v,hid,hu.trans hv.symm,Nat.le_trans (Nat.le_of_eq hu) h⟩

theorem transfer_factor {q : Nat} {W : Word} (h : CommonReturn q W) :
    hT q ≤ (2*W.length+1)*hS q := by
  obtain ⟨u,v,hid,hu,hv⟩ := (hS_spec q).1
  have eq : (code W u).length = (code W v).length := by
    rw [code_length,code_length,hu,hv]
  have le := (hT_spec q).2 _ _ (transfer h.letters hid) eq
  rw [code_length, hu] at le
  refine Nat.le_trans le ?_
  have hw := Nat.mul_le_mul_left W.length (hS_pos q)
  rw [Nat.mul_one] at hw
  rw [Nat.mul_comm (hS q), Nat.two_mul, Nat.add_assoc W.length W.length 1,
    Nat.add_mul W.length (W.length+1)]
  exact Nat.add_le_add_right hw _

/-- Lemma 2.2, all-degree integer form. There is a single coefficient
    independent of q and the choice of dyadic upper scale r. -/
theorem quantitative_transfer : ∃ C : Nat, ∀ q r : Nat,
    1 ≤ q → 1 ≤ r → q ≤ 2^r → hT q ≤ QuasiBound C r * hS q := by
  obtain ⟨B,h⟩ := shortReturns_up_to
  refine ⟨B+B+1+1,?_⟩
  intro q r hq hr hqr
  obtain ⟨W,ret,_,le⟩ := h q r hq hr hqr
  refine Nat.le_trans (transfer_factor ret) (Nat.mul_le_mul_right _ ?_)
  rw [Nat.two_mul]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add le le)
    (quasiBound_add_le hr)) 1) (quasiBound_succ_le hr)

theorem shortIdentities_of_permutations (h : ShortPermutationIdentities) : ShortIdentities :=
  shortIdentities_of_permutations_and_returns h shortReturns
end SWP
