import SWP.S01Separation.Endpoint
import SWP.S02Identities.PairTransport

/-! T3.2: a bounded common return with no stage selector. The chain and
    final list are existentially eliminated once, before the table binder. -/
namespace SWP
open Sweep ConcreteSweep Width Growth

namespace ReturnAssembly

def word (st : Stage Letter) (sl : SweepList st) : Word :=
  st.R ++ (sweepOf sl.moves ++ (Letter.x :: st.R))

private theorem length_estimate {st : Stage Letter} (sl : SweepList st)
    (hx : Letter.x ∈ st.letters) {M ell L : Nat}
    (hw : ∀ w, w ∈ st.A → w.length ≤ L) (hm : sl.moves.length = M)
    (hs : ∀ v, v ∈ sl.moves → v.length ≤ ell) :
    1 ≤ (word st sl).length ∧ (word st sl).length ≤ (2 + M * ell) * L := by
  unfold word
  rw [List.length_append, List.length_append]
  have sw := sweepOf_length_le sl.moves L ell
    (fun v hv w h => hw w (sl.movesInA v hv w h)) hs
  rw [hm, ← Nat.mul_assoc] at sw
  have last := hw _ (st.gR Letter.x hx)
  constructor
  · rw [List.length_cons, ← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.succ_le_succ (Nat.zero_le _)
  · have h := Nat.add_le_add (hw _ st.rIn) (Nat.add_le_add sw last)
    rw [Nat.add_comm (M * ell * L) L, ← Nat.add_assoc L L, ← Nat.two_mul L,
      ← Nat.add_mul 2 (M * ell) L] at h
    exact h

private theorem return_at_stage {q r : Nat} (hqr : q ≤ 2 ^ r)
    {st : Stage Letter} (sl : SweepList st) (chain : BinaryChainStage q (2*r) st)
    (good : ∀ t : Probability.StopLaw.IndexedTable (q*q) Letter,
      Probability.StopLaw.GoodAt st sl t) : CommonReturn q (word st sl) := by
  obtain ⟨letters,_,_,chains⟩ := chain
  have hx : Letter.x ∈ st.letters := by rw [letters]; exact List.Mem.head _
  have hy : Letter.y ∈ st.letters := by rw [letters]; exact List.Mem.tail _ (List.Mem.head _)
  intro t
  apply closedPair_table_return t (word st sl)
  apply closed_word_to_closedPair st sl Letter.x hx hx hy _ rfl
  intro p
  let u := codedTable t
  obtain ⟨cov,back⟩ := good u
  have doneSweep := final_sweep_concrete u st (q*q) (2*r) _ (chains u)
    (fun x => x) (fun _ _ h => h) (pair_count_lt_twos hqr) sl cov back
    (fun x => Act u x st.R) (pairEncode p)
  let z := Act u (Act u (pairEncode p) st.R) (sweepOf sl.moves)
  have tail : Path (Edge u st.A) z (Act u z (Letter.x :: st.R)) :=
    .step .here ⟨_,st.gR Letter.x hx,rfl⟩
  have closed : Closed (Edge u st.A) (Act u z (Letter.x :: st.R)) :=
    Closed.forward doneSweep tail
  apply pair_closed_of_codedTable t
  rw [← Act_codedTable_pair]
  rw [Act_append,Act_append]
  exact closed

/-- A direct bound for arbitrary degree, with one last sweep after 2r steps. -/
theorem finite {q r : Nat} (hq : 1 ≤ q) (hqr : q ≤ 2 ^ r) :
    ∃ W : Word, CommonReturn q W ∧ 1 ≤ W.length ∧
      W.length ≤ stageGrowthFactor (q*q) 2 ^ (2*r+1) := by
  obtain ⟨st,chain⟩ := exists_binary_chain_stage hq (2*r)
  obtain ⟨sl,hm,hs,_,good⟩ := binary_common_list_q hq st chain.1 chain.2.1
  have hx : Letter.x ∈ st.letters := by rw [chain.1]; exact List.Mem.head _
  obtain ⟨pos,le⟩ := length_estimate sl hx chain.2.2.1 hm hs
  refine ⟨word st sl,return_at_stage hqr sl chain good,pos,Nat.le_trans le ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm (_ ^ (2*r))]
  apply Nat.mul_le_mul_right
  rw [stageGrowthFactor_q]
  apply return_multiplier_le_wordGrowthFactor hq
  have hn : 1 ≤ q*q := Nat.mul_pos hq hq
  have hk : 1 ≤ stageAlphabetBound (q*q) 2 := Nat.le_trans (by decide : 1 ≤ 2+1) (Nat.le_add_right _ _)
  exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32768) (Nat.pow_pos hn)) (Nat.pow_pos hk))

private theorem cost {P b r : Nat} (hr : 1 ≤ r) (hp : P ≤ 2^(b*r)) :
    P^(2*r+1) ≤ QuasiBound (3*b) r := by
  refine Nat.le_trans (Nat.pow_le_pow_left hp _) ?_
  rw [← Nat.pow_mul]
  unfold QuasiBound
  apply pow_two_mono_exp
  have h : 2*r+1 ≤ 3*r := by
    have e := Nat.add_le_add_left hr (2*r)
    rw [← Nat.succ_mul 2 r] at e
    exact e
  refine Nat.le_trans (Nat.mul_le_mul_left (b*r) h) (Nat.le_of_eq ?_)
  rw [← Nat.mul_assoc (b*r) 3 r, Nat.mul_comm (b*r) 3,
    ← Nat.mul_assoc 3 b r, Nat.mul_assoc (3*b) r r]
end ReturnAssembly

/-- One absolute coefficient works at all degrees q between 1 and 2^r. -/
theorem shortReturns_up_to : ∃ C : Nat, ∀ q r : Nat, 1 ≤ q → 1 ≤ r → q ≤ 2^r →
    ∃ W : Word, CommonReturn q W ∧ 1 ≤ W.length ∧ W.length ≤ QuasiBound C r := by
  obtain ⟨d,c,h⟩ := binary_growth_coefficient
  refine ⟨3*(c+3*d),?_⟩
  intro q r hq hr hqr
  obtain ⟨W,ret,pos,le⟩ := ReturnAssembly.finite hq hqr
  exact ⟨W,ret,pos,Nat.le_trans le (ReturnAssembly.cost hr (h q r hr hqr))⟩

theorem shortReturns : ShortReturns := by
  obtain ⟨C,h⟩ := shortReturns_up_to
  exact ⟨C,1,fun r hr => h _ r (Nat.pow_pos (Nat.zero_lt_succ 1)) hr (Nat.le_refl _)⟩

theorem dyadicSeparation_of_permutations (hp : ShortPermutationIdentities) : DyadicSeparation :=
  dyadicSeparation_of_permutations_and_returns hp shortReturns
end SWP
