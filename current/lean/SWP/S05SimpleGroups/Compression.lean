import SWP.S05SimpleGroups.CompressionGrowth

/-! # Simultaneous generation and the length budget -/

namespace SWP.Compression
open SWP.PositiveWalk SWP.Sampling
open SWP.Probability (sumFin)
variable {n B a f N k t h : Nat} {G : FinGroup n} {S : Fin a → Fin n} {R : Fin f → Fin n}

/-- The growing list may contain repeats. Every unfinished span has
cardinality at least two to the number of batches already appended. -/
theorem rounds (F : Fin N → Evaluation a f B) (fit : N ≤ 2^t) (p : Nat) :
    ∃ xs : List (Trial a f), xs.length = p*(4*(B+1)*(t+1)) ∧
      (∀ x ∈ xs, x ∈ trials a f B) ∧
      ∀ i, (F i).Done xs ∨ 2^p ≤ coreCard ((F i).span xs) := by
  induction p with
  | zero =>
    refine ⟨[], (Nat.zero_mul _).symm, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    exact fun i => Or.inr (Counting.card_pos ((F i).subgroup []).1)
  | succ p ih =>
    obtain ⟨xs, len, sub, ok⟩ := ih
    obtain ⟨ys, ky, hy, good⟩ := batch F fit xs
    refine ⟨xs ++ ys,?_,?_,fun i => (F i).advance (good i) p (ok i)⟩
    · rw [List.length_append, len, ky, Nat.succ_mul p]
    · intro x hx
      exact (List.mem_append.mp hx).elim (sub x) (hy x)

/-- Any order budget B suffices, also when the groups are trivial,
the generating alphabet is empty or the relator list is empty. -/
theorem uniform (F : Fin N → Evaluation a f B) (fit : N ≤ 2^t) :
    ∃ xs : List (Trial a f), xs.length = B*(4*(B+1)*(t+1)) ∧
      (∀ x ∈ xs, x ∈ trials a f B) ∧
      ∀ i g, (F i).span xs g ↔ Closure (F i).G (F i).R g := by
  obtain ⟨xs,len,sub,ok⟩ := rounds F fit B
  exact ⟨xs,len,sub,fun i => ((F i).exact_span xs).mp ((F i).finish (ok i))⟩

theorem bound_batches (k t : Nat) :
    2*k^2*(4*(2*k^2+1)*(t+1)) = 8*k^2*(2*k^2+1)*(1+t) := by
  rw [Nat.add_comm t, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2*k^2) 4,
    ← Nat.mul_assoc 4 2]

theorem polynomial {b : Nat} (big : 2 ≤ k) (alphabet : a ≤ k^b) :
    32*(a+1)*(2*k^2+1)^5 ≤ k^(b+26) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have next (n : Nat) : k^n + 1 ≤ k^(n+1) := by
    rw [Nat.pow_succ]
    have h := Nat.add_le_add_left (show 1 ≤ k^n from Nat.pow_pos pos) (k^n)
    rw [← Nat.mul_two] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ big)
  have small := Nat.le_trans (Nat.add_le_add_right alphabet 1) (next b)
  have cube : 2*k^2 ≤ k^3 := by
    rw [Nat.mul_comm, Nat.pow_succ]
    exact Nat.mul_le_mul_left _ big
  have four : 2*k^2+1 ≤ k^4 := Nat.le_trans (Nat.add_le_add_right cube 1) (next 3)
  have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left big 5) small)
    (Nat.pow_le_pow_left four 5)
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
    Nat.add_comm 5, Nat.add_assoc, Nat.add_assoc] at up
  exact up

/-! ## Actual signed trial words and their cost -/

/-- Keep the spelling of every chosen relator, without reducing it. -/
def selected : (f : Nat) → (Fin f → SignedWord a) → Signature.Vec f → SignedWord a
  | 0, _, _ => []
  | f+1, W, v =>
    let w := selected f (fun i => W i.castSucc) (fun i => v i.castSucc)
    if v (Fin.last f) then w ++ W (Fin.last f) else w

theorem selected_value (G : FinGroup n) (S : Fin a → Fin n) (W : Fin f → SignedWord a)
    (v : Signature.Vec f) : evalWord G S (selected f W v) =
      subproduct G f (fun i => evalWord G S (W i)) v := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [selected, subproduct]
    dsimp only
    by_cases h : v (Fin.last f) = true
    · rw [ite_eq_left h, ite_eq_left h, CosetWords.eval_append, ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem selected_bound (W : Fin f → SignedWord a) (v : Signature.Vec f) :
    (selected f W v).length ≤ sumFin f (fun i => (W i).length) := by
  induction f with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    rw [selected, sumFin]
    dsimp only
    have earlier := ih (fun i => W i.castSucc) (fun i => v i.castSucc)
    by_cases h : v (Fin.last f) = true
    · rw [ite_eq_left h, List.length_append]
      exact Nat.add_le_add_right earlier _
    · rw [ite_eq_right h]
      exact Nat.le_trans earlier (Nat.le_add_right _ _)

def spell (W : Fin f → SignedWord a) (x : Trial a f) : SignedWord a :=
  let P := positiveToSigned x.1.1
  P ++ selected f W x.2 ++ CosetWords.inverse P

theorem spell_value (G : FinGroup n) (S : Fin a → Fin n)
    (W : Fin f → SignedWord a) (x : Trial a f) :
    evalWord G S (spell W x) = value G S (fun i => evalWord G S (W i)) x := by
  unfold spell
  dsimp only
  rw [CosetWords.eval_append, CosetWords.eval_append, CosetWords.eval_inverse,
    evalPositive_asSigned, selected_value]
  rfl

theorem spell_bound (W : Fin f → SignedWord a) (x : Trial a f) :
    (spell W x).length ≤ 2*x.1.1.length + sumFin f (fun i => (W i).length) := by
  unfold spell
  dsimp only
  rw [List.length_append, List.length_append, CosetWords.inverse_length,
    positiveToSigned_length, Nat.two_mul, Nat.add_assoc, Nat.add_comm (selected _ _ _).length,
    ← Nat.add_assoc]
  exact Nat.add_le_add_left (selected_bound W x.2) _

/-! ## One short generating list for every evaluation -/

theorem subproduct_congr (G : FinGroup n) {R T : Fin f → Fin n}
    (eq : ∀ i, R i = T i) (v : Signature.Vec f) :
    subproduct G f R v = subproduct G f T v := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [subproduct, subproduct]
    dsimp only
    rw [eq (Fin.last f), ih (fun i => eq i.castSucc)]

/-- Lemma 5.18. The integer t is specified by the two inequalities that
characterize the ceiling of the base-two logarithm of N. -/
theorem compression {b : Nat} (big : 2 ≤ k) (alphabet : a ≤ k^b) (nonempty : 0 < N)
    (F : Fin N → Evaluation a f (2*k^2)) :
    ∃ t, N ≤ 2^t ∧ 2^t < 2*N ∧ ∃ xs : List (Trial a f),
      xs.length = 8*k^2*(2*k^2+1)*(1+t) ∧
      (∀ x ∈ xs, x ∈ trials a f (2*k^2) ∧ x.1.1.length < k^(b+26)) ∧
      ∀ i g, (F i).span xs g ↔ Closure (F i).G (F i).R g := by
  obtain ⟨t,_,fit,small⟩ := Signature.ceil nonempty (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨xs,len,sub,all⟩ := uniform F fit
  refine ⟨t,fit,small,xs,len.trans (bound_batches k t),?_,all⟩
  exact fun x hx => ⟨sub x hx, Nat.lt_of_lt_of_le (length_bound (sub x hx)).1
    (polynomial big alphabet)⟩

/-- Evaluate actual signed spellings of the same relator words across groups.
The witness gives both the number of words and a length bound on each. -/
theorem words {b : Nat} (big : 2 ≤ k) (alphabet : a ≤ k^b) (nonempty : 0 < N)
    (F : Fin N → Evaluation a f (2*k^2)) (W : Fin f → SignedWord a)
    (given : ∀ i j, (F i).R j = evalWord (F i).G (F i).S (W j)) :
    ∃ t, N ≤ 2^t ∧ 2^t < 2*N ∧ ∃ l, l = 8*k^2*(2*k^2+1)*(1+t) ∧
      ∃ L : Fin l → SignedWord a,
        (∀ j, (L j).length ≤ 2*k^(b+26) + sumFin f (fun i => (W i).length)) ∧
        ∀ i g, Powers.Span (F i).G (fun j => evalWord (F i).G (F i).S (L j)) g ↔
          Closure (F i).G (F i).R g := by
  obtain ⟨t,fit,small,xs,len,sub,all⟩ := compression big alphabet nonempty F
  let L := fun j => spell W (xs.get j)
  refine ⟨t,fit,small,xs.length,len,L,?_,?_⟩
  · intro j
    have le := Nat.le_of_lt (sub _ (List.get_mem xs j)).2
    exact Nat.le_trans (spell_bound _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  · intro i g
    let E := F i
    let J := fun j => evalWord E.G E.S (L j)
    have same (j) : J j = E.letters xs j := by
      unfold J L Evaluation.letters
      rw [spell_value]
      unfold value
      exact congrArg (conjugate E.G _) (subproduct_congr E.G (fun r => (given i r).symm) _)
    refine Iff.trans ?_ (all i g)
    constructor
    · rintro ⟨v,rfl⟩
      apply Powers.word_in (S := J) (E.subgroup xs) _ v
      intro j
      rw [same]
      exact Powers.in_span _ _ _
    · rintro ⟨v,rfl⟩
      apply Powers.word_in (S := E.letters xs) (Powers.span_subgroup _ J) _ v
      intro j
      rw [← same]
      exact Powers.in_span _ _ _

end SWP.Compression
