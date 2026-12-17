import DFA.ModelSize
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Trace one in a quadratic finite field

The Frobenius on a field of order q² moves some element since a
nonzero polynomial of degree q has at most q roots. We normalize
such an element to have trace one, even in characteristic two.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {K L : Type} [Field K] [Field L] {q : ℕ} {σ : L →+* L}

lemma trace_one (inv : Involutive σ) (moved : ∃ x, σ x ≠ x) :
    ∃ b : L, b+σ b=1 ∧ b≠σ b := by
  obtain ⟨x,hx⟩ := moved
  have step : ∃ y, σ y≠y ∧ y+σ y≠0 := by
    by_cases nz : x+σ x=0
    · refine ⟨x+1,by simpa using hx,?_⟩
      simp only [map_add,map_one]
      intro bad
      have bad' : (1:L)+1 = 0 := by
        rwa [add_add_add_comm, nz, zero_add] at bad
      apply hx
      have eq : x+x=0 := by
        simpa only [add_mul,one_mul,zero_mul] using congrArg (fun t => t*x) bad'
      exact add_left_cancel (nz.trans eq.symm)
    exact ⟨x,hx,nz⟩
  obtain ⟨y,hy,nz⟩ := step
  have same : σ (y/(y+σ y)) = σ y/(y+σ y) := by
    rw [map_div₀,map_add,inv,add_comm (σ y)]
  refine ⟨y/(y+σ y),?_,?_⟩
  · rw [same, ← add_div, div_self nz]
  rw [same]
  exact fun h => hy ((div_left_inj' nz).mp h.symm)

open Polynomial in
lemma moved_element [Fintype L] (lo : 2≤q) (card : Fintype.card L=q^2)
    (frob : ∀ x, σ x=x^q) : ∃ x, σ x ≠ x := by
  by_contra! all
  let F : L[X] := X^q-X
  have ne : F ≠ 0 := by
    intro h
    have a : (X : L[X])^q=X := sub_eq_zero.mp h
    have b := congrArg natDegree a
    rw [natDegree_X_pow,natDegree_X] at b
    omega
  have covers : F.roots.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    rw [Multiset.mem_toFinset,mem_roots ne]
    change eval a F = 0
    simp only [F,eval_sub,eval_pow,eval_X,← frob,all,sub_self]
  have size := (Multiset.toFinset_card_le F.roots).trans (card_roots' F)
  have deg := natDegree_sub_le ((X : L[X])^q) X
  rw [natDegree_X_pow,natDegree_X,max_eq_left (by omega : 1≤q)] at deg
  rw [covers,Finset.card_univ,card] at size
  have : q^2≤q := size.trans deg
  nlinarith

lemma frobenius_involution [Fintype L] (card : Fintype.card L=q^2)
    (frob : ∀ x, σ x=x^q) : Involutive σ := by
  intro x
  rw [frob,frob,← pow_mul,← sq]
  exact subfield_fixed card (RingHom.id L) x

/-- The skew-Hermitian matrices obtained from arbitrary base field matrices. -/
def skew {I : Type} (e : K →+* L) (σ : L →+* L) (b : L) (A : Matrix I I K) :=
  b • A.map e - σ b • (A.map e)ᵀ

lemma skew_injective {I : Type} (e : K →+* L) {b : L}
    (tr : b+σ b=1) (diff : b≠σ b) : Injective (skew (I:=I) e σ b) := by
  intro A B h
  ext i j
  apply e.injective
  have m (i j : I) : b*e (A i j) - σ b*e (A j i) = b*e (B i j) - σ b*e (B j i) :=
    congrArg (fun M => M i j) h
  apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
  calc
    _ = b*(b*e (A i j) - σ b*e (A j i)) + σ b*(b*e (A j i) - σ b*e (A i j)) := by
      linear_combination - (b-σ b)*e (A i j)*tr
    _ = b*(b*e (B i j) - σ b*e (B j i)) + σ b*(b*e (B j i) - σ b*e (B i j)) := by
      rw [m,m j i]
    _ = _ := by linear_combination (b-σ b)*e (B i j)*tr

end
end DFA.Verification.Models
