import DFA.ReducedQuotient
import DFA.AffineAction
import DFA.QuotientBlocks

/-!
# A logarithmic bound for an alternating quotient with transitive kernel

This weaker form of Babai's estimate suffices for the orbit correction.
The only literature input here is Kohl's bound for outer automorphism groups.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Function Equiv Subgroup Descent Verification Sampling Factors

variable {F : Type} [Fintype F] [DecidableEq F]

theorem finite_quotient (koh : Reference.Kohl) (n : ℕ) (pos : 0<n)
    (U : Subgroup (Sym n)) (p : U →* alternatingGroup F)
    (s : Surjective p) (tr : Factors.Tracks U.subtype p) :
    Fintype.card F ≤ 16*bits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! big
    have bp := bits_pos n
    haveI := Alt.alt_simple (E:=F) (by omega)
    have na := Alt.alt_nonab (E:=F) (by omega)
    have low : 2≤n := by
      by_contra! small
      have h := (Nat.card_le_card_of_surjective _ s).trans
        (Nat.card_le_card_of_injective _ U.subtype_injective)
      have m : n=1 := by omega
      rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin,m,Nat.factorial_one] at h
      have a := alt_large big
      rw [m,one_mul] at a
      rw [m] at bp
      omega
    by_cases imp : HasBlocks U.subtype
    · obtain ⟨k,a,b,V,q,t,w⟩ := shrink na s tr U.subtype_injective imp
      have l : bits k ≤ bits n := Nat.succ_le_succ (Nat.log_mono_right b.le)
      exact (not_le_of_gt big) ((ih k b a V q t w).trans (Nat.mul_le_mul_left _ l))
    have prim := Reference.standard_primitive (show Primitive U.subtype from ⟨tr.trans,imp⟩)
    have action : transitive p.ker := tr
    let x : Fin n := ⟨0,by omega⟩
    apply not_le_of_gt big
    by_cases red : Socle.Reduced U
    · exact reduced_bound koh prim red s action x
        ⟨⟨1,by omega⟩,fun e => by
          have k : (0:ℕ)=1 := congrArg Fin.val e
          contradiction⟩
    exact Affine.affine_bound prim red s action x (by omega)

/-- Corollary of the direct argument, in the form used by the lift. -/
theorem alternating_quotients (koh : Reference.Kohl) : AlternatingQuotients := by
  intro X E _ _ _ _ U p s tr
  let r := number U.subtype
  have le : r.ker ≤ p.ker := by
    intro g hg
    have e : g.val=1 := (number_one _ _).mp hg
    have z : g=1 := Subtype.ext e
    exact z.symm ▸ p.ker.one_mem
  obtain ⟨v,sv,e⟩ := factors s le
  have t : Factors.Tracks r p := numbered (f:=U.subtype) tr
  apply finite_quotient koh (Fintype.card X) Fintype.card_pos r.range v sv
  intro x y
  obtain ⟨g,h,w⟩ := t x y
  exact ⟨r.rangeRestrict g,(e g).trans h,w⟩

end
end DFA.DiameterProof.Cubic
