import DFA.ChiefPieces

/-!
# Charging an action on a product of simple groups

Permute the components, then act on them separately. We only
count the image on this product.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Socle Subgroup Finset Equiv
variable {Q : Type} [Group Q] {s : Finset (Pieces Q)}
    {B : Subgroup Q} {n d : ℕ}

namespace invariant
variable (h : invariant s)

def permutation (h : invariant s) : Q →* Perm ↥s :=
  Descent.onPart (permute Q) (fun a => a∈s)
    (Descent.stable_of_forward fun g a ha => h g a ha)

lemma st (x : Q) : x∈h.permutation.ker ↔ ∀ a : s, x∈a.val.val.normalizer := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro e a
    exact (move_eq _ _).mp (congrArg (fun i : s => i.val.val) (Equiv.congr_fun e a))
  intro norm
  exact Perm.ext fun a => Subtype.ext (Subtype.ext ((move_eq _ _).mpr (norm a)))

lemma inside (a : s) : a.val.val≤h.permutation.ker := by
  intro x hx
  apply (h.st _).mpr
  intro b
  by_cases e : a.val.val=b.val.val
  · exact le_normalizer (e ▸ hx)
  exact central_normalizes (a.val.property.comm b.val.property e) le_rfl hx

def localAction (h : invariant s) (a : s) : h.permutation.ker →* MulAut a.val.val :=
  a.val.val.normalizerMonoidHom.comp (Subgroup.inclusion (fun x hx => (h.st x).mp hx a))

lemma inner (a : s) : Reference.inner a.val.val ≤ (h.localAction a).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h.inside a x.property⟩,MulEquiv.ext fun _ => Subtype.ext rfl⟩

lemma fixes (a : s) (x : h.permutation.ker) (e : h.localAction a x=1) :
    x.val∈centralizer (a.val.val : Set Q) := by
  let y : a.val.val.normalizer := ⟨x.val,(h.st _).mp x.property a⟩
  change a.val.val.normalizerMonoidHom y=1 at e
  rw [←MonoidHom.mem_ker,normalizerMonoidHom_ker] at e
  exact e

lemma quiet [B.Normal] (eq : generated s=B) (x : h.permutation.ker)
    (e : ∀ a : s, h.localAction a x=1) : action B x.val=1 := by
  have le : generated s ≤ centralizer {x.val} := by
    apply Finset.sup_le
    intro a ha y hy
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    exact (mem_centralizer_iff.mp (h.fixes ⟨a,ha⟩ x (e _)) _ hy).symm
  apply (action_one B).mpr
  apply mem_centralizer_iff.mpr
  intro z hz
  exact (mem_centralizer_iff.mp (le (eq.ge hz)) _ rfl).symm

include h in
theorem cost [B.Normal] [Finite Q] (eq : generated s=B) (r : rich s)
    (k : Reference.Kohl) (ih : Smaller n) (less : s.card<n)
    (pos : 1≤d) (sz : Nat.card Q≤2^(d^2)) :
    price (action B) ≤ 12*s.card + s.card*(2*Nat.log 2 d+3) := by
  apply (after h.permutation _).trans
  apply Nat.add_le_add
  · have b := ih.action h.permutation (by rwa [Fintype.card_coe])
    rw [Fintype.card_coe] at b
    omega
  · apply le_trans (joint univ h.localAction _ (fun x a =>
      h.quiet eq x (fun i => a i (mem_univ i))))
    have le (a : s) : price (h.localAction a) ≤ 2*Nat.log 2 d+3 := by
      haveI := a.val.property.simple
      exact (automorphism _ (h.inner a)).trans (by_square k (r _ a.property) pos
        ((Nat.card_le_card_of_injective _ a.val.val.subtype_injective).trans sz))
    apply le_trans (sum_le_sum (fun a _ => le a))
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe]

end invariant

end
end DFA.Revision.Composition
