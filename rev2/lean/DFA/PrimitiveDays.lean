import DFA.EpochBudget

/-!
# The primitive case of the epoch estimate

Use the permutation of socle components in the reduced quotient.
The only recursive call is on that permutation. The components
are handled in parallel, then one solvable sweep kills the radical.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Socle Descent Assembly DiameterProof Schedule

variable {P G : Type} [Group P] [Group G] {H : ℕ → Subgroup P}
    {n m r t i j : ℕ} {U : Subgroup (Sym n)}

def Clears (H : ℕ → Subgroup P) (t m : ℕ) :=
  ∀ j, ∀ f : H j →* Sym m, Gone H j (days t m) f

lemma from_section [Fintype G] (π : U →* G) (sur : Surjective π) (a : Pieces G) (hit : n≤2^i) :
    Listed r i a.val ∧ Fintype.card a.val≤2^(bits n*n) := by
  haveI : IsSimpleGroup a.val := a.property.simple
  let A := a.val.comap π
  let q := U.subtype.comp A.subtype
  have onto : Surjective (π.subgroupComap a.val) := by
    intro x
    obtain ⟨u,h⟩ := sur x.val
    have hu : u∈A := by change π u∈a.val; rw [h]; exact x.property
    exact ⟨⟨u,hu⟩,Subtype.ext h⟩
  have inj := U.subtype_injective.comp A.subtype_injective
  obtain ⟨K,ne,l⟩ := section_index q inj _ onto
  refine ⟨.inr ⟨K,ne,l.trans hit⟩,?_⟩
  apply (Fintype.card_le_of_surjective _ onto).trans
  apply (Fintype.card_le_of_injective q inj).trans
  rw [pow_mul]
  exact (perm_size n).trans (Nat.pow_le_pow_left (bits_up n).le _)

namespace Schedule
variable (C : Schedule r t H)
include C

theorem reduced [Fintype G] (out : OuterBound) (π : U →* G) (sur : Surjective π)
    (red : Reduced G) (f : H j →* G) (sub : Below ⊤ f.range)
    (count : Fintype.card (Pieces G)≤128*bits n) (big : 2*t≤Nat.log 2 n)
    (up : n≤2^r) (ih : ∀ d<n, Clears H t d) :
    Gone H j (steps t n-1) f := by
  have lim := log_cap up
  obtain ⟨i,fit,lev⟩ := cover_scale C.pos (by omega : t≤Nat.log 2 n)
  have room : level t i ≤ 2*(r+1) := by omega
  have hit : n≤2^level t i := (bits_up n).le.trans (Nat.pow_le_pow_right (by decide) fit)
  let m := Fintype.card (Pieces G)
  obtain ⟨less,total⟩ := allowance C.large big count lev
  have first : Lands H j (days t m) f (arrange G).ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (ih m less j ((arrange G).comp f) x hx)
  apply C.extend _ (Nat.le_sub_of_add_le total)
  apply C.done first
  intro x hx
  apply jointly_faithful red
  intro a
  haveI : IsSimpleGroup a.val := a.property.simple
  obtain ⟨listed,size⟩ := from_section (r:=r) π sur a hit
  have budget : outerBits n ≤ 64*(r+1) := by unfold outerBits bits; omega
  exact C.automorphism out budget size (order_room n) (a.property.nonabelian red)
    listed room (onPiece a) (covers_inners a) (C.land first) (C.sub sub first) x hx

theorem primitive (len : CoarseLength) (out : OuterBound)
    (prim : Primitive U.subtype) (big : 2*t≤Nat.log 2 n) (up : n≤2^r)
    (ih : ∀ d<n, Clears H t d) (f : H j →* U) (sub : Below ⊤ f.range) :
    Gone H j (steps t n) f := by
  have lo : 2≤n := by
    have := C.pos
    by_contra! h
    have l := Nat.log_mono_right (b:=2) (show n≤1 by omega)
    rw [Nat.log_one_right] at l
    omega
  obtain ⟨c,cap,series⟩ := len n U lo prim
  obtain ⟨G,_,_,π,sur,red,sol⟩ := Socle.quotient U
  obtain ⟨a,le,qseries⟩ := series.image π sur
  have count : Fintype.card (Pieces G)≤128*bits n :=
    (components_le red qseries).trans (le.trans (cap.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  have before := C.reduced out π sur red (π.comp f) (sub.project _ sur) count big up ih
  have first : Lands H j (steps t n-1) f π.ker :=
    fun x hx => MonoidHom.mem_ker.mpr (before x hx)
  have chain : Below ⊤ π.ker.subtype.range := by
    rw [Subgroup.range_subtype]
    exact .step .same le_top Subgroup.le_normalizer_of_normal
  obtain ⟨b,l,sk⟩ := sub_series series _ π.ker.subtype_injective chain
  have room : b≤radical r := by unfold radical; have := log_cap up; omega
  have last : Gone H (j+(steps t n-1)) 1 (C.land first) :=
    (C.basic _).sol _ _ room sk _
  apply C.extend (C.done first last)
  exact (Nat.sub_add_cancel (Nat.le_add_right (1:ℕ) _)).le

end Schedule
end
end DFA.Revision
