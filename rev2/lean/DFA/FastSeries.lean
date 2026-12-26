import DFA.LastRange

/-!
# Simultaneous descent for groups of bounded logarithmic order

One round takes commutators and removes every nonabelian simple
quotient. In reduced groups this costs logarithmic time in the
number of components plus logarithmic time in the outer order.
The solvable kernel is handled on the natural linear space. No relation
between different projection kernels is needed in this argument.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Descent Socle Sampling Phases Assembly

/-- A bound on the solvable subgroups of a single ambient group.
It will be proved by halving a faithful representation. -/
def SolubleParts (G : Type) [Group G] (L : ℕ) :=
  ∀ T : Type, ∀ [Group T] [IsSolvable T], ∀ f : T →* G, Injective f →
    derivedSeries T (512*gain L^2)=⊥

variable {G P T : Type} [Group G] [Group P] [Group T] {H : ℕ → Subgroup P}
  {t i k n L c : ℕ}

structure Rapid (H : ℕ → Subgroup P) : Prop where
  calendars : ∀ r, Calendar r H
  derived : ∀ j, H (j+1) ≤ ⁅H j,H j⁆

namespace Rapid
variable (h : Rapid H)
include h

lemma descend (f : H t →* G) (n : ℕ) : ∀ x : H t, x.val∈H (t+n) → f x ∈ derivedSeries G n := by
  induction n with
  | zero => exact fun _ _ => Subgroup.mem_top _
  | succ n ih =>
    intro x hx
    have le := Subgroup.commutator_mono
      (show (H (t+n)).subgroupOf (H t) ≤ (derivedSeries G n).comap f from
        fun y hy => ih y hy)
      (show (H (t+n)).subgroupOf (H t) ≤ (derivedSeries G n).comap f from
        fun y hy => ih y hy)
    have mem : x ∈ ⁅(H (t+n)).subgroupOf (H t),(H (t+n)).subgroupOf (H t)⁆ := by
      have inc := (h.calendars 0).dec (Nat.le_add_right t n)
      have e : x.val ∈ (⁅(H (t+n)).subgroupOf (H t),(H (t+n)).subgroupOf (H t)⁆ :
          Subgroup (H t)).map (H t).subtype := by
        rw [Subgroup.map_commutator,Subgroup.map_subgroupOf_eq_of_le inc]
        exact h.derived _ hx
      obtain ⟨u,hu,eq⟩ := e
      exact (Subtype.ext eq : u=x) ▸ hu
    have a := Subgroup.map_mono (f:=f) le
    rw [Subgroup.map_commutator _ _ f,Subgroup.map_commutator _ _ f] at a
    have b := Subgroup.commutator_mono
      (Subgroup.map_comap_le f (derivedSeries G n)) (Subgroup.map_comap_le f (derivedSeries G n))
    rw [derivedSeries_succ]
    apply b
    rw [← Subgroup.map_commutator] at a
    exact a ⟨x,mem,rfl⟩

theorem permutations (length : CoarseLength) (n : ℕ) : LongClears H 7 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let C := h.calendars n.factorial
    by_cases tiny : n≤1
    · exact fun t f => C.extend (small_degree tiny t f) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have lo : 2≤n := by omega
    intro t f
    let U := f.range
    have split : Reduces U n → Gone H t (longTime 7 n) f :=
      fun red => from_range f (reduce_multiple C ih red t f.rangeRestrict)
    by_cases prim : Primitive U.subtype
    · obtain ⟨k,b,series⟩ := length n U lo prim
      apply from_range f
      have sub : Below ⊤ f.rangeRestrict.range := by
        rw [MonoidHom.range_eq_top_of_surjective _ f.rangeRestrict_surjective]
        exact .same
      have cap : Fintype.card U≤2^(64*(n.factorial+1)) := by
        apply (Fintype.card_le_of_injective _ U.subtype_injective).trans
        rw [Fintype.card_perm,Fintype.card_fin]
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have pos := Nat.le_log_of_pow_le (by decide : 1<2) (by simpa using lo : 2^1≤n)
      apply C.extend (factor_steps C series cap f.rangeRestrict sub)
      unfold longTime timeFor
      omega
    apply split
    by_cases tr : Transitive U.subtype
    · exact imprimitive U.subtype_injective tr (by by_contra no; exact prim ⟨tr,no⟩)
    exact intransitive lo U.subtype_injective tr

theorem automorphisms [Fintype T] [IsSimpleGroup T] (out : OuterBound)
    (na : Nonabelian T) (cap : Fintype.card T≤2^L) (g : G →* MulAut T)
    (incl : MulAut.conj.range≤g.range) (f : H t →* G) (sub : Below ⊤ f.range) :
    Gone H t (2*(gain L+1)+1) (g.comp f) := by
  obtain ⟨O,_,_,bound,p,ker⟩ := out _ na _ cap
  let q := p.comp g
  have size : Fintype.card q.range ≤ 2^(gain L+1) := by
    apply (Fintype.card_le_of_injective _ q.range.subtype_injective).trans
    rw [pow_succ']
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.le_succ L |>.trans
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le))
  let C := h.calendars L
  have hit := order_steps C (show gain L+1≤64*(L+1) by have := gain_le L; omega)
    size (q.rangeRestrict.comp f) (sub.project _ q.rangeRestrict_surjective)
  let a := C.after f (2*(gain L+1))
  have inner (x : H (t+2*(gain L+1))) : g (a x)∈MulAut.conj.range := by
    have e := hit (Subgroup.inclusion (C.dec (Nat.le_add_right _ _)) x) x.property
    exact ker (MonoidHom.mem_ker.mpr (congrArg Subtype.val e))
  obtain ⟨v,chain,eq⟩ := pull_inside (C.image sub (2*(gain L+1))) g MulAut.conj
    (faithful_conjugation na) incl inner
  have done := C.between (Nat.zero_le _) (t+2*(gain L+1)) T
    (cap.trans (Nat.pow_le_pow_right (by decide) (by unfold orderLimit; omega))) v chain
  apply C.join
  intro x hx
  change g (a x)=1
  rw [← eq x,done x hx,map_one]

theorem reduced [Fintype G] (length : CoarseLength) (out : OuterBound)
    (red : Reduced G) (cap : Fintype.card G ≤ 2^L)
    (f : H t →* G) (sub : Below ⊤ f.range) : Gone H t (133*gain L) f := by
  let C := h.calendars 0
  have hit := h.permutations length _ t ((arrange G).comp f)
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((piece_count red).trans cap)
  have l := Nat.log_mono_right (b:=2) (le.trans (by omega : L≤L+1))
  have before : Gone H t (128*gain L) ((arrange G).comp f) := by
    apply C.extend hit
    unfold longTime timeFor gain
    omega
  apply C.extend (a:=128*gain L+(2*(gain L+1)+1)) _ (by have := gain_pos L; omega)
  apply C.land_join before
  intro x hx
  apply jointly_faithful red
  intro a
  haveI : IsSimpleGroup a.val := a.property.simple
  have size := (Fintype.card_le_of_injective _ a.val.subtype_injective).trans cap
  exact h.automorphisms out (a.property.nonabelian red) size (onPiece a) (covers_inners a)
    (C.land before) (C.land_subnormal sub before) x hx

theorem bounded [Fintype G] (length : CoarseLength) (out : OuterBound) (sol : SolubleParts G L)
    (cap : Fintype.card G ≤ 2^L) (f : H t →* G) (sub : Below ⊤ f.range) :
    Gone H t (645*gain L^2) f := by
  obtain ⟨Q,_,_,p,onto,red,solv⟩ := Socle.quotient G
  let C := h.calendars 0
  have hit := h.reduced length out red ((Fintype.card_le_of_surjective p onto).trans cap)
    (p.comp f) (sub.project _ onto)
  apply C.extend (a:=133*gain L+512*gain L^2)
  · apply C.land_join hit
    intro x hx
    have m := h.descend (C.land hit) _ x hx
    rw [sol p.ker p.ker.subtype p.ker.subtype_injective] at m
    exact Subgroup.mem_bot.mp m
  nlinarith [gain_pos L]


end Rapid
end
end DFA.Revision.Series
