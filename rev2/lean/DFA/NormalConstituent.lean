import DFA.LengthTiling

/-!
# Faithful constituents and the centralizer of a normal subgroup
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Subgroup

lemma faithful_piece (h : ∀ K, Carrier ρ N K → K=⊥)
    (p : Piece (ρ.comp N.subtype) W) :
    Injective p.stable.action := by
  let q := p.stable.action.toHomUnits
  let K := q.ker.map N.subtype
  have norm : N≤K.normalizer := by
    have a := Descent.norm_image N.subtype
      (show (⊤ : Subgroup N) ≤ q.ker.normalizer from le_normalizer_of_normal)
    rwa [← MonoidHom.range_eq_map,range_subtype] at a
  have part : W≤space ρ K := by
    intro v hv
    apply fixed_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    have eq : p.stable.action x=1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
    exact congrArg Subtype.val (congrArg (fun w : End F W => w ⟨v,hv⟩) eq)
  have zero := h K ⟨map_subtype_le _,norm,
    fun e => p.live (bot_unique (part.trans e.le))⟩
  have inj : Injective q :=
    (MonoidHom.ker_eq_bot_iff q).mp (Subgroup.map_injective N.subtype_injective
      (zero.trans (Subgroup.map_bot _).symm))
  exact fun _ _ e => inj (Units.ext e)

lemma Sound.faithful [N.Normal] (h : Sound ρ) (p : Piece (ρ.comp N.subtype) W) :
    Injective p.stable.action := faithful_piece (h N inferInstance) p

/-- Conjugation of a normal subgroup by the whole ambient group. -/
def action (N : Subgroup G) [N.Normal] : G →* MulAut N :=
  N.normalizerMonoidHom.comp ((MonoidHom.id G).codRestrict N.normalizer
    (fun x => le_normalizer_of_normal (mem_top x)))

lemma action_one (N : Subgroup G) [N.Normal] {x : G} :
    action N x=1 ↔ x∈centralizer (N : Set G) := by
  let a : N.normalizer := ⟨x,le_normalizer_of_normal (mem_top _)⟩
  change N.normalizerMonoidHom a=1 ↔ _
  rw [←MonoidHom.mem_ker,normalizerMonoidHom_ker]
  rfl

lemma central_ker (N : Subgroup G) [N.Normal] :
    (action N).ker = centralizer (N : Set G) :=
  Subgroup.ext (fun _ => (MonoidHom.mem_ker.trans (action_one N)))

lemma action_norm (N : Subgroup G) [N.Normal] : (centralizer (N : Set G)).Normal := by
  rw [←central_ker]
  infer_instance

lemma cyclic_aut (A : Type) [Group A] [Finite A] [IsCyclic A] :
    Nat.card (MulAut A)≤Nat.card A := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=A)
  apply Nat.card_le_card_of_injective (fun f : MulAut A => f g)
  intro f k e
  apply MulEquiv.ext
  intro a
  obtain ⟨m,rfl⟩ := hg a
  change f (g^m)=k (g^m)
  rw [map_pow,map_pow,show f g=k g from e]

lemma by_cyclic [Finite G] (N : Subgroup G) [N.Normal] [IsCyclic N] :
    price (action N) ≤ Nat.log 2 (Nat.card N) := by
  apply (by_order _).trans
  exact Nat.log_mono_right ((Nat.card_le_card_of_injective _
    (action N).range.subtype_injective).trans (cyclic_aut N))

lemma log_sq (n : ℕ) : (Nat.log 2 n)^2 ≤ 3*n := by
  by_cases z : n=0
  · simp [z]
  apply le_trans _ (Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 2 z))
  generalize Nat.log 2 n=m
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases l : m<3
    · interval_cases m <;> decide
    rw [pow_succ 2 m]
    nlinarith [Nat.mul_le_mul_right m (show 3≤m by omega)]

end
end DFA.Revision.Composition
