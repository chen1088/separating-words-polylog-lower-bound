import DFA.LinearTiling

/-!
# Composition length on a direct sum of simple submodules
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Finset
variable {n d : ℕ}

/-- A reserve of twelve units per summand pays for permuting the labels. -/
def LinearGoal (F : Type) [Field F] (n d : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (X : Type) [AddCommGroup X] [Module F X]
    [Finite X] [Nontrivial X], finrank F X=d → Nat.card X≤n →
    ∀ r : H →* End F X, Injective r → Irred r → len H + 12 ≤ 127*Nat.log 2 (Nat.card X)

lemma by_image [Finite G] [Finite V] [Nontrivial V] (ih : LinearGoal F n (finrank F V))
    (cap : Nat.card V≤n) (irr : Irred ρ) :
    price ρ.toHomUnits + 12 ≤ 127*Nat.log 2 (Nat.card V) := by
  let R := ρ.toHomUnits.range
  let p := (Units.coeHom (End F V)).comp R.subtype
  have inj : Injective p := fun _ _ h => Subtype.ext (Units.ext h)
  apply ih R V rfl cap p inj
  exact fun W st => irr W (fun x => st (ρ.toHomUnits.rangeRestrict x))

lemma big_card (V : Type) [Finite V] [Nontrivial V] : 2≤Nat.card V := by
  letI := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma vector_bound (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V] :
    2^finrank F V ≤ Nat.card V := by
  rw [Module.natCard_eq_pow_finrank (K:=F)]
  exact Nat.pow_le_pow_left (big_card F) _

variable [N.Normal] {s : Finset (Tile ρ N)}

lemma Tile.proper (t : Tile ρ N) (inj : Injective ρ) : t.W≠⊤ := by
  intro e
  apply t.i.property.ne
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply inj
  rw [map_one]
  exact LinearMap.ext (fun v => fixed_iff.mp (t.inside (e.ge Submodule.mem_top)) _ hg)

lemma Direct.room [Finite V] (a : Direct s) : s.card ≤ finrank F V := by
  apply le_trans _ (Submodule.finrank_le (total s))
  rw [a.size]
  have pos (t : Tile ρ N) : 1≤finrank F t.W := by
    haveI := Submodule.nontrivial_iff_ne_bot.mpr t.simple.live
    exact finrank_pos
  exact le_trans (by simp : s.card ≤ ∑ _t ∈ s, 1) (sum_le_sum (fun t _ => pos t))

lemma Direct.logs [Finite V] [Finite F] (a : Direct s) :
    ∑ t∈s, Nat.log 2 (Nat.card t.W) ≤ Nat.log 2 (Nat.card V) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [←prod_pow_eq_pow_sum]
  apply le_trans (b:=∏ t∈s, Nat.card t.W)
  · exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun t _ => Nat.pow_log_le_self _ Nat.card_pos.ne')
  have eq (t : Tile ρ N) : Nat.card t.W=Nat.card F^finrank F t.W :=
    Module.natCard_eq_pow_finrank
  simp_rw [eq]
  rw [prod_pow_eq_pow_sum,←a.size,Module.natCard_eq_pow_finrank (K:=F) (V:=V)]
  exact Nat.pow_le_pow_right (Nat.card_pos) (Submodule.finrank_le _)

def projection (t : Tile ρ N) : (labelAction ρ N).ker →* (End F t.W)ˣ :=
  t.simple.stable.action.toHomUnits

lemma price_labels [Finite G] (full : total s=⊤) (inj : Injective ρ) :
    len (labelAction ρ N).ker ≤ ∑ t∈s, price (projection t) := by
  apply subdirect
  intro g h
  have inc : total s ≤ LinearMap.ker (ρ g.val-1) := by
    apply Finset.sup_le
    intro t ht v hv
    have eq : t.simple.stable.action g=1 := congrArg Units.val (h t ht)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact congrArg Subtype.val (congrArg (fun L : End F t.W => L ⟨v,hv⟩) eq)
  apply Subtype.ext
  apply inj
  change ρ g.val=ρ 1
  rw [map_one]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique (full.ge.trans inc)))

theorem with_labels [Finite G] [Finite V] [Finite F]
    (smaller : Smaller n) (cap : Nat.card V≤n) (inj : Injective ρ) (irr : Irred ρ)
    (ih : ∀ j<finrank F V, LinearGoal F n j) (i : Labels ρ N) :
    len G + 12 ≤ 127*Nat.log 2 (Nat.card V) := by
  obtain ⟨s,a,full⟩ := full_direct irr i
  have m := a.many full
  have low := (m.trans a.room).trans_lt (Nat.lt_two_pow_self.trans_le
    ((vector_bound F V).trans cap))
  letI := label_size inj irr i
  have one : 1<Fintype.card (Labels ρ N) := Fintype.one_lt_card
  have perm := smaller.action (labelAction ρ N) low
  have price_one (t : Tile ρ N) : price (projection t)+12 ≤ 127*Nat.log 2 (Nat.card t.W) := by
    haveI := Submodule.nontrivial_iff_ne_bot.mpr t.simple.live
    exact by_image (ih _ (Submodule.finrank_lt (t.proper inj)))
      ((Nat.card_le_card_of_injective _ t.W.subtype_injective).trans cap) t.simple.irred
  have sum := sum_le_sum (s:=s) (fun t _ => price_one t)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at sum
  have cost := sum.trans (Nat.mul_le_mul_left _ a.logs)
  have sub := price_labels full inj
  have whole := split (labelAction ρ N)
  omega

end
end DFA.Revision.Composition
