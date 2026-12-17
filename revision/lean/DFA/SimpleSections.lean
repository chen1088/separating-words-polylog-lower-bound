import DFA.DifferenceFlag

/-!
# Controlling the simple sections

On a quotient by a maximal proper invariant subspace the
irreducible estimate applies. Repeat on the subspace. The same
derived term works at every step, so at most one difference
per dimension is needed to reach zero.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Module Submodule

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {ρ : G →* End F V} {W : Submodule F V} {k u : ℕ}

def Stable.quotient (s : Stable ρ W) : G →* End F (V ⧸ W) where
  toFun x := W.mapQ W (ρ x) (fun v h => s x v h)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    rw [mkQ_apply,mapQ_apply,map_one,End.one_apply,End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    rw [mkQ_apply,mapQ_apply,map_mul,End.mul_apply,End.mul_apply,mapQ_apply,mapQ_apply]

lemma Stable.quotient_apply (s : Stable ρ W) (x : G) (v : V) :
    s.quotient x (W.mkQ v)=W.mkQ (ρ x v) := rfl

variable [FiniteDimensional F V]

lemma simple_section [Nontrivial V] (ρ : G →* End F V) :
    ∃ W : Submodule F V, W≠⊤ ∧ ∃ s : Stable ρ W, Irred s.quotient := by
  let P (d : ℕ) := ∃ U : Submodule F V, U≠⊤ ∧ Stable ρ U ∧ finrank F U=d
  have base : P 0 := by
    refine ⟨⊥,bot_ne_top,?_,Submodule.finrank_eq_zero.mpr rfl⟩
    intro g v hv
    rw [mem_bot] at hv
    rw [hv,map_zero]; exact zero_mem _
  obtain ⟨U,proper,s,hi⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (finrank F V)) base
  refine ⟨U,proper,s,?_⟩
  intro Y hy
  let X := Y.comap U.mkQ
  have inj := comap_injective_of_surjective U.mkQ_surjective
  by_cases full : X=⊤
  · exact Or.inr (inj (full.trans (comap_top _).symm))
  have st : Stable ρ X := by
    intro g v h
    exact mem_comap.mpr (show U.mkQ (ρ g v)∈Y from hy g _ (mem_comap.mp h))
  have inc : U≤X := by
    intro v hv
    apply mem_comap.mpr
    rw [mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hv]
    exact Y.zero_mem
  have le := Nat.le_findGreatest (Submodule.finrank_le X)
    (show P (finrank F X) from ⟨_,full,st,rfl⟩)
  have eq := eq_of_le_of_finrank_eq inc
    (le_antisymm (finrank_mono inc) (le.trans_eq hi.symm))
  apply Or.inl
  apply inj
  rw [comap_bot,ker_mkQ]
  exact eq.symm

lemma peels [IsSolvable G] (h : SimpleBound F k u)
    (cap : finrank F V<2^k) (ρ : G →* End F V) (v : V) :
    v∈flag ρ (derivedSeries G u) (finrank F V) := by
  generalize eq : finrank F V=m at cap ⊢
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    rcases subsingleton_or_nontrivial V with small|live
    · rw [Subsingleton.elim v 0]; exact zero_mem _
    obtain ⟨U,proper,s,irr⟩ := simple_section ρ
    have a := (finrank_lt proper).trans_eq eq
    have b := U.finrank_quotient_add_finrank
    have low : finrank F (V ⧸ U)<2^k := by omega
    have kill := h G _ low s.quotient irr
    apply flag_increase (show finrank F U+1≤m from a)
    apply flag_succ.mpr
    intro g hg
    have inU : ρ g v-v∈U := by
      apply (Submodule.Quotient.mk_eq_zero U).mp
      rw [← mkQ_apply,map_sub,← s.quotient_apply,kill _ hg,End.one_apply,sub_self]
    exact flag_restrict s ⟨_,inU⟩ (ih _ a s.action _ rfl (a.trans cap))

theorem all_sections (h : SimpleBound F k u) : Bound F k (u+k) := by
  intro H _ _ U _ _ _ dim r g hg
  apply LinearMap.ext
  intro v
  exact fixes r v (flag_increase dim.le (peels h dim r v)) hg

theorem length (F : Type) [Field F] [IsAlgClosed F] (len : Descent.CoarseLength)
    (k : ℕ) : Bound F k (512*k^2) := by
  induction k with
  | zero =>
    intro H _ _ U _ _ _ dim r g _
    haveI : Subsingleton U := finrank_zero_iff.mp (show finrank F U=0 by simpa using dim)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  | succ k ih =>
    have t := all_sections (reduce len ih)
    intro H _ _ U _ _ _ dim r g hg
    exact t H U dim r g (dec (by unfold step; nlinarith) hg)

end
end DFA.Revision.Solvable
