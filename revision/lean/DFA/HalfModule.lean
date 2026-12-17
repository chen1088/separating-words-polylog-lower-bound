import DFA.LastScalar

/-!
# Halving the dimension of an irreducible action

Once a derived term commutes with a nonscalar map L, both the
eigenspace for an eigenvalue c and the range of L minus c are
nonzero invariant subspaces for that term. Use the smaller of
the two. Normality then gives control on all its translates.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module Submodule
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {N : Subgroup G} {i j k : ℕ}

def Bound (F : Type) [Field F] (k u : ℕ) :=
  ∀ G : Type, ∀ [Group G] [IsSolvable G], ∀ V : Type,
    ∀ [AddCommGroup V] [Module F V] [FiniteDimensional F V], finrank F V<2^k →
    ∀ ρ : G →* End F V, ∀ x∈derivedSeries G u, ρ x=1

def SimpleBound (F : Type) [Field F] (k u : ℕ) :=
  ∀ G : Type, ∀ [Group G] [IsSolvable G], ∀ V : Type,
    ∀ [AddCommGroup V] [Module F V] [FiniteDimensional F V], finrank F V<2^k →
    ∀ ρ : G →* End F V, Irred ρ → ∀ x∈derivedSeries G u, ρ x=1

lemma Irred.spread (irr : Irred ρ) (W : Submodule F V) (live : W≠⊥)
    (fix : ∀ x∈derivedSeries G i, ∀ w∈W, ρ x w=w) (g) (hg : g∈derivedSeries G i) :
    ρ g=1 := by
  obtain ⟨w,hw,nz⟩ := W.ne_bot_iff.mp live
  apply irr.agree nz
  intro x
  have e := fix _ ((derivedSeries_normal G i).conj_mem g hg x⁻¹) w hw
  have a := congrArg (ρ x) e
  rw [End.one_apply]
  rwa [← End.mul_apply,← map_mul,inv_inv,← mul_assoc,mul_inv_cancel_left,
    map_mul,End.mul_apply] at a

variable [IsAlgClosed F] [FiniteDimensional F V]

lemma half [Nontrivial V] {L : End F V} (ne : ¬Scalar L)
    (comm : ∀ g, L*ρ g=ρ g*L) (dim : finrank F V<2^(k+1)) :
    ∃ W : Submodule F V, W≠⊥ ∧ Stable ρ W ∧ finrank F W<2^k := by
  obtain ⟨c,hc⟩ := L.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  let A := L-c • (1 : End F V)
  have ker : (LinearMap.ker A)≠⊥ := (LinearMap.ker A).ne_bot_iff.mpr ⟨v,LinearMap.mem_ker.mpr
    (by rw [show A=L-c • 1 from rfl,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,
      hv.apply_eq_smul,sub_self]),hv.2⟩
  have ran : (LinearMap.range A)≠⊥ :=
    fun h => ne ⟨c,sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)⟩
  have act (g) (w) : A (ρ g w)=ρ g (A w) := by
    rw [← End.mul_apply,← End.mul_apply]
    unfold A
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,comm]
  have r := LinearMap.finrank_range_add_finrank_ker A
  rw [pow_succ] at dim
  by_cases s : finrank F (LinearMap.ker A)<2^k
  · refine ⟨_,ker,?_,s⟩
    intro g w hw
    exact LinearMap.mem_ker.mpr (by rw [act,LinearMap.mem_ker.mp hw,map_zero])
  refine ⟨_,ran,?_,by omega⟩
  rintro g _ ⟨w,rfl⟩
  exact ⟨ρ g w,act _ _⟩

def step (k : ℕ) := 128*(k+1+(k+1))+1

theorem reduce (length : Descent.CoarseLength) (prev : Bound F k j) :
    SimpleBound F (k+1) (step k+j) := by
  intro H _ _ U _ _ _ dim r irr x hx
  rcases subsingleton_or_nontrivial U with tiny|live
  · exact LinearMap.ext fun _ => Subsingleton.elim _ _
  by_cases some : ∃ a, ¬Scalar (r a)
  · obtain ⟨L,ne,comm⟩ := commuting length dim.le irr some
    let D := derivedSeries H (step k)
    let f := r.comp D.subtype
    obtain ⟨W,nz,s,small⟩ := half (ρ:=f) ne (fun g => comm g.val g.property) dim
    apply irr.spread W nz _ x hx
    intro g hg w hw
    rw [← twice] at hg
    obtain ⟨t,ht,rfl⟩ := hg
    have eq := prev D W small s.action t ht
    exact congrArg Subtype.val (congrArg (fun M : End F W => M ⟨w,hw⟩) eq)
  push_neg at some
  apply LinearMap.ext
  intro v
  rw [End.one_apply]
  have h : x∈⁅(⊤ : Subgroup H),⊤⁆ :=
    dec (show 1≤step k+j by unfold step; omega) hx
  apply line _ h
  intro a _
  obtain ⟨c,e⟩ := some a
  exact ⟨c,by rw [e,LinearMap.smul_apply,End.one_apply]⟩

end
end DFA.Revision.Solvable
