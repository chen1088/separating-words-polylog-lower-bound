import DFA.HalfModule

/-!
# A flag defined by products of differences

The mth space consists of the vectors killed by every product
of m differences over the subgroup. Taking commutators doubles
the distance moved down this flag.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Module Submodule

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {ρ : G →* End F V} {H : Subgroup G} {m r u : ℕ} {x : G} {v : V}

def flag (ρ : G →* End F V) (H : Subgroup G) : ℕ → Submodule F V
  | 0 => ⊥
  | m+1 => ⨅ g : H, (flag ρ H m).comap (ρ g.val-1)

lemma flag_succ : v∈flag ρ H (m+1) ↔ ∀ g∈H, ρ g v-v∈flag ρ H m := by
  rw [flag,mem_iInf]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h g.val g.property⟩

lemma flag_raise : flag ρ H m≤flag ρ H (m+1) := by
  induction m with
  | zero => exact bot_le
  | succ m ih =>
    exact fun _ h => flag_succ.mpr (fun g hg => ih (flag_succ.mp h g hg))

lemma flag_increase : Monotone (flag ρ H) := monotone_nat_of_le_succ (fun _ => flag_raise)

lemma flag_invariant (hx : x∈H) (h : v∈flag ρ H m) : ρ x v∈flag ρ H m := by
  have a := flag_succ.mp (flag_raise h) x hx
  exact (sub_add_cancel (ρ x v) v) ▸ (flag ρ H m).add_mem a h

lemma flag_restrict {W : Submodule F V} (s : Stable ρ W) (w : W)
    (h : w∈flag s.action H m) : w.val∈flag ρ H m := by
  induction m generalizing w with
  | zero =>
    rw [flag,mem_bot] at h
    rw [h]
    exact zero_mem _
  | succ m ih =>
    apply flag_succ.mpr
    intro g hg
    exact ih _ (flag_succ.mp h g hg)

def shifts (ρ : G →* End F V) (H : Subgroup G) (r : ℕ) : Subgroup G where
  carrier := {g | g∈H ∧ ∀ (m : ℕ), ∀ v∈flag ρ H (m+r), ρ g v-v∈flag ρ H m}
  one_mem' := ⟨H.one_mem,fun _ v _ => by rw [map_one,End.one_apply,sub_self]; exact zero_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx,u⟩ ⟨hy,w⟩
    refine ⟨H.mul_mem hx hy,?_⟩
    intro m v hv
    have h := (flag ρ H m).add_mem (u m _ (flag_invariant hy hv)) (w m v hv)
    rwa [map_mul,End.mul_apply,← sub_add_sub_cancel _ (ρ y v)]
  inv_mem' := by
    rintro x ⟨hx,u⟩
    refine ⟨H.inv_mem hx,?_⟩
    intro m v hv
    have h := (flag ρ H m).neg_mem (u m _ (flag_invariant (H.inv_mem hx) hv))
    rwa [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,neg_sub] at h

lemma doubles : ⁅shifts ρ H r,shifts ρ H r⁆≤shifts ρ H (r+r) := by
  apply Subgroup.commutator_le.mpr
  rintro x ⟨hx,l⟩ y ⟨hy,q⟩
  refine ⟨H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy),?_⟩
  intro m v hv
  let z := ρ x⁻¹ (ρ y⁻¹ v)
  rw [← Nat.add_assoc] at hv
  have hz : z∈flag ρ H (m+r+r) := flag_invariant (H.inv_mem hx) (flag_invariant (H.inv_mem hy) hv)
  have a := l m _ (q (m+r) z hz)
  have b := q m _ (l (m+r) z hz)
  have h := (flag ρ H m).sub_mem a b
  have e : ρ y (ρ x z)=v := by
    unfold z
    rw [← End.mul_apply (ρ x),← map_mul,mul_inv_cancel,map_one,End.one_apply,
      ← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  have f : ρ ⁅x,y⁆ v=ρ x (ρ y z) := by
    simp only [commutatorElement_def,map_mul,End.mul_apply,z]
  rw [map_sub,map_sub] at h
  convert h using 1
  rw [f,← e] -- use only the final occurrence of v in the difference
  abel

lemma shift_derived (ρ : G →* End F V) (u m : ℕ) :
    derivedSeries G (u+m)≤shifts ρ (derivedSeries G u) (2^m) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,pow_zero]
    exact fun x hx => ⟨hx,fun _ _ h => flag_succ.mp h x hx⟩
  | succ m ih =>
    rw [← Nat.add_assoc,derivedSeries_succ,pow_succ,Nat.mul_two]
    exact (Subgroup.commutator_mono ih ih).trans doubles

lemma fixes (ρ : G →* End F V) (v : V)
    (h : v∈flag ρ (derivedSeries G u) (2^m)) (hx : x∈derivedSeries G (u+m)) : ρ x v=v := by
  have a := (shift_derived ρ u m hx).2 0 v (by rw [Nat.zero_add]; exact h)
  rwa [flag,mem_bot,sub_eq_zero] at a

end
end DFA.Revision.Solvable
