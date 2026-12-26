import DFA.AxisScaling

/-!
# Scaling the central parameter

The quotient of any two nonzero parameters is fixed by the field
automorphism. We express a fixed scalar as a difference of norms,
including when the field has characteristic two.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

open Block

section
omit [Fintype I] [DecidableEq I]

lemma zero_left (x : V I F) : H.B 0 x=0 := orth (map_zero _)

lemma norms [Fintype F] (fix : H.σ a=a) :
    ∃ b c : F, a=b*H.σ b-c*H.σ c := by
  by_cases h : (2:F)=0
  · have inj : Injective (fun z : F => z^2) := by
      intro x y e
      change x^2=y^2 at e
      apply sub_eq_zero.mp
      apply (sq_eq_zero_iff).mp
      rw [sub_sq,e,h]
      linear_combination y^2*h
    obtain ⟨b,eq⟩ := Finite.surjective_of_injective inj a
    change b^2=a at eq
    have f : H.σ b=b := inj (by change H.σ b^2=b^2; rw [← map_pow,eq,fix])
    exact ⟨b,0,by rw [f,zero_mul,sub_zero,← sq,eq]⟩
  refine ⟨(a+1)/2,(a-1)/2,?_⟩
  rw [map_div₀,map_div₀,map_ofNat,map_add,map_sub,fix,map_one]
  field_simp
  ring

lemma central_product (ie : H.Isotropic e) (ev : H.B e v=0) (a b : F) :
    H.root e 0 (a-b)*H.root e v b=H.root e v a := by
  rw [root_mul ie (map_zero _) ev,zero_add,zero_left,zero_div,sub_zero,sub_add_cancel]

end

lemma central_diff (ie : H.Isotropic e) (ev : H.B e v=0)
    (x : Draw τ L (H.root e v a)) (y : Draw τ L (H.root e v b)) :
    Draw τ L (H.root e 0 (a-b)) :=
  x.difference y (fun w => DFunLike.congr_fun (central_product ie ev a b).symm w)

namespace Frame
variable (D : H.Frame τ π)

lemma fixed_ratio (ia : H.Isometry (H.root D.e 0 a))
    (ib : H.Isometry (H.root D.e 0 b)) : H.σ (b/a)=b/a := by
  have eq (c : F) (t : H.Isometry (H.root D.e 0 c)) : H.σ c= -c*H.sign := by
    have h := root_relation D.iso D.dual_iso D.unit (map_zero _) (map_zero _) t
    rw [map_zero] at h
    linear_combination h
  rw [map_div₀,eq _ ib,eq _ ia,mul_div_mul_right _ _ D.nz,neg_div_neg_eq]

def Center (L : Subgroup G) := ∀ c, H.Isometry (H.root D.e 0 c) → Draw τ L (H.root D.e 0 c)

lemma central_span [Fintype F] (s : Scales τ D.u D.hn false L)
    (mem : Draw τ L (H.root D.e 0 a)) (na : a≠0) : D.Center L := by
  intro b ib
  have img : H.Isometry (H.root D.e 0 a) := by
    obtain ⟨x,_,h⟩ := mem
    rw [← h]
    exact D.full.1 x
  have every (c : F) : Draw τ L (H.root D.e 0 (c*H.σ c*a)) := by
    by_cases h : c=0
    · rw [h,zero_mul,zero_mul,root_zero]
      exact Draw.identity
    obtain ⟨g,hg,act,_⟩ := s _ (D.outside_pair D.away false) c h
    have v := draw_root D.full hg mem
    rw [act,map_zero,root_scale,smul_zero] at v
    exact v
  obtain ⟨c,d,e⟩ := norms (D.fixed_ratio img ib)
  have r := central_diff D.iso (map_zero _) (every c) (every d)
  rwa [← sub_mul,← e,div_mul_cancel₀ b na] at r

lemma central_seed [Fintype F] :
    Forces π.ker 1 (fun L => Scales τ D.u D.hn false L → D.Center L) := by
  by_cases h : ∃ a, H.Isometry (H.root D.e 0 a) ∧ a≠0
  · obtain ⟨a,ia,na⟩ := h
    exact (D.central ia).seed.use (fun _ m s => D.central_span s m na)
  apply Forces.empty
  intro L _ a ia
  have z : a=0 := by by_contra na; exact h ⟨a,ia,na⟩
  rw [z,root_zero]
  exact Draw.identity

end Frame

end
end DFA.Revision.MatrixGroup.Geometry
