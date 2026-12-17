import DFA.RootCenter

/-!
# Generating the shears with a common fixed direction

Use two diagonal elements, one shift, the first four directions,
two remaining axes and at most one central element.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

open Block

namespace Frame
variable (D : H.Frame τ π)

def Has (L : Subgroup G) (v : V I F) :=
  H.B D.e v=0 ∧ ∃ a, Draw τ L (H.root D.e v a)

def Radical (L : Subgroup G) := ∀ v a, H.B D.e v=0 → H.Isometry (H.root D.e v a) →
  Draw τ L (H.root D.e v a)

lemma has_zero : D.Has L 0 :=
  ⟨map_zero _,0,by rw [root_zero]; exact Draw.identity⟩

lemma has_base (a : F) : D.Has L (a • D.e) := by
  refine ⟨by rw [map_smul,D.iso.1,smul_zero],H.σ a/H.sign-a,?_⟩
  have h := root_offset (H:=H) (e:=D.e) (v:=0) (a:=H.σ a/H.sign-a) a
  rw [zero_add,sub_add_cancel,sub_self,root_zero] at h
  rw [h]
  exact Draw.identity

lemma has_add (w : D.Has L v) (z : D.Has L u) : D.Has L (v+u) := by
  obtain ⟨x,a,m⟩ := w
  obtain ⟨y,b,n⟩ := z
  exact ⟨by rw [map_add,x,y,zero_add],_,by rw [← root_mul D.iso x y]; exact m.mul n⟩

lemma has_sum (v : I → V I F) (h : ∀ i, D.Has L (v i)) : D.Has L (∑ i, v i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact D.has_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact D.has_add (h _) ih

lemma coordinate (v : V I F) : H.B D.e v=v D.j := by
  conv_lhs => rw [← coordinates_sum v,map_sum]
  rw [Finset.sum_eq_single D.j]
  · rw [map_smul,D.unit,smul_eq_mul,mul_one]
  · intro k _ ne
    rw [map_smul]
    by_cases h : k=D.i
    · rw [h,D.iso.1,smul_zero]
    rw [(D.side (D.other h ne)).1,smul_zero]
  exact fun no => (no (Finset.mem_univ _)).elim

def WithAxis (L : Subgroup G) (i : I) := D.Other i → D.Has L (axis F i)

lemma seed (i : I) : Forces π.ker 1 (fun L => D.WithAxis L i) := by
  by_cases h : D.Other i
  · obtain ⟨a,ha⟩ := root_exists D.iso D.dual_iso D.unit (D.side h).1 (D.side h).2
    have m := D.in_kernel (a:=a) h 1 (by rw [one_smul]; exact ha)
    rw [one_smul] at m
    exact m.seed.use (fun _ z _ => ⟨(D.side h).1,a,z⟩)
  exact Forces.empty (fun _ hh => (h hh).elim)

lemma shift_axis {g : G} (hg : g∈L) (fix : run τ g D.e=D.e)
    (dual : run τ g D.f=D.f) (i j : I)
    (h : run τ g (axis F i)=axis F j) (z : D.WithAxis L i) : D.WithAxis L j := by
  intro hj
  have hi : D.Other i := by
    apply D.other
    · intro bad
      rw [bad,fix] at h
      have y := congrFun h j
      simp [e,axis_val,hj false] at y
    intro bad
    rw [bad,dual] at h
    have y := congrFun h j
    simp [f,axis_val,hj true] at y
  obtain ⟨_,a,c⟩ := z hi
  have r := draw_root D.full hg c
  rw [h,fix] at r
  exact ⟨(D.side hj).1,a,r⟩

lemma all_axes : Forces π.ker 7 (fun L => ∀ i, D.WithAxis L i) := by
  obtain ⟨g,hg,st⟩ := shifted D.rot D.hn
  obtain ⟨t,cover⟩ := D.tail
  let v (j : Fin 2 × Bool) := D.u (initial D.hn j.1,j.2)
  have a := Forces.family (D:=fun j L => D.WithAxis L (v j)) (fun j => D.seed (v j))
  have b := Forces.family (D:=fun j L => D.WithAxis L (t j)) (fun j => D.seed (t j))
  have c : Forces π.ker 1 (fun L => g∈L) := Forces.of_one hg (fun _ h => h)
  apply (((a.both b).both c).raise (show _≤7 by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin])).use
  rintro L ⟨⟨first,last⟩,m⟩ k
  rcases cover k with ⟨⟨i,b⟩,rfl⟩|⟨b,rfl⟩
  · by_cases h : i=origin D.hn
    · subst i; exact fun no => (no b rfl).elim
    exact spread st (D.WithAxis L) (fun j c => first (j,c))
      (D.shift_axis m (st.1 false) (st.1 true)) i h b
  exact last b

lemma scaled {i : I} (s : Scales τ D.u D.hn false L) (h : D.Other i)
    (w : D.WithAxis L i) (c : F) : D.Has L (c • axis F i) := by
  by_cases z : c=0
  · rw [z,zero_smul]; exact D.has_zero
  obtain ⟨g,hg,p,q⟩ := s i h (H.σ c) ((map_ne_zero _).mpr z)
  obtain ⟨_,a,m⟩ := w h
  have r := draw_root D.full hg m
  rw [q,p,root_scale,H.invol] at r
  exact ⟨by rw [map_smul,(D.side h).1,smul_zero],_,r⟩

lemma all_directions (s : Scales τ D.u D.hn false L) (all : ∀ i, D.WithAxis L i)
    (ev : H.B D.e v=0) : D.Has L v := by
  rw [← coordinates_sum v]
  apply D.has_sum
  intro k
  by_cases h : k=D.i
  · subst k; exact D.has_base _
  by_cases j : k=D.j
  · rw [j,← D.coordinate v,ev,zero_smul]
    exact D.has_zero
  exact D.scaled s (D.other h j) (all k) _

lemma radical [Fintype F] : Forces π.ker 10 D.Radical := by
  apply ((D.scales.both D.all_axes).both D.central_seed).use
  rintro L ⟨⟨s,w⟩,center⟩ v a ev iso
  obtain ⟨_,b,mem⟩ := D.all_directions s w ev
  obtain ⟨g,hg⟩ := D.full.2 _ iso
  have c : Draw τ ⊤ (H.root D.e v a) := ⟨g,Subgroup.mem_top _,draw_mat hg⟩
  have d : Draw τ ⊤ (H.root D.e v b) := by
    obtain ⟨y,_,e⟩ := mem
    exact ⟨y,Subgroup.mem_top _,e⟩
  obtain ⟨x,_,eq⟩ := central_diff D.iso ev c d
  have m := center s (a-b) (by rw [← eq]; exact D.full.1 x)
  rw [← central_product D.iso ev a b]
  exact m.mul mem

end Frame

end
end DFA.Revision.MatrixGroup.Geometry
