import DFA.RootSpan

/-!
# The orbit of the first isotropic line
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

def Moves (L : Subgroup G) := D.Radical L ∧ ∃ g∈L, run τ g D.e=D.f

lemma moves [Fintype F] : Forces π.ker 11 D.Moves := by
  obtain ⟨p⟩ := twins D.rot D.hn
  obtain ⟨j,hj,h⟩ := p.away false
  have n : H.B D.f D.e≠0 := by rw [reverse D.unit]; exact D.nz
  obtain ⟨g,m⟩ := D.full.2 _ (H.reflect_iso D.iso D.dual_iso n)
  have keep : run τ g (run τ (p.g false) D.e)=run τ (p.g false) D.e := by
    rw [draw_mat m,h]
    have z := D.side (D.outside_pair hj false)
    exact H.reflect_fix z.1 z.2
  have eq : run τ ⁅g,(p.g false)⁻¹⁆ D.e=D.f := by
    rw [balanced_move keep,draw_mat m,H.reflect_move D.iso n]
  exact D.radical.both (Forces.of_one (bracket_right (g:=g) (π.ker.inv_mem (p.mem false)))
    (fun _ hg => ⟨_,hg,eq⟩))

variable {D}

lemma Moves.take_axis (m : D.Moves L) {k : I} (hk : D.Other k) :
    ∃ a, Draw τ L (H.root D.e (axis F k) a) := by
  obtain ⟨a,h⟩ := root_exists D.iso D.dual_iso D.unit (D.side hk).1 (D.side hk).2
  exact ⟨a,m.1 _ _ (D.side hk).1 h⟩

lemma Moves.spans (m : D.Moves L) (W : Submodule F (V I F)) (h : StableUnder τ L W)
    (start : D.e∈W) : W=⊤ := by
  obtain ⟨s,hs,swap⟩ := m.2
  have endp : D.f∈W := swap ▸ h s hs _ start
  have each (k : I) : axis F k∈W := by
    by_cases i : k=D.i
    · rw [i]; exact start
    by_cases j : k=D.j
    · rw [j]; exact endp
    have a := D.other i j
    obtain ⟨c,g,hg,eg⟩ := m.take_axis a
    have l := h g hg _ endp
    rw [eg,root_move D.unit (D.side a).2] at l
    exact (W.add_mem_iff_right endp).mp ((W.add_mem_iff_left (W.smul_mem c start)).mp l)
  apply top_unique
  intro x _
  rw [← coordinates_sum x]
  exact W.sum_mem (fun i _ => W.smul_mem _ (each i))

lemma detects (D : H.Frame τ π) (x : V I F) (ne : x≠0)
    (swing : ∃ g∈L, run τ g D.e=D.f)
    (take : ∀ i, D.Other i → H.B (axis F i) x≠0 → ∃ a, Draw τ L (H.root D.e (axis F i) a)) :
    ∃ g∈L, H.B D.e (run τ g x)≠0 := by
  obtain ⟨s,hs,swap⟩ := swing
  by_cases y : H.B D.e x=0
  · have at_f : ∃ g∈L, H.B D.f (run τ g x)≠0 := by
      by_cases z : H.B D.f x=0
      · have h : ∃ i, H.B (axis F i) x≠0 := by
          by_contra! no
          exact ne (H.separate _ no)
        obtain ⟨i,hi⟩ := h
        have k := D.other (show i≠D.i from fun h => hi (h.symm ▸ y))
          (show i≠D.j from fun h => hi (h.symm ▸ z))
        obtain ⟨a,g,hg,eg⟩ := take i k hi
        refine ⟨g,hg,?_⟩
        rw [eg,root_apply,y,zero_smul,add_zero,map_add,z,map_smul,smul_eq_mul,
          reverse D.unit,mul_zero,zero_sub,zero_add,neg_mul,div_mul_cancel₀ _ D.nz]
        exact neg_ne_zero.mpr hi
      exact ⟨1,L.one_mem,by rw [run_one]; exact z⟩
    obtain ⟨g,hg,v⟩ := at_f
    refine ⟨_,L.mul_mem (L.inv_mem hs) hg,?_⟩
    rw [← (D.full.1 s).1,← run_mul,mul_inv_cancel_left,swap]
    exact v
  exact ⟨1,L.one_mem,by rw [run_one]; exact y⟩

lemma Moves.sees (m : D.Moves L) (x : V I F) (ne : x≠0) :
    ∃ g∈L, H.B D.e (run τ g x)≠0 :=
  D.detects x ne m.2 (fun _ h _ => m.take_axis h)

lemma companion (D : H.Frame τ π) (iv : H.Isotropic v) (pair : H.B D.e v=1)
    (root : ∀ a, H.B D.e (v-D.f)=0 → H.Isometry (H.root D.e (v-D.f) a) →
      Draw τ L (H.root D.e (v-D.f) a)) :
    ∃ g∈L, run τ g D.e=D.e ∧ run τ g D.f=v := by
  let a := H.B (v-D.f) D.f/H.sign
  have eq : H.root D.e (v-D.f) a=H.shear D.e D.f v := by
    apply LinearMap.ext
    intro x
    rw [root_apply,H.shear_apply,reverse D.unit]
    unfold a
    rw [sub_div,div_mul_eq_mul_div]
  have zero : H.B D.e (v-D.f)=0 := by rw [map_sub,pair,D.unit,sub_self]
  obtain ⟨g,hg,eg⟩ := root a zero (by rw [eq]; exact H.shear_iso D.iso D.dual_iso iv D.unit pair)
  exact ⟨g,hg,by rw [eg,root_fix D.iso.1 (orth zero)],by rw [eg,eq,H.shear_move D.unit]⟩

lemma Moves.line (m : D.Moves L) (iv : H.Isotropic v) (ne : v≠0) :
    ∃ g∈L, ∃ a : F, a≠0 ∧ run τ g v=a • D.e := by
  obtain ⟨s,hs,swap⟩ := m.2
  obtain ⟨h,hh,n⟩ := m.sees v ne
  let a := H.B D.e (run τ h v)
  have p : H.B D.e (a⁻¹ • run τ h v)=1 := by rw [map_smul]; exact inv_mul_cancel₀ n
  obtain ⟨g,hg,_,e⟩ := D.companion (L:=L) (iso_smul _ (H.preserves D.full h v iv)) p (m.1 _)
  refine ⟨_,L.mul_mem (L.inv_mem (L.mul_mem hg hs)) hh,a,n,?_⟩
  apply run_injective τ (g*s)
  rw [← run_mul,mul_inv_cancel_left,map_smul,run_mul,swap,e,smul_inv_smul₀ n]

end Frame

end
end DFA.Revision.MatrixGroup.Geometry
