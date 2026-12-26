import DFA.RootOrbit

/-!
# Eleven elements suffice in the form case

A split shear belongs to the normal core. Two split shears also
supply a product of differences of rank one.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}

open Block

namespace Frame
variable {D : H.Frame τ π}

lemma Moves.core (m : D.Moves L) (faith : Injective τ) {g : G}
    (eg : run τ g=H.root D.e v 0) (ev : H.B D.e v=0) : g∈L.normalCore := by
  intro x
  obtain ⟨y,hy,c,nc,act⟩ := m.line (H.preserves D.full x _ D.iso) (nonzero τ x D.i)
  let z := y*(x*g*x⁻¹)*y⁻¹
  have eq : run τ z=H.root D.e (H.σ c • run τ y (run τ x v)) 0 := by
    unfold z
    rw [root_conj D.full y (root_conj D.full x eg),act,root_scale,mul_zero]
  have ez : H.B D.e (run τ y (run τ x v))=0 := by
    have r := (D.full.1 y).1 (run τ x D.e) (run τ x v)
    rw [act,H.scale_left,(D.full.1 x).1,ev] at r
    exact (mul_eq_zero.mp r).resolve_left ((map_ne_zero _).mpr nc)
  have mem : z∈L := by
    apply Draw.obtain_mem (τ:=τ) faith
    rw [eq]
    exact m.1 _ _ (by rw [map_smul,ez,smul_zero]) (by rw [← eq]; exact D.full.1 z)
  have good := L.mul_mem (L.inv_mem hy) (L.mul_mem mem hy)
  unfold z at good
  rwa [inv_mul_cancel_right,inv_mul_cancel_left] at good

lemma Moves.strong (m : D.Moves L) (faith : Injective τ)
    (fw : H.B D.f w=0) (ev : H.B D.e v=0) (fv : H.B D.f v=0)
    (pair : H.B w v=1) (iv : H.Isotropic v) : Strong τ L := by
  obtain ⟨g,_,eg⟩ := m.1 _ _ ev (root_split D.iso D.dual_iso D.unit ev fv iv)
  refine ⟨g,m.core faith eg ev,?_⟩
  rintro ⟨a,h⟩
  have z := congrArg (H.B w) (h D.f)
  rw [eg,root_move D.unit fv,zero_smul,add_zero,map_add,pair,orth fw,
    map_smul,orth fw,smul_zero,zero_add] at z
  exact one_ne_zero z

lemma Moves.line_operator (m : D.Moves L)
    (ew : H.B D.e w=0) (fw : H.B D.f w=0) (ev : H.B D.e v=0) (fv : H.B D.f v=0)
    (pair : H.B w v=1) (iw : H.Isotropic w) (iv : H.Isotropic v) : OneLine τ L := by
  refine ⟨D.e,fun x => -(H.B D.e x/H.sign),H.root D.e w 0,H.root D.e v 0,?_,
    m.1 _ _ ew (root_split D.iso D.dual_iso D.unit ew fw iw),
    m.1 _ _ ev (root_split D.iso D.dual_iso D.unit ev fv iv),?_,?_,m.spans⟩
  · intro h
    exact one_ne_zero (D.unit.symm.trans (by rw [h,zero_left]))
  · intro x
    rw [root_apply,root_apply]
    simp only [map_sub,map_add,map_smul,smul_eq_mul,orth ew,D.iso.1,ev,pair,
      mul_zero,add_zero,sub_self,mul_one,zero_mul,zero_sub,zero_smul,
      add_sub_cancel_left,add_sub_cancel_right]
  intro x hx
  obtain ⟨z,hz,h⟩ := m.sees x hx
  exact ⟨z,hz,neg_ne_zero.mpr (div_ne_zero h D.nz)⟩

include D in
theorem generated [Fintype F] (faith : Injective τ) :
    Forces π.ker 11 (Enough τ) := by
  apply D.moves.use
  intro L m
  have z := D.side (D.outside_pair D.away false)
  have t := D.side (D.outside_pair D.away true)
  have p := D.paired D.extra
  exact ⟨m.strong faith z.2 t.1 t.2 p.dual p.second,
    m.line_operator z.1 z.2 t.1 t.2 p.dual p.first p.second⟩

end Frame

end
end DFA.Revision.MatrixGroup.Geometry
