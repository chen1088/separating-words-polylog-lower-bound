import DFA.FormReflection

/-!
# Isotropic comparison vectors

In addition to the two current basis vectors, a trial may use
the second vector plus one unused basis vector plus a multiple
of the first. The multiplier is fixed before the input is read.
In a Hermitian space the trace equation supplies the multiplier.
In an orthogonal space we solve the quadratic equation directly.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I : Type} [Field F] (H : Geometry I F) {e f v : V I F}

lemma trace_one (h : ∃ t, t+H.σ t≠0) : ∃ c, c+H.σ c=1 := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t/(t+H.σ t),?_⟩
  rw [map_div₀,map_add,H.invol,add_comm (H.σ t) t,← add_div,div_self ht]

lemma diagonal (q : H.Isotropic e) (s : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (w : H.B f v=0) (a : F) :
    H.B (f+v+a • e) (f+v+a • e) = H.B v v + a*H.sign + H.σ a := by
  have rev : H.B f e=H.sign := by rw [H.swap f e,p,map_one,mul_one]
  simp only [H.add_left,H.scale_left,map_add,map_smul,smul_eq_mul,rev,p,q.1,s.1,u,w,
    orth u,orth w]
  ring

lemma polar_zero (scale : ∀ a : F, ∀ x, H.Q (a • x)=a^2*H.Q x)
    (polar : ∀ x y, H.Q (x+y)=H.Q x+H.Q y+H.B x y)
    (zero : H.Q v=0) : H.B v v=0 := by
  have h := polar v v
  rw [← two_smul F v,scale,zero,mul_zero,zero_add,zero_add] at h
  exact h.symm

lemma choose_scalar (q : H.Isotropic e) (s : H.Isotropic f) (p : H.B e f=1)
    (u : H.B e v=0) (w : H.B f v=0) : ∃ a : F, H.Isotropic (f+v+a • e) := by
  rcases H.kind with ⟨zero,alt|trace⟩|⟨scale,polar⟩
  · exact ⟨0,alt _,zero _⟩
  · obtain ⟨c,hc⟩ := H.trace_one trace
    let a := -(H.σ (H.B v v))*c
    refine ⟨a,?_,zero _⟩
    rw [H.diagonal q s p u w]
    have h : H.sign*H.σ (H.B v v)=H.B v v := (H.swap v v).symm
    unfold a
    rw [map_mul,map_neg,H.invol]
    linear_combination -c*h-H.B v v*hc
  · let a := -H.Q v
    have rev : H.B f e=1 := (H.polar_swap polar f e).trans p
    have val : H.Q (f+v+a • e)=0 := by
      rw [polar,polar,s.2,w,scale,q.2,map_smul,smul_eq_mul,H.add_left,orth u,rev]
      unfold a
      ring
    exact ⟨a,H.polar_zero scale polar val,val⟩

variable [DecidableEq I] {i j : I} {S : Set I}

def Perp (S : Set I) (x : V I F) := ∀ k∈S, H.B (axis F k) x=0

structure Partners (S : Set I) (i j : I) : Prop where
  pair : H.Pair i j
  new₁ : i∉S
  new₂ : j∉S

namespace Partners
variable {H} (P : H.Partners S i j)

include P in
lemma apart : i≠j := by
  rintro rfl
  exact one_ne_zero (P.pair.dual.symm.trans P.pair.first.1)

include P in
lemma left : H.Perp S (axis F i) :=
  fun k hk => orth (P.pair.side k (fun a => P.new₁ (a ▸ hk)) (fun b => P.new₂ (b ▸ hk))).1

include P in
lemma right : H.Perp S (axis F j) :=
  fun k hk => orth (P.pair.side k (fun a => P.new₁ (a ▸ hk)) (fun b => P.new₂ (b ▸ hk))).2

end Partners
end
end DFA.Revision.MatrixGroup.Geometry
