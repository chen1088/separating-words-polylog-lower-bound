import SWP.S06FactorActions.Models.RootSemiGraph

/-! # Comparing two projective actions on the same subgroup -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b d e h m n t p r : Nat}
variable {T : FinGroup m}
variable {K J : Subgroup (LinearGroup R r)} {σ τ : R ≃+* R}

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open Semi (matrixAction action)
variable {b c : Bool} {f : Semi σ r} {g : Semi τ r} {p : ImageMap K T} {θ : MulAut (Carrier T)}

namespace Semi

def ratio (f : Semi σ r) (g : Semi τ r) :=
  (g.toAddEquiv.trans f.symm.toAddEquiv).toAddMonoidHom

theorem ratio_inj (f : Semi σ r) (g : Semi τ r) : Function.Injective (ratio f g) :=
  f.symm.injective.comp g.injective

theorem ratio_scale (f : Semi σ r) (g : Semi τ r) (t : R) (v : Vec R r) :
    ratio f g (t • v) = (τ.trans σ.symm) t • ratio f g v := by
  change f.symm (g (t • v)) = _
  rw [scale,LinearEquiv.map_smulₛₗ]
  rfl

end Semi

theorem ImageMap.Induces.compare (hf : p.Induces (matrixAction b f) θ)
    (hg : p.Induces (matrixAction c g) θ) (x) (hx : x ∈ K) :
    ∃ d : Rˣ, ∀ v, diagram b x (Semi.ratio f g v) = d.val • Semi.ratio f g (diagram c x v) := by
  obtain ⟨a,eq⟩ := hf _ hx
  obtain ⟨a',eq'⟩ := hg _ hx
  have e := eq.trans eq'.symm
  rw [p.project_mem a,p.project_mem a'] at e
  obtain ⟨d,h⟩ := (p.same ⟨_,a⟩ ⟨_,a'⟩).mp (Carrier.of_val e)
  refine ⟨Units.mk0 (σ.symm d.val) ((map_ne_zero _).mpr d.ne_zero),fun v => ?_⟩
  have z := h (g v)
  change action f (diagram b x) _ = d.val • action g (diagram c x) _ at z
  rw [Semi.intertwine,Semi.apply_action] at z
  have t := congrArg f.symm z
  rw [f.symm_apply_apply,LinearEquiv.map_smulₛₗ] at t
  exact t

end

section

/-! ## Uniqueness up to a scalar of semilinear representatives -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
variable {K J : Subgroup (LinearGroup R (128+e))}
open Semi (matrixAction action)
variable {b c : Bool} {f : Semi σ (128+e)} {g : Semi τ (128+e)} {p : ImageMap K T}
  {θ : MulAut (Carrier T)}

def GraphAllowed (K : Subgroup (LinearGroup R r)) (b : Bool) :=
  b = true → K = special ⊤

theorem GraphAllowed.mem (allow : GraphAllowed K b) (x) (hx : x ∈ K) :
    diagram b x ∈ K := by
  cases b
  · exact hx
  rw [allow rfl] at hx ⊢
  exact ⟨trivial,MonoidHom.mem_ker.mpr (diagram_det _ (MonoidHom.mem_ker.mp hx.2))⟩

namespace ImageMap.Induces

theorem same_graph (hf : p.Induces (matrixAction b f) θ)
    (hg : p.Induces (matrixAction c g) θ) (af : GraphAllowed K b) (ag : GraphAllowed K c) :
    b = c := by
  cases b <;> cases c
  · rfl
  · have h : Reverses (Semi.ratio g f) := by
      intro x hx
      rw [← ag rfl] at hx
      exact hg.compare hf x hx
    exact (h.impossible (Semi.ratio_inj _ _)).elim
  · have h : Reverses (Semi.ratio f g) := by
      intro x hx
      rw [← af rfl] at hx
      exact hf.compare hg x hx
    exact (h.impossible (Semi.ratio_inj _ _)).elim
  rfl

theorem unique [Finite R] (hf : p.Induces (matrixAction b f) θ)
    (hg : p.Induces (matrixAction c g) θ) (af : GraphAllowed K b) (ag : GraphAllowed K c)
    (bet : Between K J) (act : ∀ {n} (v : J ≃ Fin n), Action (transportGroup v) (table v)) :
    b = c ∧ σ = τ ∧ ∃ a : Rˣ, ∀ v, g v = a.val • f v := by
  obtain rfl := hf.same_graph hg af ag
  have z : ProjectiveCentralizer K (Semi.ratio f g) := by
    intro x hx
    have h := hf.compare hg _ (af.mem x hx)
    rwa [diagram_sq] at h
  obtain ⟨eq,t,h⟩ := z.scalar bet act (Semi.ratio_inj _ _) (Semi.ratio_scale f g)
  refine ⟨rfl,RingEquiv.ext fun x => ?_,Units.mk0 (σ t.val) ((map_ne_zero _).mpr t.ne_zero),
    fun v => ?_⟩
  · have a : σ.symm (τ x) = x := DFunLike.congr_fun eq x
    rw [← a,σ.apply_symm_apply,a]
  have a := congrArg f (h v)
  change f (f.symm (g v)) = _ at a
  rw [f.apply_symm_apply,Semi.scale] at a
  exact a

end ImageMap.Induces

end

end SWP.ClassicalGeometry
