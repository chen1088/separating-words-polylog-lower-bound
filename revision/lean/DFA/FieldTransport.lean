import DFA.OrthogonalModel

/-!
# Transport of the defining groups under a field isomorphism
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I J F L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field F] [Field L]

section
variable {G H : Type} [Group G] [Group H]

def restrictEquiv (e : G ≃* H) {S : Subgroup G} {U : Subgroup H}
    (p : ∀ x, x∈S ↔ e x∈U) : S ≃* U :=
  (e.subgroupMap S).trans (MulEquiv.subgroupCongr (by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Subgroup.map_equiv_eq_comap_symm,Subgroup.mem_comap]
    change e.symm (e x) ∈ S ↔ _
    rw [e.symm_apply_apply,p]))

def commEquiv (e : G ≃* H) : commutator G ≃* commutator H :=
  (e.subgroupMap _).trans (MulEquiv.subgroupCongr (by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective]
    rfl))

end

def slEquiv (I : Type) [Fintype I] [DecidableEq I] (e : F ≃+* L) : SL I F ≃* SL I L where
  toFun := SpecialLinearGroup.map e.toRingHom
  invFun := SpecialLinearGroup.map e.symm.toRingHom
  left_inv _ := SpecialLinearGroup.ext _ _ (fun _ _ => e.symm_apply_apply _)
  right_inv _ := SpecialLinearGroup.ext _ _ (fun _ _ => e.apply_symm_apply _)
  map_mul' := map_mul _

variable (e : F ≃+* L) {M : Square I F} {N : Square I L} {σ : F →+* F} {τ : L →+* L}

lemma pull_map (a : ∀ x, e (σ x)=τ (e x)) (b : M.map e.toRingHom=N) (A : SL I F) :
    (pull σ M A).map e.toRingHom=pull τ N (slEquiv I e A) := by
  have c : (SpecialLinearGroup.map σ A).val.map e.toRingHom=
      (SpecialLinearGroup.map τ (slEquiv I e A)).val := by
    ext i j
    exact a _
  rw [Models.pull,Models.pull,Matrix.map_mul,Matrix.map_mul,transpose_map,c,b]
  rfl

def formEquiv (a : ∀ x, e (σ x)=τ (e x)) (b : M.map e.toRingHom=N) :
    isometries σ M ≃* isometries τ N :=
  restrictEquiv (slEquiv I e) (by
    intro A
    change pull σ M A=M ↔ pull τ N (slEquiv I e A)=N
    rw [← (Matrix.map_injective e.toRingHom.injective).eq_iff]
    exact Eq.to_iff (congrArg₂ Eq (pull_map e a b A) b))

lemma quad_map (b : M.map e.toRingHom=N) (A : SL I F) (x : Matrix I Unit F) :
    quad M (A.val*x)=quad M x ↔
      quad N ((slEquiv I e A).val*x.map e.toRingHom)=quad N (x.map e.toRingHom) := by
  rw [← (Matrix.map_injective e.toRingHom.injective).eq_iff]
  simp only [quad,Matrix.map_mul,transpose_map,b]
  rfl

lemma orth_map (b : M.map e.toRingHom=N) (A : SL I F) :
    A∈orthogonal M ↔ slEquiv I e A∈orthogonal N := by
  constructor
  · intro a y
    let x := y.map e.symm.toRingHom
    have eq : x.map e.toRingHom=y := by ext i j; exact e.apply_symm_apply _
    rw [← eq]
    exact (quad_map e b A x).mp (a _)
  exact fun a x => (quad_map e b A x).mpr (a _)

def omegaEquiv (b : M.map e.toRingHom=N) :
    commutator (orthogonal M) ≃* commutator (orthogonal N) :=
  commEquiv (restrictEquiv (slEquiv I e) (orth_map e b))

end
end DFA.Revision.ClassicalData
