import DFA.CentralSection

/-!
# Central kernels and scalar matrices

The natural representation of the kernel is used on the entire
vector space. The rank-one argument identifies its center.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K G Q T : Type} [Field F] [Fintype I] [DecidableEq I]
  [Group K] [Group G] [Group Q] [Group T]
  {τ : G →* Square I F} {ρ : K →* Square I F} {π : G →* Q}

lemma scalar (abs : Absolute ρ) {x : K} (hx : x∈Subgroup.center K) :
    ∃ c : F, ρ x=c • (1 : Square I F) := by
  obtain ⟨c,hc⟩ := abs.schur (MatrixGroup.run ρ x) (by
    intro y v
    rw [← run_mul,← run_mul,Subgroup.mem_center_iff.mp hx y])
  refine ⟨c,?_⟩
  ext i j
  rw [← run_entry,smul_apply,Matrix.one_apply]
  have e := congrFun (hc (axis F j)) i
  rw [Pi.smul_apply,axis_val] at e
  exact e

lemma center (inj : Injective ρ) {x : K} {c : F} (h : ρ x=c • (1 : Square I F)) :
    x∈Subgroup.center K := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply inj
  rw [map_mul,map_mul,h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

lemma scalar_kernel [IsSimpleGroup T] (inj : Injective ρ) (abs : Absolute ρ)
    (nt : Nonabelian T) (h : Verification.Models.Projective K T) :
    ∃ p : K →* T, MatrixGroup.Projective ρ p := by
  obtain ⟨p,onto,z⟩ := h
  refine ⟨p,inj,onto,fun x y => ⟨fun e => ?_,?_⟩⟩
  · have m : x*y⁻¹∈p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    obtain ⟨c,hc⟩ := scalar abs (z m)
    exact ⟨c,by
      have a := congrArg (· * ρ y) hc
      dsimp only at a
      rwa [← map_mul,inv_mul_cancel_right,Matrix.smul_mul,Matrix.one_mul] at a⟩
  rintro ⟨c,hc⟩
  have d : x*y⁻¹∈Subgroup.center K := center inj (c:=c) (by
    rw [map_mul,hc,Matrix.smul_mul,← map_mul,mul_inv_cancel,map_one])
  have e := MonoidHom.mem_ker.mp (center_kernel onto nt d)
  rwa [map_mul,map_inv,mul_inv_eq_one] at e

lemma from_geometry [Fintype F] [IsSolvable Q]
    (geom : Ambient τ) (cov : Cover ρ τ π) (large : 128≤Fintype.card I) :
    Absolute ρ ∧ Nonabelian K := by
  obtain ⟨_,_,m,u⟩ := geometry_forces (π:=π) geom cov.faith large
  obtain ⟨⟨g,hg,not_scalar⟩,line⟩ := u π.ker m
  have abs := line.absolute cov
  refine ⟨abs,?_⟩
  obtain ⟨x,rfl⟩ := (cov.ker g).mp (π.ker.normalCore_le hg)
  by_contra bad
  have cx : x∈Subgroup.center K := Subgroup.mem_center_iff.mpr fun y =>
    by by_contra ne; exact bad ⟨y,x,ne⟩
  obtain ⟨c,hc⟩ := scalar abs cx
  apply not_scalar
  refine ⟨c,fun v => ?_⟩
  rw [MatrixGroup.run,cov.agree,hc,mulVecLin_apply,← Absolute.imageAt_apply,map_smul,
      Absolute.imageAt_apply,Matrix.one_mulVec]

theorem build [Fintype F] [Fintype G] [Fintype K] [Fintype Q] [IsSolvable Q]
    [Fintype T] [IsSimpleGroup T] {q d : ℕ} (inj : Injective ρ)
    (geom : Ambient τ) (cov : Cover ρ τ π) (large : 128≤Fintype.card I)
    (ord : Fintype.card F=q) (dim : Fintype.card I≤d) (size : Fintype.card Q≤q^36)
    (nt : Nonabelian T) (c : Nonabelian K → Verification.Models.Projective K T) :
    Natural T q d := by
  obtain ⟨abs,na⟩ := from_geometry geom cov large
  obtain ⟨p,h⟩ := scalar_kernel inj abs nt (c na)
  exact ⟨_,dim,⟨F,I,K,G,Q,ρ,τ,p,π,ord,rfl,large,h,geom,cov,size⟩⟩

end
end DFA.Revision.ClassicalData
