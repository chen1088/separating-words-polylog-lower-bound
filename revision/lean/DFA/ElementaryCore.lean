import DFA.OneLine

/-!
# Elementary matrices in the normal core

A matrix which transports every elementary operation to a product
of such operations has the same property under multiplication.
Diagonal and elementary matrices suffice by Gaussian elimination.
-/
namespace DFA.Revision.MatrixGroup.Elementary
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}  {i j k : I}

def At (τ : G →* Square I F) (L : Subgroup G) (i j : I) (a : F) :=
  ∃ g∈L, τ g=transvection i j a

def Row (τ : G →* Square I F) (L : Subgroup G) (i : I) :=
  ∀ j, i≠j → ∀ a, At τ L i j a

def All (τ : G →* Square I F) (L : Subgroup G) := ∀ i, Row τ L i

def Carries (τ : G →* Square I F) (M : Square I F) :=
  ∀ L : Subgroup G, All τ L → ∀ i j, i≠j → ∀ a : F, ∃ g∈L, τ g*M=M*transvection i j a

def through (τ : G →* Square I F) (M : Square I F) (L : Subgroup G) : Subgroup G where
  carrier := {x | ∃ g∈L, τ g*M=M*τ x}
  one_mem' := ⟨1,L.one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨g,m,h⟩ ⟨t,n,k⟩
    exact ⟨g*t,L.mul_mem m n,by rw [map_mul,map_mul,mul_assoc,k,← mul_assoc,h,mul_assoc]⟩
  inv_mem' := by
    rintro x ⟨g,m,h⟩
    refine ⟨g⁻¹,L.inv_mem m,?_⟩
    calc
      _ = τ g⁻¹*(M*τ x)*τ x⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma carries_mul {M N : Square I F} (m : Carries τ M) (n : Carries τ N) : Carries τ (M*N) := by
  intro L h i j ne a
  have c : All τ (through τ M L) := by
    intro k l d b
    obtain ⟨x,hx,e⟩ := h k l d b
    exact ⟨x,by change ∃ g∈L, τ g*M=M*τ x; rw [e]; exact m L h k l d b,e⟩
  obtain ⟨x,⟨g,hg,p⟩,q⟩ := n _ c i j ne a
  exact ⟨g,hg,by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]⟩

lemma carries (τ : G →* Square I F) (x : G) : Carries τ (τ x) := by
  have n : (τ x).det≠0 := by
    intro z
    have det : (τ x*τ x⁻¹).det=1 := by rw [← map_mul,mul_inv_cancel,map_one,det_one]
    rw [det_mul,z,zero_mul] at det
    exact zero_ne_one det
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ _ n
  · intro d hd L h i j ne a
    rw [det_diagonal] at hd
    have nz : d j≠0 := fun eq => hd (Finset.prod_eq_zero (Finset.mem_univ j) eq)
    obtain ⟨g,hg,e⟩ := h i j ne (d i*a/d j)
    refine ⟨g,hg,?_⟩
    rw [e,transvection,transvection,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    congr 1
    ext k l
    rw [mul_diagonal,diagonal_mul]
    by_cases p : k=i
    · subst k
      by_cases q : l=j
      · subst l
        rw [StdBasisMatrix.apply_same,StdBasisMatrix.apply_same,div_mul_cancel₀ _ nz]
      simp [stdBasisMatrix,q,Ne.symm q]
    simp [stdBasisMatrix,p,Ne.symm p]
  · rintro ⟨k,l,kl,b⟩ L h i j ne a
    obtain ⟨g,hg,e⟩ := h k l kl b
    obtain ⟨x,hx,r⟩ := h i j ne a
    refine ⟨_,L.mul_mem (L.mul_mem hg hx) (L.inv_mem hg),?_⟩
    change τ (g*x*g⁻¹)*transvection k l b=transvection k l b*transvection i j a
    rw [← e,← r,← map_mul,inv_mul_cancel_right,map_mul]
  exact fun _ _ _ _ l r => carries_mul l r

lemma core (all : All τ L) (faith : Injective τ) {g : G} (ne : i≠j)
    (eq : τ g=transvection i j a) : g∈L.normalCore := by
  intro x
  obtain ⟨h,m,p⟩ := carries τ x L all i j ne a
  have e : x*g*x⁻¹=h := faith (by
    rw [map_mul,map_mul,eq,← p,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one])
  rw [e]
  exact m

lemma action (i j : I) (a : F) (w : V I F) :
    transvection i j a *ᵥ w=w + (a*w j) • axis F i := by
  rw [transvection,add_mulVec,one_mulVec]
  congr 1
  ext k
  by_cases h : k=i
  · subst k
    simp [mulVec,dotProduct,stdBasisMatrix,axis_val]
  simp [mulVec,dotProduct,stdBasisMatrix,h,Ne.symm h,axis_val]

lemma strong (all : All τ L) (faith : Injective τ) (ne : i≠j) : Strong τ L := by
  obtain ⟨g,_,e⟩ := all i j ne 1
  refine ⟨g,core all faith ne e,?_⟩
  rintro ⟨a,h⟩
  have q := congrFun (h (axis F j)) i
  rw [run,e,mulVecLin_apply,action] at q
  simp [axis_val,ne] at q

lemma oneLine (all : All τ L) (ne : i≠j) : OneLine τ L := by
  obtain ⟨g,m,e⟩ := all i j ne 1
  obtain ⟨h,n,u⟩ := all j i ne.symm 1
  refine ⟨axis F i,fun x => x i,run τ g,run τ h,?_,⟨g,m,rfl⟩,⟨h,n,rfl⟩,?_,?_,?_⟩
  · intro z
    have q := congrFun z i
    simp [axis_val] at q
  · intro x
    simp [run,e,u,action,axis_val]
  · intro v nz
    by_cases a : v i=0
    · obtain ⟨k,hk⟩ : ∃ k, v k≠0 := by
        by_contra! no
        exact nz (funext no)
      obtain ⟨x,hx,t⟩ := all i k (by rintro rfl; contradiction) 1
      exact ⟨x,hx,by simp [run,t,action,a,axis_val,hk]⟩
    exact ⟨1,L.one_mem,by rw [run_one]; exact a⟩
  intro W stable start
  have each (k : I) : axis F k∈W := by
    by_cases h : k=i
    · rw [h]; exact start
    obtain ⟨x,hx,t⟩ := all k i h 1
    have y := W.sub_mem (stable x hx _ start) start
    simpa [run,t,action,axis_val] using y
  apply top_unique
  intro x _
  rw [← coordinates_sum x]
  exact W.sum_mem fun k _ => W.smul_mem _ (each k)

end
end DFA.Revision.MatrixGroup.Elementary
