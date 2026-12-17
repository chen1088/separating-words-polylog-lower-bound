import DFA.ClassicalTags

/-!
# The high-dimensional data follow from the existing table input
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {F L T U : Type} [Field F] [Field L] [Fintype F] [Fintype L]
    [Group T] [Group U] {q d k n r : ℕ} {j : Mark q}

def identified : Feature := fun T _ _ q d => Natural T q d ∧ ∃ j, tag T q d j

variable [IsSimpleGroup T] [Fintype T]

lemma orth_mark (nt : Nonabelian T) (size : Fintype.card F=q) (big : 128≤k)
    (small : r=1 ∨ r=2) (x : Models.Omega T F k r) : identified T q (2*(k+1)+r) := by
  have p : r≤2 := by omega
  refine ⟨orth nt size big p x,?_⟩
  obtain ⟨D,img⟩ := x
  have c := img.projective ((Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _))
  rcases small with rfl | rfl
  · exact ⟨(3,encode size p D),inferInstance,nt,F,_,_,size,k,1,rfl,rfl,p,D,rfl,c⟩
  exact ⟨(4,encode size p D),inferInstance,nt,F,_,_,size,k,2,rfl,rfl,p,D,rfl,c⟩

lemma unit_mark (nt : Nonabelian T) (size : Fintype.card F=q)
    (big : 128≤Models.width d) (x : Models.Unitary T F q d) : identified T (q^2) d := by
  refine ⟨unit nt size big x,?_⟩
  obtain ⟨K,_,_,c,_,σ,hs,img⟩ := x
  unfold Models.width at big
  rw [if_neg (by omega : d≠3)] at img
  exact ⟨(1,fun _ _ => code c 0),inferInstance,nt,K,_,_,c,q,rfl,σ,hs,
    img.projective (Subgroup.subtype_injective _)⟩

lemma high_data (nt : Nonabelian T) (a : Verification.Family) (x : a.model T) :
    Extra identified T a := by
  cases a with
  | linear q f d tw =>
    obtain ⟨F,_,_,c,x⟩ := x
    intro h
    cases tw
    · exact ⟨lin nt c h x,(0,fun _ _ => code c 0),inferInstance,nt,F,_,_,c,x⟩
    exact unit_mark nt c h x
  | symplectic q f n odd =>
    obtain ⟨F,_,_,c,x⟩ := x
    intro h
    cases odd
    · refine ⟨symp nt c h x,(2,fun _ _ => code c 0),inferInstance,nt,F,inferInstance,inferInstance,c,?_⟩
      change Models.Symplectic T F (2*n/2)
      rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact x
    change identified T q (2*n+1)
    have y := orth_mark nt c h (r:=1) (.inl rfl) x
    rwa [Nat.sub_add_cancel (by omega : 1≤n)] at y
  | orthogonal q f n minus =>
    obtain ⟨F,_,_,c,x⟩ := x
    intro h
    have y := orth_mark nt c h (r:=2) (.inr rfl) x
    rwa [show 2*(n-2+1)+2=2*n by omega] at y
  | _ => trivial

def registry (h : Verification.Tables) : Registry Natural where
  tag T _ _ := tag T
  unique _ _ _ _ _ _ _ _ _ := tag_unique
  supply := by
    intro T _ _ _ nt
    rcases h T nt with alt | ⟨a,ord,x⟩
    · exact .inl alt
    exact .inr ⟨a,ord,x,high_data nt a x⟩

end
end DFA.Revision.ClassicalData
