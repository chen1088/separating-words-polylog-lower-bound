import DFA.ElementaryCore
import DFA.AxisScaling

/-!
# Commutators of elementary matrices

Three distinct indices permit multiplication of entries. In the
full linear group every such matrix lies in the kernel of any
homomorphism to a solvable group.
-/
namespace DFA.Revision.MatrixGroup.Elementary
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F}  {i j k : I}

open Equiv

lemma step {x y : G} (jk : j≠k) (ik : i≠k)
    (hx : τ x=transvection i j a) (hy : τ y=transvection j k b) :
    τ ⁅x,y⁆=transvection i k (a*b) := by
  have e : τ (x*y)=transvection i k (a*b)*τ (y*x) := by
    rw [map_mul,map_mul,hx,hy]
    simp only [transvection,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
      StdBasisMatrix.mul_same,StdBasisMatrix.mul_of_ne _ _ _ _ ik.symm,
      StdBasisMatrix.mul_of_ne _ _ _ _ jk.symm,Matrix.mul_zero,zero_add,add_zero]
    abel
  rw [commutatorElement_def,map_mul,map_mul,e,mul_assoc _ (τ (y*x)),← map_mul τ (y*x) x⁻¹,mul_inv_cancel_right,
    mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]

lemma At.step (ha : At τ L i j a) (hb : At τ L j k b) (jk : j≠k) (ik : i≠k) :
    At τ L i k (a*b) := by
  obtain ⟨x,hx,e⟩ := ha
  obtain ⟨y,hy,f⟩ := hb
  exact ⟨⁅x,y⁆,by rw [commutatorElement_def]
                  exact L.mul_mem (L.mul_mem (L.mul_mem hx hy) (L.inv_mem hx)) (L.inv_mem hy),
    Elementary.step jk ik e f⟩

lemma third (l : 3≤Fintype.card I) (i j : I) : ∃ k, i≠k ∧ k≠j := by
  by_contra! h
  have sub : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro k _
    by_cases e : i=k
    · simp [e]
    simp [h k e]
  have a := (Finset.card_le_card sub).trans (Finset.card_insert_le i {j})
  rw [Finset.card_univ,Finset.card_singleton] at a
  omega

lemma lift_mat (full : FullLinear τ) (ij : i≠j) (a : F) : ∃ g, τ g=transvection i j a := by
  have inj : Injective (Matrix.toLin' (transvection i j a)) := by
    apply LeftInverse.injective (g:=Matrix.toLin' (transvection i j (-a)))
    intro x
    rw [← Matrix.toLin'_mul_apply,transvection_mul_transvection_same i j ij,neg_add_cancel,
      transvection_zero,Matrix.toLin'_one,LinearMap.id_apply]
  simpa only [mat,LinearMap.toMatrix'_toLin'] using full _ inj

lemma in_kernel [IsSolvable Q] (full : FullLinear τ) (l : 3≤Fintype.card I)
    (ij : i≠j) (a : F) : At τ π.ker i j a := by
  have aux (n : ℕ) : ∀ i j : I, i≠j → ∀ a : F,
      ∃ g : G, π g∈derivedSeries Q n ∧ τ g=transvection i j a := by
    induction n with
    | zero =>
      intro i j ij a
      obtain ⟨g,e⟩ := lift_mat full ij a
      exact ⟨g,Subgroup.mem_top _,e⟩
    | succ n ih =>
      intro i j ij a
      obtain ⟨k,ik,kj⟩ := third l i j
      obtain ⟨x,m,e⟩ := ih i k ik a
      obtain ⟨y,r,d⟩ := ih k j kj 1
      refine ⟨⁅x,y⁆,?_,by rw [step kj ij e d,mul_one]⟩
      rw [map_commutatorElement,derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator m r
  obtain ⟨n,h⟩ := IsSolvable.solvable (G:=Q)
  obtain ⟨g,m,e⟩ := aux n i j ij a
  rw [h,Subgroup.mem_bot] at m
  exact ⟨g,m,e⟩

lemma At.seed (h : At τ π.ker i j a) : Forces π.ker 1 (fun L => At τ L i j a) := by
  obtain ⟨x,m,e⟩ := h
  exact Forces.of_one m (fun _ u => ⟨x,u,e⟩)

def Link (τ : G →* Square I F) (L : Subgroup G) (i j : I) := ∀ a, At τ L i j a

lemma links [Fintype F] [IsSolvable Q] (full : FullLinear τ) (l : 3≤Fintype.card I)
    (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    Forces π.ker 4 (fun L => Link τ L i j ∧ Link τ L i k) := by
  obtain ⟨z,_,gen⟩ := cyclic_units (F:=F)
  have seed {u v : I} (ne : u≠v) (a : F) := (in_kernel (π:=π) full l ne a).seed
  apply (((seed ij 1).both (seed jk z)).both ((seed jk 1).both (seed jk.symm 1))).use
  rintro L ⟨⟨s,t⟩,h,k'⟩
  have first : Link τ L i j := by
    intro a
    by_cases az : a=0
    · exact ⟨1,L.one_mem,by rw [map_one,az,transvection_zero]⟩
    obtain ⟨n,rfl⟩ := gen _ az
    clear az
    induction n with
    | zero => rw [pow_zero]; exact s
    | succ n ih =>
      simpa only [pow_succ,mul_one] using (ih.step t jk ik).step k' jk.symm ij
  exact ⟨first,fun a => by simpa only [mul_one] using (first a).step h jk ik⟩

end
end DFA.Revision.MatrixGroup.Elementary
