import DFA.MatrixUnits

/-!
# Compressing a long matrix product by linearity

Every product of matrices from a fixed alphabet is a linear
combination of at most d squared products of length at most
d squared, where d is the dimension. The same coefficients
work after simultaneous conjugation. This separates the depth
of matrix arithmetic from the cost of spelling group elements.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Module Submodule Matrix
variable {F K I : Type} [Field F] [Group K] [Fintype I] [DecidableEq I]

theorem compress (ρ : K →* Square I F) (P : K → Prop) (l : List K)
    (ok : ∀ x∈l, P x) :
    ∃ X : Type, ∃ (_ : Fintype X), ∃ (f : X → List K) (c : X → F),
      Fintype.card X≤Fintype.card I * Fintype.card I ∧
      (∀ i, (f i).length≤Fintype.card I * Fintype.card I) ∧
      (∀ i, ∀ x∈f i, P x) ∧ ∑ i, c i • ρ (f i).prod=ρ l.prod := by
  let d := Fintype.card I*Fintype.card I
  let value (u : List (Subtype P)) := ρ (u.map Subtype.val).prod
  have step (x : Subtype P) : ∃ A : End F (Square I F), ∀ u, value (x::u)=A (value u) :=
    ⟨LinearMap.mulLeft F (ρ x.val),fun u => by
      simp only [value,List.map_cons,List.prod_cons,map_mul,LinearMap.mulLeft_apply]⟩
  have dim : finrank F (Square I F)=d := by simp [d,Square,finrank_matrix]
  have h := LinearOrbit.short step dim.le (l.attachWith P ok)
  let B := {u : List (Subtype P) // u.length<d}
  let M (t : B) := value t.val
  have gen : ρ l.prod∈span F (Set.range M) := by
    have inc : LinearOrbit.level F value d≤span F (Set.range M) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact subset_span ⟨⟨u,hu⟩,rfl⟩
    have e := inc h
    have same : (l.attachWith P ok).map Subtype.val=l :=
      (List.attachWith_map_val (f:=id) ok).trans (List.map_id _)
    simpa only [value,same] using e
  obtain ⟨X,f,_,eq,ind⟩ := exists_linearIndependent' F M
  letI := ind.finite
  letI := Fintype.ofFinite X
  rw [← eq] at gen
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun F).mp gen
  refine ⟨X,inferInstance,fun i => (f i).val.map Subtype.val,c,
    ind.fintype_card_le_finrank.trans_eq dim,?_,?_,hc⟩
  · intro i
    rw [List.length_map]
    exact (f i).property.le
  intro i x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.property

end
end DFA.Revision.MatrixGroup
