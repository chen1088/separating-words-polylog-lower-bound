import DFA.PairedBlock

/-!
# The block is an isometry

Checking the pairings of the axes suffices for the sesquilinear
form. In the orthogonal case we also check the values of the
quadratic form on those axes and use polarization on partial sums.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Block
variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]
  {H : Geometry I F} {k m : ℕ} {u : (Fin m × Bool) ↪ I}

lemma Geometry.basis_check (L : Op I F)
    (test : ∀ i j, H.B (L (axis F i)) (L (axis F j))=H.B (axis F i) (axis F j))
    (quad : ∀ i, H.Q (L (axis F i))=H.Q (axis F i)) : H.Isometry L := by
  have keep (v w : V I F) : H.B (L v) (L w)=H.B v w := by
    rw [← coordinates_sum v,map_sum,H.sum_left,H.sum_left]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul,H.scale_left,H.scale_left,← coordinates_sum w,map_sum,map_sum,map_sum]
    simp only [map_smul,test]
  refine ⟨keep,?_⟩
  intro v
  rcases H.kind with ⟨h,_⟩|⟨scale,polar⟩
  · rw [h,h]
  conv_lhs => rw [← coordinates_sum v]
  conv_rhs => rw [← coordinates_sum v]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add,polar,polar,keep,ih,map_smul,scale,scale,quad]

namespace Block
omit [DecidableEq I] in
lemma space (D : Order I (2*k)) : Fintype.card I ≤ 2*k+2 := by
  obtain ⟨s,t,h⟩ := D.tail
  let f : Fin (2*k) ⊕ Bool → I := Sum.elim (fun i => D.name i.val) (fun b => if b then t else s)
  have onto : Surjective f := by
    intro i
    rcases h i with ⟨j,hj,e⟩|rfl|rfl
    · exact ⟨Sum.inl ⟨j,hj⟩,e⟩
    · exact ⟨Sum.inr false,rfl⟩
    exact ⟨Sum.inr true,rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_surjective f onto

def index (a : Fin m × Bool) := if a.2 then 2*a.1.val+1 else 2*a.1.val

lemma index_inj : Injective (index (m:=m)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  cases b <;> cases c <;> simp [index] at e ⊢ <;> omega

lemma index_bound (a : Fin m × Bool) : index a<2*m := by
  unfold index
  split <;> omega

def place (D : Hyperbolic H k) (l : m≤k) : (Fin m × Bool) ↪ I where
  toFun a := D.order.name (index a)
  inj' := by
    intro a b e
    apply index_inj
    rcases lt_trichotomy (index a) (index b) with h|h|h
    · exact False.elim (D.order.fresh _ (by have := index_bound b; omega) ⟨_,h,e⟩)
    · exact h
    exact False.elim (D.order.fresh _ (by have := index_bound a; omega) ⟨_,h,e.symm⟩)

def Paired (H : Geometry I F) (u : (Fin m × Bool) ↪ I) :=
  ∀ i : Fin m, H.Pair (u (i,false)) (u (i,true))

omit [Fintype I] in
lemma paired (D : Hyperbolic H k) (l : m≤k) : Paired H (place D l) :=
  fun i => D.pairs i.val (by omega)

omit [Fintype I] in
lemma within (p : Paired H u) (i : Fin m) (b : Bool) :
    H.Isotropic (axis F (u (i,b))) := by
  cases b
  · exact (p i).first
  exact (p i).second

omit [Fintype I] in
lemma paired_zero (p : Paired H u) (i : Fin m) (b : Bool) (j : I)
    (a : j≠u (i,false)) (c : j≠u (i,true)) :
    H.B (axis F (u (i,b))) (axis F j)=0 := by
  cases b
  · exact ((p i).side j a c).1
  exact ((p i).side j a c).2

omit [Fintype I] in
lemma pairs_in (p : Paired H u) (x : Even m) (i j : Fin m) (b c : Bool) :
    H.B (axis F (u (x.val i,b))) (axis F (u (x.val j,c)))=
    H.B (axis F (u (i,b))) (axis F (u (j,c))) := by
  by_cases e : j=i
  · subst j
    cases b <;> cases c
    · rw [(p _).first.1,(p _).first.1]
    · rw [(p _).dual,(p _).dual]
    · rw [H.swap,H.swap (axis F (u (i,true))),(p _).dual,(p _).dual]
    rw [(p _).second.1,(p _).second.1]
  have h := x.val.injective.ne e
  rw [paired_zero p _ _ _ (by simp [h]) (by simp [h]),
    paired_zero p _ _ _ (by simp [e]) (by simp [e])]

lemma isometry (p : Paired H u) (x : Even m) : H.Isometry (act u F x) := by
  have cross (i : Fin m) (b : Bool) (j : I) (h : j∉Set.range u) :
      H.B (axis F (u (i,b))) (axis F j)=0 :=
    paired_zero p i b j (fun e => h ⟨_,e.symm⟩) (fun e => h ⟨_,e.symm⟩)
  apply Geometry.basis_check
  · intro i j
    rw [on_axis,on_axis]
    by_cases hi : i∈Set.range u
    · obtain ⟨⟨a,b⟩,rfl⟩ := hi
      rw [inside]
      by_cases hj : j∈Set.range u
      · obtain ⟨⟨d,c⟩,rfl⟩ := hj
        rw [inside,pairs_in p]
      rw [outside u x hj,cross _ _ _ hj,cross _ _ _ hj]
    rw [outside u x hi]
    by_cases hj : j∈Set.range u
    · obtain ⟨⟨a,b⟩,rfl⟩ := hj
      rw [inside,Geometry.orth (cross _ _ _ hi),Geometry.orth (cross _ _ _ hi)]
    rw [outside u x hj]
  intro i
  rw [on_axis]
  by_cases hi : i∈Set.range u
  · obtain ⟨⟨a,b⟩,rfl⟩ := hi
    rw [inside,(within p _ _).2,(within p _ _).2]
  rw [outside u x hi]

end Block
end
end DFA.Revision.MatrixGroup
