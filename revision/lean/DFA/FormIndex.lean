import DFA.ClearingPairs

/-!
# The order of a solvable quotient of the full isometry group

Each coset needs only the pairings between at most six remaining
basis vectors and their images. This rough estimate will suffice.
-/
namespace DFA.Revision.MatrixGroup.Geometry.Frame
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F} {m : ℕ}

open Block
variable (D : H.Frame τ π)

abbrev Ends := (Fin 2 × Bool) ⊕ Bool

lemma remaining : ∃ v : Ends → I, ∀ i, i∈D.later 2 ∨ i∈Set.range v := by
  obtain ⟨t,cover⟩ := D.tail
  let v : Ends → I := Sum.elim (fun p => D.u (⟨p.1.val,by have := D.hn; omega⟩,p.2)) t
  refine ⟨v,fun i => ?_⟩
  rcases cover i with ⟨⟨j,b⟩,rfl⟩|⟨b,rfl⟩
  · rcases le_or_gt 2 j.val with h|h
    · exact .inl ⟨j,h,b,rfl⟩
    exact .inr ⟨Sum.inl (⟨j.val,h⟩,b),rfl⟩
  exact .inr ⟨Sum.inr b,rfl⟩

include D in
theorem quotient [Fintype F] [Fintype Q] (faith : Injective τ) (onto : Surjective π) :
    Fintype.card Q≤Fintype.card F^36 := by
  choose g hg tag using D.clear onto
  obtain ⟨v,r⟩ := D.remaining
  let code (a : Q) (i j : Ends) := H.B (axis F (v i)) (run τ (g a) (axis F (v j)))
  have inj : Injective code := by
    intro a b h
    have e (i j : I) : H.B (axis F i) (run τ (g a) (axis F j))=
        H.B (axis F i) (run τ (g b) (axis F j)) := by
      rcases r j with hj|⟨z,rfl⟩
      · rw [hg a _ hj,hg b _ hj]
      rcases r i with hi|⟨t,rfl⟩
      · have t (c) := (D.full.1 (g c)).1 (axis F i) (axis F (v z))
        simpa only [hg _ i hi] using (t a).trans (t b).symm
      exact congrFun (congrFun h t) z
    have same (j : I) : run τ (g a) (axis F j)=run τ (g b) (axis F j) := by
      apply sub_eq_zero.mp
      apply H.separate
      intro i
      rw [map_sub,e,sub_self]
    have eq : g a=g b := by
      apply faith
      ext i j
      rw [← run_entry,← run_entry]
      exact congrFun (same j) i
    exact (tag a).symm.trans ((congrArg π eq).trans (tag b))
  apply (Fintype.card_le_of_injective code inj).trans
  rw [Fintype.card_fun,Fintype.card_fun,← pow_mul,Fintype.card_sum,Fintype.card_bool,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

end
end DFA.Revision.MatrixGroup.Geometry.Frame
