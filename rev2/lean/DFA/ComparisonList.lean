import DFA.HyperbolicList

/-!
# Coverage of the comparison list

Any vector perpendicular to the previous columns and to the
entire list is perpendicular to every basis vector. Thus the
list detects every possible image of the new column.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I : Type} [Field F] [DecidableEq I] {H : Geometry I F}
  {i j : I} {S : Set I}

def Split (H : Geometry I F) (S : Set I) :=
  ∀ k∈S, ∀ t∉S, H.B (axis F k) (axis F t)=0

def Nice (H : Geometry I F) (S : Set I) (i : I) (w : V I F) :=
  H.Isotropic w ∧ H.Perp S w ∧ (w=axis F i ∨ H.B (axis F i) w≠0)

structure ListData (H : Geometry I F) (S : Set I) (i : I) where
  item : I → V I F
  good : ∀ k, H.Nice S i (item k)
  detects : ∀ x, H.Perp S x → x≠0 → ∃ k, H.B (item k) x≠0

namespace Partners

variable (P : H.Partners S i j) (clean : H.Split S)

include P clean in
lemma one_item (k : I) : ∃ w, H.Nice S i w ∧ (k=i → w=axis F i) ∧
    (k=j → w=axis F j) ∧ ∀ x, H.Perp S x → H.B (axis F i) x=0 → H.B (axis F j) x=0 →
      H.B w x=0 → H.B (axis F k) x=0 := by
  have e : H.Nice S i (axis F i) := ⟨P.pair.first,P.left,.inl rfl⟩
  have f : H.Nice S i (axis F j) :=
    ⟨P.pair.second,P.right,.inr (P.pair.dual ▸ one_ne_zero)⟩
  by_cases left : k=i
  · subst k
    exact ⟨_,e,fun _ => rfl,fun h => (P.apart h).elim,fun _ _ h _ _ => h⟩
  by_cases right : k=j
  · subst k
    exact ⟨_,f,fun h => (left h).elim,fun _ => rfl,fun _ _ _ h _ => h⟩
  by_cases old : k∈S
  · exact ⟨_,e,fun h => (left h).elim,fun h => (right h).elim,fun _ p _ _ _ => p _ old⟩
  obtain ⟨u,v⟩ := P.pair.side k left right
  obtain ⟨a,iso⟩ := H.choose_scalar P.pair.first P.pair.second P.pair.dual u v
  refine ⟨_,⟨iso,?_,.inr ?_⟩,fun h => (left h).elim,fun h => (right h).elim,?_⟩
  · intro s hs
    rw [map_add,map_add,map_smul,P.left s hs,P.right s hs,clean s hs k old]
    simp
  · rw [map_add,map_add,map_smul,P.pair.dual,u,P.pair.first.1]
    simp
  intro x _ fst snd last
  rwa [H.add_left,H.add_left,H.scale_left,fst,snd,mul_zero,zero_add,add_zero] at last

include P clean in
theorem list [Fintype I] : Nonempty (H.ListData S i) := by
  choose w good left right hit using P.one_item clean
  refine ⟨w,good,fun x perp nz => ?_⟩
  by_contra! all
  have a := all i
  have b := all j
  rw [left i rfl] at a
  rw [right j rfl] at b
  exact nz (H.separate _ (fun k => hit k x perp a b (all k)))

end Partners
end
end DFA.Revision.MatrixGroup.Geometry
