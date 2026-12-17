import DFA.Reduction

/-!
# Corrections in two directions

A witness for the rank change can be given one column at a
time. This covers both a product of two reflections and the
remainder after all but two basis vectors have been fixed.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit

variable {F I Y : Type} [Field F] [Fintype I] [DecidableEq I]
    {A : Input Y} {d : ℕ}

abbrev V (I F : Type) := I → F
abbrev Op (I F : Type) [Field F] := Module.End F (V I F)
abbrev mat (L : Op I F) : Square I F := LinearMap.toMatrix' L

def axis (F : Type) [Field F] (i : I) : V I F := Pi.single i 1

omit [Fintype I] in
lemma axis_val (F : Type) [Field F] (i j : I) : axis F i j=if j=i then 1 else 0 :=
  Pi.single_apply _ _ _

lemma entry (M : Square I F) (i j : I) : (M *ᵥ axis F j) i=M i j := by
  rw [axis,mulVec_single_one,transpose_apply]

lemma mat_apply (L : Op I F) (x : V I F) : mat L *ᵥ x=L x := by
  rw [← toLin'_apply,mat,toLin'_toMatrix']

lemma mat_entry (L : Op I F) (i j : I) : mat L i j=L (axis F j) i := by
  rw [← entry (mat L) i j,mat_apply]

lemma two_directions (M : Square I F) (x y : V I F)
    (h : ∀ j, ∃ a b : F, M *ᵥ axis F j=axis F j+a • x+b • y) :
    Update (Fin 2) M := by
  choose a b w using h
  let U : Matrix I (Fin 2) F := Matrix.of fun i k => if k=0 then x i else y i
  let W : Matrix (Fin 2) I F := Matrix.of fun k j => if k=0 then a j else b j
  refine ⟨U,W,?_⟩
  ext i j
  have e := congrFun (w j) i
  rw [entry,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    axis_val] at e
  simp only [Matrix.sub_apply,e,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
    U,W,Matrix.of_apply,↓reduceIte,one_ne_zero]
  ring

def Fixed (M : Square I F) (S : Set I) := ∀ i∈S, M *ᵥ axis F i=axis F i

lemma at_end {M : Square I F} {S : Set I} (h : Fixed M S) {s t : I}
    (last : ∀ i, i∈S ∨ i=s ∨ i=t) : Update (Fin 2) M := by
  let v := fun i => M *ᵥ axis F i-axis F i
  apply two_directions M (v s) (v t)
  intro i
  rcases last i with hi|rfl|rfl
  · exact ⟨0,0,by simp [h i hi]⟩
  · exact ⟨1,0,by simp [v]⟩
  exact ⟨0,1,by simp [v]⟩

lemma read_mat {L : Y → Op I F}
    (h : ∀ j, Circuit.Vector A d (fun y => L y (axis F j))) :
    Entries A d (fun y => mat (L y)) := by
  intro i j
  exact (h j i).transport (fun _ => mat_entry _ i j)

lemma read_axis {M : Y → Square I F} (h : Entries A d M) (j : I) :
    Circuit.Vector A d (fun y => M y *ᵥ axis F j) :=
  fun i => (h i j).transport (fun _ => entry _ _ _)

end
end DFA.Revision.MatrixGroup
