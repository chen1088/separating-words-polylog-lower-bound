import DFA.FormReduction

/-!
# Permuting groups of coordinate axes

With eight pairs the diagonal action on the two copies of the eight points has
support in a fixed set of sixteen columns. We retain the actual
factorization through these columns for use in the matrix reader.
-/
namespace DFA.Revision.MatrixGroup.Block
noncomputable section
open Classical Function Equiv Matrix

abbrev Small := ↥(alternatingGroup (Fin 8))
abbrev Slot := Fin 8 × Bool

lemma simple : IsSimpleGroup Small := Alt.alt_simple (Fintype.card_fin _).ge
lemma na : Sampling.Nonabelian Small := Alt.alt_nonab (by simp)
lemma small : Fintype.card Small ≤ Nat.factorial 8 := by
  apply (Fintype.card_le_of_injective _ (alternatingGroup (Fin 8)).subtype_injective).trans
  rw [Fintype.card_perm,Fintype.card_fin]

lemma slots : Fintype.card Slot=16 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]

abbrev Even (m : ℕ) := ↥(alternatingGroup (Fin m))

variable {m : ℕ} {B : Type}

def diagonal : (Even m) →* Perm (Fin m × B) where
  toFun x := x.val.prodCongr (Equiv.refl _)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

variable {I F : Type} [Field F] (u : (Fin m × B) ↪ I)

def move : (Even m) →* Perm I :=
  (Perm.extendDomainHom (Equiv.ofInjective u u.injective)).comp diagonal

lemma inside (x : Even m) (i : Fin m) (b : B) :
    move u x (u (i,b))=u (x.val i,b) :=
  Perm.extendDomain_apply_image (diagonal x) (Equiv.ofInjective u u.injective) (i,b)

lemma outside (x : Even m) {i : I} (h : i∉Set.range u) : move u x i=i :=
  Perm.extendDomain_apply_not_subtype (diagonal x) (Equiv.ofInjective u u.injective) h

lemma faith [Nonempty B] : Injective (move u) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  intro x y h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have e := congrArg (fun z : Perm I => z (u (i,b))) h
  change move u x _=move u y _ at e
  rw [inside,inside] at e
  exact congrArg Prod.fst (u.injective e)

def act (F : Type) [Field F] (x : Even m) : Op I F where
  toFun v i := v (move u x⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma one_act : act u F 1=1 := by
  ext v i
  change v (move u 1⁻¹ i)=v i
  rw [inv_one,map_one,Perm.one_apply]

lemma mul_act (x y : Even m) : act u F (x*y)=act u F x*act u F y := by
  ext v i
  change v (move u (x*y)⁻¹ i)=v (move u y⁻¹ (move u x⁻¹ i))
  rw [_root_.mul_inv_rev,map_mul,Perm.mul_apply]

lemma injective (x : Even m) : Injective (act u F x) := by
  apply LeftInverse.injective (g:=act u F x⁻¹)
  intro v
  rw [← Module.End.mul_apply,← mul_act,inv_mul_cancel,one_act]
  rfl

variable [DecidableEq I]

lemma on_axis (x : Even m) (i : I) : act u F x (axis F i)=axis F (move u x i) := by
  ext j
  change axis F i (move u x⁻¹ j)=_
  simp only [axis_val,map_inv,Perm.inv_eq_iff_eq]

variable [Fintype I]

def matrices (F : Type) [Field F] : (Even m) →* Square I F where
  toFun x := mat (act u F x)
  map_one' := by rw [one_act]; exact LinearMap.toMatrix'_one
  map_mul' x y := by rw [mul_act]; exact LinearMap.toMatrix'_mul _ _

lemma distinct [Nonempty B] : Injective (matrices u F) := by
  intro x y e
  apply faith u
  ext i
  have h := congrArg (fun M : Square I F => M *ᵥ axis F i) e
  change mat (act u F x) *ᵥ _=mat (act u F y) *ᵥ _ at h
  rw [mat_apply,mat_apply,on_axis,on_axis] at h
  by_contra ne
  have d := congrFun h (move u x i)
  simp [axis_val,ne] at d

lemma update (u : Slot ↪ I) (x : Small) : Update Slot (matrices u F x) := by
  let M := mat (act u F x)
  let U : Matrix I Slot F := Matrix.of fun i a => (M-1) i (u a)
  let W : Matrix Slot I F := Matrix.of fun a j => if j=u a then 1 else 0
  refine ⟨U,W,?_⟩
  change M-1=_
  ext i j
  by_cases hj : j∈Set.range u
  · obtain ⟨a,rfl⟩ := hj
    simp [Matrix.mul_apply,U,W,Embedding.apply_eq_iff_eq]
  have none (a) : j≠u a := fun h => hj ⟨_,h.symm⟩
  have fix : M i j=(1 : Square I F) i j := by
    rw [← entry M i j,← entry (1 : Square I F),one_mulVec]
    unfold M
    rw [mat_apply,on_axis,outside u x hj]
  simp [Matrix.mul_apply,W,none,fix]

end
end DFA.Revision.MatrixGroup.Block
