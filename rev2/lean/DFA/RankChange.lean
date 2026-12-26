import DFA.OrbitBudget
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rank changes in a matrix representation

We witness the rank bound by two rectangular factors. This gives
both a count of possible matrices and a uniform exponent on the
whole collection. In particular the exponent can be used in an
arbitrary direct power.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Sampling
variable {F I J K : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [Group K]

abbrev Square (I F : Type) := Matrix I I F

def Update (J : Type) [Fintype J] (M : Square I F) :=
  ∃ U : Matrix I J F, ∃ V : Matrix J I F, M-1=U*V

variable {M N P : Square I F} {ρ : K →* Square I F}

lemma Update.inv (h : Update J M) (e : N*M=1) : Update J N := by
  obtain ⟨A,B,w⟩ := h
  refine ⟨-(N*A),B,?_⟩
  rw [Matrix.neg_mul,Matrix.mul_assoc,← w,Matrix.mul_sub,e,Matrix.mul_one,neg_sub]

lemma Update.conj (h : Update J M) (e : N*P=1) : Update J (N*M*P) := by
  obtain ⟨A,B,w⟩ := h
  refine ⟨N*A,B*P,?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc N A B,← w,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,e]

lemma Update.mul (h : Update J M) (k : Update J N) : Update (J ⊕ J) (M*N) := by
  obtain ⟨A,B,w⟩ := h
  obtain ⟨U,V,t⟩ := k
  refine ⟨Matrix.fromCols A U, Matrix.fromRows (B*N) V,?_⟩
  rw [Matrix.fromCols_mul_fromRows,← Matrix.mul_assoc,← w,← t,Matrix.sub_mul,Matrix.one_mul]
  abel

lemma Update.inverse {x : K} (h : Update J (ρ x)) : Update J (ρ x⁻¹) :=
  h.inv (by rw [← map_mul,inv_mul_cancel,map_one])

lemma Update.conjugate {x : K} (h : Update J (ρ x)) (g : K) :
    Update J (ρ (g*x*g⁻¹)) := by
  rw [map_mul,map_mul]
  exact h.conj (by rw [← map_mul,mul_inv_cancel,map_one])

lemma Update.change {x : K} (h : Update J (ρ x)) (y : K) :
    Update (J ⊕ J) (ρ ⁅x,y⁆) := by
  rw [commutatorElement_def,mul_assoc,mul_assoc,map_mul,← mul_assoc y]
  exact h.mul (h.inverse.conjugate y)

variable [Fintype F]

lemma count (I J F : Type) [Fintype I] [Fintype J] [Fintype F] [DecidableEq I] [DecidableEq J] :
    Fintype.card (Matrix I J F)=(Fintype.card F)^(Fintype.card J*Fintype.card I) := by
  rw [← Fintype.card_congr Matrix.of,Fintype.card_fun,Fintype.card_fun,pow_mul]

lemma count_pair (I J F : Type) [Fintype I] [Fintype J] [Fintype F] [DecidableEq I] [DecidableEq J] :
    Fintype.card (Matrix I J F × Matrix J I F)=Fintype.card F^(2*Fintype.card J*Fintype.card I) := by
  rw [Fintype.card_prod,count,count,← pow_add]
  congr 1
  ring

lemma count_code {X Y Z : Type} [Fintype X] [Fintype Y]
    {f : X → Z} (inj : Injective f) (g : Y → Z) (code : ∀ x, ∃ y, f x=g y) :
    Fintype.card X≤Fintype.card Y := by
  choose y hy using code
  apply Fintype.card_le_of_injective y
  exact fun x z eq => inj ((hy x).trans ((congrArg g eq).trans (hy z).symm))

lemma size_bound {X : Type} [Fintype X] (f : X → Square I F) (inj : Injective f)
    (h : ∀ x, Update J (f x)) :
    Fintype.card X≤Fintype.card F^(2*Fintype.card J*Fintype.card I) := by
  refine le_trans ?_ (count_pair I J F).le
  apply count_code inj (fun uv : Matrix I J F × Matrix J I F => uv.1*uv.2+1)
  intro x
  obtain ⟨U,V,w⟩ := h x
  exact ⟨(U,V),sub_eq_iff_eq_add.mp w⟩

lemma Update.class_size [Fintype K] (faith : Injective ρ) {x : K} (h : Update J (ρ x)) :
    Fintype.card (conjugates x)≤Fintype.card F^(2*Fintype.card J*Fintype.card I) := by
  apply size_bound (fun u : conjugates x => ρ u.val) (faith.comp Subtype.val_injective)
  rintro ⟨_,g,rfl⟩
  exact h.conjugate g

end
end DFA.Revision.MatrixGroup
