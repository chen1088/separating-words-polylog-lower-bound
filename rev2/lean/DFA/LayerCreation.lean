import DFA.LayerDescent
import DFA.Centralizer

/-!
# Creation by conjugating a bounded number of words
-/

/-! If no nonidentity short element has small support, a bounded
tuple of conjugates distinguishes every element of the layer. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l d : ℕ} {A Γ : Finset E} {D : Finset (↥A)}

def fixedBall (S : Set (Perm E)) (l : ℕ) (A : Finset E) :=
  {g | Sampling.Cost S l g ∧ Fixed A g}

lemma fixed_positive (S : Set (Perm E)) (l : ℕ) (A : Finset E) :
    0 < Fintype.card (fixedBall S l A) :=
  Fintype.card_pos_iff.mpr ⟨1,.one _ _,fun _ _ => rfl⟩

lemma OrbitData.identify (o : OrbitData A R Γ)
    (avoid : ¬Witness S (2*l)) {a b : Subgroup.closure R}
    (pa : Sampling.Cost S l a.val) (pb : Sampling.Cost S l b.val)
    (few : 4*(o.act (b*a⁻¹)).support.card ≤ Γ.card) : a=b := by
  by_contra ne
  have nz : b.val*a.val⁻¹ ≠ 1 :=
    fun h => ne (Subtype.ext (mul_inv_eq_one.mp h).symm)
  apply avoid
  rw [two_mul]
  exact ⟨_,pb.mul pa.inv,nz,o.support _ few⟩

lemma equal_conjugates {G : Type} [Group G] {a b y : G}
    (eq : a⁻¹*y*a=b⁻¹*y*b) : b*a⁻¹*y=y*(b*a⁻¹) := by
  calc
    _ = b*(a⁻¹*y*a)*a⁻¹ := by simp [mul_assoc]
    _ = b*(b⁻¹*y*b)*a⁻¹ := by rw [eq]
    _ = _ := by simp [mul_assoc]

lemma Layer.distinguish (h : Layer S l A D R) (o : OrbitData A R Γ)
    (avoid : ¬Witness S (2*layerCost (Fintype.card E) l))
    {Y : Finset (Perm (↥Γ))} (central : CentralSmall Y)
    {a b : Subgroup.closure R} (pa : a.val ∈ R) (pb : b.val ∈ R)
    (all : ∀ y ∈ Y, ∃ g : Subgroup.closure R, o.act g=y ∧ a⁻¹*g*a=b⁻¹*g*b) :
    a=b := by
  apply o.identify avoid (h.short _ pa) (h.short _ pb)
  have bound := central (o.act (b*a⁻¹)) (by
    intro y hy
    obtain ⟨g,rfl,e⟩ := all y hy
    rw [← map_mul,← map_mul,equal_conjugates e])
  rw [Fintype.card_coe] at bound
  omega

lemma Layer.conjugate_fixed (h : Layer S l A D R) {a g : Subgroup.closure R} (fix : Fixed A g.val) :
    Fixed A (a⁻¹*g*a).val := by
  intro x hx
  have f := fix _ ((h.preserves _ a.property x).mp hx)
  change a.val⁻¹ (g.val (a.val x))=x
  rw [f,Perm.inv_apply_self]

end
end DFA.DiameterProof

/-! The supply of words fixing the initial list, counted before the
next applications of the splitting lemma. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l : ℕ} {A Γ : Finset E} {D : Finset (↥A)}

def creationCost (n r l : ℕ) := 2*layerCost n l + centralLength r*(3*layerCost n l)

theorem Layer.create (h : Layer S l A D R) (o : OrbitData A R Γ)
    (avoid : ¬Witness S (2*layerCost (Fintype.card E) l))
    (rich : Rich o.alphabet) (big : 2^64 ≤ Γ.card) :
    Fintype.card R ≤
      Fintype.card (fixedBall S (creationCost (Fintype.card E) Γ.card l) A)^5 := by
  obtain ⟨Y,size,word,central⟩ := central_words rich (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe] at word
  let T := Subgroup.closure R
  let L := layerCost (Fintype.card E) l
  have up (y : ↥Y) : ∃ g : T, Sampling.Cost S (centralLength Γ.card*(3*L)) g.val ∧
      Fixed A g.val ∧ o.act g=y.val := o.lift_word h (word _ y.property)
  choose g cost fix ag using up
  let b (a : R) : T := ⟨a.val,Subgroup.subset_closure a.property⟩
  let W := fixedBall S (creationCost (Fintype.card E) Γ.card l) A
  have mem (a : R) (y : ↥Y) : ((b a)⁻¹*g y*b a).val ∈ W := by
    refine ⟨?_,h.conjugate_fixed (fix y)⟩
    have c := (h.short _ a.property).inv.conjugate (cost y)
    rw [inv_inv] at c
    exact c
  let f := fun a : R => fun y : ↥Y => (⟨_,mem a y⟩ : W)
  have inj : Function.Injective f := by
    intro a a' eq
    have e : b a=b a' := by
      apply h.distinguish o avoid central a.property a'.property
      intro y hy
      let i : ↥Y := ⟨y,hy⟩
      exact ⟨g i,ag i,Subtype.ext (congrArg (fun w : W => w.val) (congrFun eq i))⟩
    exact Subtype.ext (congrArg (fun t : T => t.val) e)
  apply (Fintype.card_le_of_injective f inj).trans
  rw [Fintype.card_fun,Fintype.card_coe]
  exact Nat.pow_le_pow_right (fixed_positive _ _ _) size

end
end DFA.DiameterProof
