import DFA.ThreeBlocks

/-!
# Counting a product of opposite unipotent blocks

In a product U D V, the middle diagonal block is that of D.
The rest of its column determines U. Cancellation then recovers V.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {I J K G T P W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [Group G] [Group T] [Fintype T] [Fintype P] [Fintype W]

omit [Fintype J] [DecidableEq J] in
lemma sl_right_cancel {A B : Matrix J I K} (D : SL I K)
    (eq : A*D.val=B*D.val) : A=B := by
  have h := congrArg (fun C => C*(D⁻¹).val) eq
  simpa only [Matrix.mul_assoc,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
    SpecialLinearGroup.coe_one, Matrix.mul_one] using h

/-- The middle block has a fixed diagonal entry, so the product
can be counted after passing to the projective group. -/
theorem ScalarImage.count {ρ : G →* SL (Space I J) K}
    (image : ScalarImage ρ T) (inj : Injective ρ)
    (u d : P → G) (m : W → G)
    (M N : P → Matrix I I K) (R S : P → Matrix I J K) (X Y : P → Matrix J I K)
    (A : W → Matrix I I K) (D : W → SL I K)
    (up : ∀ x, ρ (u x)=above (M x) (R x) (X x))
    (down : ∀ y, ρ (d y)=below (N y) (S y) (Y y))
    (mid : ∀ a, (ρ (m a)).val = blocks (A a) 0 0 0 (D a).val 0 0 0 1)
    (up_det : ∀ x x', M x=M x' → X x=X x' → x=x')
    (down_det : ∀ y y', N y=N y' → Y y=Y y' → y=y')
    (uniq : Injective D) (i : I) (norm : ∀ a, (D a).val i i=1) :
    Fintype.card P * (Fintype.card W * Fintype.card P) ≤ Fintype.card T := by
  obtain ⟨p,_,z⟩ := image
  let w (x : P) (a : W) (y : P) := u x * m a * d y
  have form (x : P) (a : W) (y : P) :
      (ρ (w x a y)).val =
        blocks (A a + (M x * (D a).val)*N y + R x*Y y)
          (M x * (D a).val) ((M x * (D a).val)*S y + R x)
          ((D a).val*N y) (D a).val ((D a).val*S y)
          ((X x*(D a).val)*N y + Y y) (X x*(D a).val) (X x*(D a).val*S y + 1) := by
    simp only [w,map_mul,SpecialLinearGroup.coe_mul,up,mid,down,above,below,blocks_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have fixed (x : P) (a : W) (y : P) :
      (ρ (w x a y)).val (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr i)) = 1 := by
    rw [form]
    exact norm a
  suffices Injective (fun t : P × W × P => p (w t.1 t.2.1 t.2.2)) by
    simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ this
  rintro ⟨x,a,y⟩ ⟨x',a',y'⟩ eq
  have same := fixed_diagonal p ρ z (fixed x a y) (fixed x' a' y') eq
  have entries := same
  rw [form,form] at entries
  obtain ⟨_,mm,_,_,dd,_,_,xx,_⟩ := blocks_inj entries
  have := uniq (show D a=D a' from Subtype.ext dd)
  subst a'
  have := up_det _ _ (sl_right_cancel (D a) mm) (sl_right_cancel (D a) xx)
  subst x'
  have e : w x a y = w x a y' := inj (Subtype.ext same)
  have low := congrArg (fun t => (ρ t).val)
    (show d y = d y' from mul_left_cancel e)
  simp only [down,below] at low
  obtain ⟨_,_,_,nn,_,_,yy,_,_⟩ := blocks_inj low
  rw [down_det _ _ nn yy]

end
end DFA.Verification.Models
