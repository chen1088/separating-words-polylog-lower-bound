import DFA.NormalConstituent

/-!
# Automorphisms fixing a central kernel and its quotient

An automorphism of this kind differs from the identity by a
homomorphism from the quotient to the central kernel.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Subgroup
variable {G T B A : Type} [Group G] [Group T] [Group A] [Group B]
    {p : T →* B} {f : MulAut T} {d : ℕ}

structure Quiet (p : T →* B) (f : MulAut T) : Prop where
  above : ∀ x, p (f x)=p x
  below : ∀ x∈p.ker, f x=x

lemma Quiet.lift (h : Quiet p f) (onto : Surjective p) (c : p.ker≤center T) :
    ∃ u : B →* p.ker, ∀ x, (u (p x)).val=f x*x⁻¹ := by
  have inK (x) : f x*x⁻¹∈p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h.above,mul_inv_cancel]
  let v : T →* p.ker := {
    toFun := fun x => ⟨_,inK x⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := by
      intro x y
      apply Subtype.ext
      change f (x*y)*(x*y)⁻¹=f x*x⁻¹*(f y*y⁻¹)
      rw [map_mul,mul_inv_rev,mul_assoc (f x) x⁻¹,mem_center_iff.mp (c (inK y)) x⁻¹]
      simp only [mul_assoc] }
  have le : p.ker≤v.ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (Subtype.ext (mul_inv_eq_one.mpr (h.below x hx)))
  let u := p.liftOfRightInverseAux (surjInv onto) (rightInverse_surjInv onto) v le
  have eq (x) : u (p x)=v x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  exact ⟨u,fun x => congrArg Subtype.val (eq x)⟩

lemma generator_test {s : Finset B} (full : Subgroup.closure (s : Set B)=⊤) {p q : B →* A}
    (same : ∀ x∈s, p x=q x) : p=q := by
  apply MonoidHom.ext
  intro x
  have hx : x∈Subgroup.closure (s : Set B) := full.ge (mem_top x)
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact same y hy
  | one => rw [map_one,map_one]
  | inv a _ h => rw [map_inv,map_inv,h]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]

lemma root_count (A : Type) [Group A] [Finite A] [IsCyclic A] (m : ℕ) (pos : 0<m) :
    Nat.card {x : A // x^m=1} ≤ m := by
  letI := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le pos

theorem hom_size [Finite B] [Finite A] [IsCyclic A] (cap : Nat.card B≤2^d) :
    Nat.card (B →* A) ≤ 2^(d*d) := by
  obtain ⟨s,l,full⟩ := Verification.short_generators cap
  let R := {x : A // x^(Nat.card B)=1}
  let code (g : B →* A) (x : s) : R := ⟨g x.val,by rw [←map_pow,pow_card_eq_one',map_one]⟩
  have inj : Injective code := fun _ _ h =>
    generator_test full (fun x hx => congrArg Subtype.val (congrFun h ⟨x,hx⟩))
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥s),Fintype.card_coe,pow_mul]
  exact (Nat.pow_le_pow_left ((root_count A _ Nat.card_pos).trans cap) _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (l.trans (Descent.log_cap le_rfl)))

lemma aut_size [Finite B] (cap : Nat.card B≤2^d) : Nat.card (MulAut B)≤2^(d*d) := by
  obtain ⟨s,l,full⟩ := Verification.short_generators cap
  let code (g : MulAut B) (x : s) := g x.val
  have inj : Injective code := by
    intro g f e
    have eq : g.toMonoidHom=f.toMonoidHom := generator_test full
      (fun x hx => congrFun e ⟨x,hx⟩)
    exact MulEquiv.ext fun x => DFunLike.congr_fun eq x
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥s),Fintype.card_coe,pow_mul]
  exact (Nat.pow_le_pow_left cap _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (l.trans (Descent.log_cap le_rfl)))

theorem quiet_size [Finite G] [Finite T] [Finite B] [IsCyclic p.ker]
    (onto : Surjective p) (c : p.ker≤center T) (cap : Nat.card B≤2^d)
    (g : G →* MulAut T) (h : ∀ x, Quiet p (g x)) : price g≤d*d := by
  have a (f : g.range) : Quiet p f.val := by
    obtain ⟨_,x,rfl⟩ := f
    exact h x
  choose u he using fun f => (a f).lift onto c
  have inj : Injective u := by
    intro x y e
    apply Subtype.ext
    apply MulEquiv.ext
    intro z
    apply mul_right_cancel (b:=z⁻¹)
    rw [←he x z,←he y z,e]
  haveI : Finite (B →* p.ker) := Finite.of_injective (fun f => (f : B → p.ker))
    (fun _ _ e => MonoidHom.ext (congrFun e))
  exact by_size ((Nat.card_le_card_of_injective _ inj).trans (hom_size cap))

end
end DFA.Revision.Composition
