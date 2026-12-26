import DFA.NormalWeights

/-!
# The center in a linear image

Conjugation by the group acts linearly on the endomorphism
space. Its fixed vectors are the commuting endomorphisms.
A one-dimensional invariant subspace is fixed pointwise by
the derived subgroup.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {N : Subgroup G} {v : V} {χ : N → F}
    {x y g : G} {L : End F V}

lemma cancel {a b : End F V} (h : a*ρ x=b*ρ x) : a=b := by
  have e := congrArg (· * ρ x⁻¹) h
  simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using e

lemma line (h : ∀ x∈N, ∃ c : F, ρ x v=c • v) (hg : g∈⁅N,N⁆) : ρ g v=v := by
  let U : Subgroup G := {
    carrier := {x | ρ x v=v}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change ρ x v=v at hx
      change ρ y v=v at hy
      exact show ρ (x*y) v=v from by rw [map_mul,End.mul_apply,hy,hx]
    inv_mem' := by
      intro x hx
      change ρ x v=v at hx
      change ρ x⁻¹ v=v
      have eq := congrArg (ρ x⁻¹) hx
      rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at eq }
  have same (x y) (hx : x∈N) (hy : y∈N) : ρ x (ρ y v)=ρ y (ρ x v) := by
    obtain ⟨a,ha⟩ := h x hx
    obtain ⟨b,hb⟩ := h y hy
    rw [ha,hb,map_smul,map_smul,ha,hb,smul_comm]
  suffices ⁅N,N⁆≤U from this hg
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change ρ ⁅x,y⁆ v=v
  rw [commutatorElement_def,map_mul,map_mul,End.mul_apply,End.mul_apply,
    same _ _ (N.inv_mem hx) (N.inv_mem hy),← End.mul_apply,← End.mul_apply,
    ← map_mul,← map_mul,mul_inv_cancel_right,mul_inv_cancel,map_one,End.one_apply]

def spin (ρ : G →* End F V) : G →* End F (End F V) where
  toFun g := {
    toFun A := ρ g*A*ρ g⁻¹
    map_add' := fun A B => by simp only [mul_add,add_mul]
    map_smul' := fun c A => by simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc] }
  map_one' := by
    apply LinearMap.ext
    intro A
    change ρ 1*A*ρ (1:G)⁻¹=A
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro A
    change ρ (x*y)*A*ρ (x*y)⁻¹=ρ x*(ρ y*A*ρ y⁻¹)*ρ x⁻¹
    simp only [map_mul,mul_inv_rev,mul_assoc]

lemma spin_apply (ρ : G →* End F V) (g : G) (L : End F V) :
    spin ρ g L=ρ g*L*ρ g⁻¹ := rfl

lemma spin_group (ρ : G →* End F V) (g x : G) :
    spin ρ g (ρ x)=ρ (g*x*g⁻¹) := by rw [spin_apply,map_mul,map_mul]

lemma spin_mul (ρ : G →* End F V) (g : G) (A B : End F V) :
    spin ρ g (A*B)=spin ρ g A*spin ρ g B := by
  rw [spin_apply,spin_apply,spin_apply]
  simp only [mul_assoc]
  rw [← mul_assoc (ρ g⁻¹) (ρ g),← map_mul,inv_mul_cancel,map_one,one_mul]

lemma spin_iff : spin ρ g L=L ↔ L*ρ g=ρ g*L := by
  rw [spin_apply]
  constructor
  · intro e
    rw [← e,mul_assoc _ (ρ g⁻¹) (ρ g),← map_mul,inv_mul_cancel,map_one,mul_one,e]
  intro e
  rw [← e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

def center (ρ : G →* End F V) (N : Subgroup G) : Subgroup G where
  carrier := {g | g∈N ∧ ∀ x∈N, spin ρ g (ρ x)=ρ x}
  one_mem' := ⟨N.one_mem,fun x _ => by rw [map_one,End.one_apply]⟩
  mul_mem' := by
    rintro a b ⟨ha,u⟩ ⟨hb,w⟩
    exact ⟨N.mul_mem ha hb,fun x hx => by rw [map_mul,End.mul_apply,w x hx,u x hx]⟩
  inv_mem' := by
    rintro a ⟨ha,u⟩
    refine ⟨N.inv_mem ha,?_⟩
    intro x hx
    have e := congrArg (spin ρ a⁻¹) (u x hx)
    rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at e

instance center_normal [N.Normal] : (center ρ N).Normal where
  conj_mem := by
    rintro a ⟨ha,h⟩ g
    refine ⟨Subgroup.Normal.conj_mem ‹N.Normal› _ ha g,?_⟩
    intro x hx
    have k := h _ (Subgroup.Normal.conj_mem ‹N.Normal› _ hx g⁻¹)
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply,spin_group,k,spin_group]
    simp [mul_assoc]

lemma center_comm (a b : center ρ N) : ρ a.val*ρ b.val=ρ b.val*ρ a.val :=
  spin_iff.mp (b.property.2 a.val a.property.1)

end
end DFA.Revision.Solvable
