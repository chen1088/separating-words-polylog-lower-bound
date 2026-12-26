import DFA.MatrixUnits

/-!
# Lifting the observed conjugates

Two changes of rank at most m in dimension greater than 2m have
a common nonzero fixed vector. Thus a projective identification
between them is an equality of matrices.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Sampling
variable {F I J K T : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J]
    [Group K] [Group T] {ρ : K →* Square I F} {p : K →* T}

structure Projective (ρ : K →* Square I F) (p : K →* T) : Prop where
  faith : Injective ρ
  onto : Surjective p
  scalar : ∀ x y : K, p x=p y ↔ ∃ c : F, ρ x=c • ρ y

lemma common [Fintype F] (large : 2*Fintype.card J<Fintype.card I)
    (V W : Matrix J I F) :
    ∃ v : I → F, v≠0 ∧ V *ᵥ v=0 ∧ W *ᵥ v=0 := by
  let f (v : I → F) := (V *ᵥ v,W *ᵥ v)
  have bad : ¬Injective f := by
    intro h
    have le := Fintype.card_le_of_injective f h
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,← pow_add,← two_mul] at le
    exact not_le_of_gt (pow_lt_pow_right₀ Fintype.one_lt_card large) le
  unfold Injective at bad
  push_neg at bad
  obtain ⟨x,y,e,ne⟩ := bad
  refine ⟨x-y,sub_ne_zero.mpr ne,?_,?_⟩
  · rw [mulVec_sub,sub_eq_zero]
    exact congrArg Prod.fst e
  rw [mulVec_sub,sub_eq_zero]
  exact congrArg Prod.snd e

lemma fixes {M : Square I F} {U : Matrix I J F} {V : Matrix J I F} {v : I → F}
    (h : M-1=U*V) (zero : V *ᵥ v=0) : M *ᵥ v=v := by
  rw [sub_eq_iff_eq_add.mp h,add_mulVec,one_mulVec,← mulVec_mulVec,zero,mulVec_zero,zero_add]

lemma unique_update [Fintype F] {M N : Square I F}
    (large : 2*Fintype.card J<Fintype.card I) (hm : Update J M) (hn : Update J N)
    {c : F} (e : M=c • N) : M=N := by
  obtain ⟨U,V,h⟩ := hm
  obtain ⟨A,B,k⟩ := hn
  obtain ⟨v,nz,q,t⟩ := common large V B
  have r := congrArg (Absolute.imageAt v) e
  rw [map_smul,Absolute.imageAt_apply,Absolute.imageAt_apply,fixes h q,fixes k t] at r
  have one : c=1 := by
    have z : (c-1) • v=0 := by rw [sub_smul,one_smul,← r,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right nz)
  rwa [one,one_smul] at e

lemma Projective.unique [Fintype F] (m : Projective ρ p)
    (large : 2*Fintype.card J<Fintype.card I) {x y : K}
    (hx : Update J (ρ x)) (hy : Update J (ρ y)) (same : p x=p y) : x=y := by
  obtain ⟨c,h⟩ := (m.scalar _ _).mp same
  exact m.faith (unique_update large hx hy h)

lemma under_conj (p : K →* T) (u z : K) : p (u*z*u⁻¹) = p u*p z*(p u)⁻¹ := by
  rw [map_mul,map_mul,map_inv]

def watch (s : T → K) (z : K) (y : T) : conjugates z :=
  ⟨s y*z*(s y)⁻¹,s y,rfl⟩

lemma watched {s : T → K} (h : RightInverse s p) (z : K) (y : T) :
    p (watch s z y).val=Mixed.diag T 1 (p z) y := by
  change p (s y*z*(s y)⁻¹)=MulAut.conj (y^1) (p z)
  rw [under_conj,h y,pow_one]
  rfl

lemma Projective.works [Fintype F] (m : Projective ρ p)
    (large : 2*Fintype.card J<Fintype.card I) {z : K} (hz : Update J (ρ z)) :
    Injective (fun u : conjugates z => p u.val) := by
  rintro ⟨_,g,rfl⟩ ⟨_,t,rfl⟩ h
  exact Subtype.ext (m.unique large (hz.conjugate g) (hz.conjugate t) h)

end
end DFA.Revision.MatrixGroup
