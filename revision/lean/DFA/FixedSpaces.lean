import DFA.Constituents

/-!
# Maximal kernels on nonzero submodules
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

def space (ρ : G →* End F V) (K : Subgroup G) : Submodule F V where
  carrier := {v | ∀ x∈K, ρ x v=v}
  add_mem' := fun {u v} hu hv x hx => by rw [map_add,hu x hx,hv x hx]
  zero_mem' := fun x _ => map_zero _
  smul_mem' := fun c v hv x hx => by rw [map_smul,hv x hx]

lemma fixed_iff {v : V} : v ∈ space ρ K ↔ ∀ x∈K, ρ x v=v := Iff.rfl

def atPoint (ρ : G →* End F V) (v : V) : Subgroup G where
  carrier := {x | ρ x v=v}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => by
    change ρ x v=v at hx
    change ρ y v=v at hy
    change ρ (x*y) v=v
    rw [map_mul,End.mul_apply,hy,hx]
  inv_mem' := fun {x} h => (congrArg (ρ x⁻¹) (show ρ x v=v from h).symm).trans (undo _ _ _)

lemma joined {A B : Subgroup G} {v : V} (a : v∈space ρ A) (b : v∈space ρ B) :
    v∈space ρ (A⊔B) := by
  have le : A⊔B ≤ atPoint ρ v := sup_le (fun _ e => fixed_iff.mp a _ e)
    (fun _ e => fixed_iff.mp b _ e)
  exact fixed_iff.mpr fun x hx => le hx

lemma space_shift (ρ : G →* End F V) (K : Subgroup G) (g : G) :
    (space ρ K).map (ρ g) ≤ space ρ (move g K) := by
  rintro _ ⟨v,hv,rfl⟩
  apply fixed_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  change ρ (g*x*g⁻¹) (ρ g v) = _
  rw [←End.mul_apply,←map_mul,inv_mul_cancel_right,map_mul,End.mul_apply,fixed_iff.mp hv x hx]

lemma space_stable (ρ : G →* End F V) (h : N≤K.normalizer) :
    Stable (ρ.comp N.subtype) (space ρ K) := by
  intro g v hv
  have a := space_shift ρ K g.val
  rw [(move_eq _ _).mpr (h g.property)] at a
  exact a ⟨v,hv,rfl⟩

structure Carrier (ρ : G →* End F V) (N K : Subgroup G) : Prop where
  sub : K≤N
  norm : N≤K.normalizer
  live : space ρ K ≠ ⊥

def Sound (ρ : G →* End F V) :=
  ∀ N : Subgroup G, N.Normal → ∀ K, Carrier ρ N K → K=⊥

lemma Carrier.conj [N.Normal] (h : Carrier ρ N K) (g : G) : Carrier ρ N (move g K) := by
  have e : move g N=N := (move_eq _ _).mpr (Subgroup.le_normalizer_of_normal (Subgroup.mem_top _))
  refine ⟨(Subgroup.map_mono h.sub).trans e.le,?_,?_⟩
  · intro x hx
    have a : x∈move g N := e.ge hx
    obtain ⟨u,hu,rfl⟩ := a
    apply (move_eq _ _).mp
    change move (g*u*g⁻¹) (move g K)=_
    rw [move_mul,inv_mul_cancel_right,←move_mul,(move_eq _ _).mpr (h.norm hu)]
  exact fun eq => transport ρ g h.live (bot_unique ((space_shift ρ K g).trans eq.le))

structure Maximal (ρ : G →* End F V) (N K : Subgroup G) : Prop extends Carrier ρ N K where
  ne : K≠⊥
  most : ∀ L, Carrier ρ N L → Nat.card L≤Nat.card K

variable [Finite G]
attribute [local instance] finite_subgroups

lemma max_exists (h : ¬Sound ρ) :
    ∃ N : Subgroup G, N.Normal ∧ ∃ K, Maximal ρ N K := by
  unfold Sound at h
  push_neg at h
  obtain ⟨A,n,B,a,nz⟩ := h
  let S := {C : Subgroup G | Carrier ρ A C}
  obtain ⟨K,b,top⟩ := Set.Finite.exists_maximal_wrt (fun L : Subgroup G => Nat.card L)
    S (Set.toFinite _) ⟨B,a⟩
  have most (L : Subgroup G) (hl : Carrier ρ A L) : Nat.card L≤Nat.card K :=
    le_of_not_gt fun g => g.ne (top L hl g.le)
  refine ⟨A,n,K,b,?_,most⟩
  intro e
  have q := most B a
  rw [e,Subgroup.card_bot] at q
  exact nz (Subgroup.eq_of_le_of_card_ge bot_le (by rwa [Subgroup.card_bot])).symm

omit [Finite G] in
lemma Maximal.conj [N.Normal] (h : Maximal ρ N K) (g : G) : Maximal ρ N (move g K) := by
  have inj : Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  refine ⟨h.toCarrier.conj g,?_,?_⟩
  · exact fun e => h.ne (Subgroup.map_injective inj (e.trans (Subgroup.map_bot _).symm))
  intro L a
  unfold move
  rw [Subgroup.card_map_of_injective inj]
  exact h.most _ a

lemma unique_kernel {A B : Subgroup G} (a : Maximal ρ N A) (b : Maximal ρ N B)
    {v : V} (nz : v≠0) (u : v ∈ space ρ A) (w : v ∈ space ρ B) : A=B := by
  have both : Carrier ρ N (A⊔B) := by
    refine ⟨sup_le a.sub b.sub,?_,(Submodule.ne_bot_iff _).mpr ⟨v,joined u w,nz⟩⟩
    intro x hx
    apply (move_eq _ _).mp
    unfold move
    rw [Subgroup.map_sup]
    exact congrArg₂ (· ⊔ ·) ((move_eq _ _).mpr (a.norm hx)) ((move_eq _ _).mpr (b.norm hx))
  exact (Subgroup.eq_of_le_of_card_ge le_sup_left (a.most _ both)).trans
    (Subgroup.eq_of_le_of_card_ge le_sup_right (b.most _ both)).symm

end
end DFA.Revision.Composition
