import DFA.LengthPermutation
import DFA.NormalWeights

/-!
# Simple submodules and their translates
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

lemma undo (ρ : G →* End F V) (g : G) (x : V) : ρ g⁻¹ (ρ g x)=x := by
  rw [←End.mul_apply,←map_mul,inv_mul_cancel,map_one,End.one_apply]

lemma monic (ρ : G →* End F V) (g : G) : Injective (ρ g) :=
  LeftInverse.injective (g:=(ρ g⁻¹)) (undo ρ g)

structure Piece (ρ : G →* End F V) (W : Submodule F V) : Prop where
  live : W≠⊥
  stable : Stable ρ W
  least : ∀ D, D≤W → Stable ρ D → D≠⊥ → W≤D

lemma choose_piece [Finite V] (ρ : G →* End F V) (W : Submodule F V) (nz : W≠⊥)
    (s : Stable ρ W) : ∃ D≤W, Piece ρ D := by
  let A := {D : Submodule F V | D≤W ∧ D≠⊥ ∧ Stable ρ D}
  have ex : A.Nonempty := ⟨W,le_rfl,nz,s⟩
  obtain ⟨D,⟨sub,ne,st⟩,min⟩ := Set.Finite.exists_minimal_wrt id A (Set.toFinite _) ex
  exact ⟨D,sub,ne,st,fun U l p q => (min U ⟨l.trans sub,q,p⟩ l).le⟩

lemma any_piece [Finite V] [Nontrivial V] (ρ : G →* End F V) : ∃ W, Piece ρ W := by
  obtain ⟨W,_,s⟩ := choose_piece ρ ⊤ top_ne_bot (fun _ _ _ => Submodule.mem_top)
  exact ⟨W,s⟩

lemma Piece.irred (s : Piece ρ W) : Irred s.stable.action := by
  intro Y y
  by_cases null : Y=⊥
  · exact Or.inl null
  right
  have inj := Submodule.map_injective_of_injective W.subtype_injective
  apply inj
  rw [Submodule.map_subtype_top]
  refine le_antisymm (Submodule.map_subtype_le W Y) (s.least _ (Submodule.map_subtype_le _ _) ?_ ?_)
  · rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,y g v hv,rfl⟩
  exact fun e => null (inj (e.trans (Submodule.map_bot _).symm))

lemma Piece.apart (s : Piece ρ W) (u : Stable ρ D) (h : ¬ W≤D) : W⊓D=⊥ := by
  by_contra ne
  exact h ((s.least _ inf_le_left (fun g x hx =>
    ⟨s.stable g x hx.1,u g x hx.2⟩) ne).trans inf_le_right)

lemma dimension (ρ : G →* End F V) (g) (W : Submodule F V) :
    finrank F (W.map (ρ g))=finrank F W :=
  (Submodule.equivMapOfInjective _ (monic ρ g) W).finrank_eq.symm

lemma transport (ρ : G →* End F V) (g) (nz : W≠⊥) : W.map (ρ g)≠⊥ :=
  fun e => nz (Submodule.map_injective_of_injective (monic ρ g)
    (e.trans (Submodule.map_bot _).symm))

lemma move_back (ρ : G →* End F V) (g) (W : Submodule F V) :
    (W.map (ρ g)).map (ρ g⁻¹)=W := by
  ext v
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [undo]
  exact fun h => ⟨_,⟨_,h,rfl⟩,undo ρ g v⟩

lemma normal_translate [N.Normal] (s : Stable (ρ.comp N.subtype) W) (g : G) :
    Stable (ρ.comp N.subtype) (W.map (ρ g)) := by
  rintro x _ ⟨v,hv,rfl⟩
  let u : N := ⟨g⁻¹*x.val*g,by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› x.val x.property g⁻¹⟩
  refine ⟨_,s u v hv,?_⟩
  change ρ g (ρ (g⁻¹*x.val*g) v)=ρ x.val (ρ g v)
  rw [←End.mul_apply,←End.mul_apply,←map_mul,←map_mul,←mul_assoc,mul_inv_cancel_left]

lemma Piece.translate [N.Normal] (s : Piece (ρ.comp N.subtype) W) (g : G) :
    Piece (ρ.comp N.subtype) (W.map (ρ g)) := by
  refine ⟨transport _ _ s.live,normal_translate s.stable _,?_⟩
  intro D le st ne
  have sub := Submodule.map_mono (f:=ρ g⁻¹) le
  rw [move_back] at sub
  have good := s.least _ sub (normal_translate st _) (transport _ _ ne)
  have inc := Submodule.map_mono (f:=ρ g) good
  simpa only [show (D.map (ρ g⁻¹)).map (ρ g)=D by
    simpa only [inv_inv] using move_back ρ g⁻¹ D] using inc

lemma Piece.half [Finite V] [N.Normal] (h : Irred ρ) (s : Piece (ρ.comp N.subtype) W)
    (proper : W≠⊤) : 2*finrank F W≤finrank F V := by
  have no : ¬ Stable ρ W := fun all => proper ((h W all).resolve_left s.live)
  unfold Stable at no
  push_neg at no
  obtain ⟨g,x,hx,n⟩ := no
  have ne : ¬W.map (ρ g)≤W := fun le => n (le ⟨x,hx,rfl⟩)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (W.map (ρ g)) W
  rw [(s.translate g).apart s.stable ne,dimension] at d
  have l := Submodule.finrank_le (W.map (ρ g)⊔W)
  simp only [finrank_bot,add_zero] at d
  omega

end
end DFA.Revision.Composition
