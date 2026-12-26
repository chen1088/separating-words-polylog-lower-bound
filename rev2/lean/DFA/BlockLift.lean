import DFA.BlockForm

/-!
# Placing the paired block in the covering group

Since the alternating group is perfect, its image dies in the
solvable quotient of the full group. The resulting block survives
projectivization by the uniqueness of a small rank change.
-/
namespace DFA.Revision.MatrixGroup.Block
noncomputable section
open Classical Function

variable {I F K G Q T : Type} [Field F] [Fintype I] [DecidableEq I]
  [Group K] [Group G] [Group Q] [Group T]
  {ρ : K →* Square I F} {τ : G →* Square I F} {q : G →* Q} {p : K →* T}

lemma contained (geom : Ambient τ) (dim : 128≤Fintype.card I) :
    ∃ u : Slot ↪ I, ∀ x : Small, ∃ g : G, τ g=matrices u F x := by
  rcases geom with gl|⟨H,k,_,⟨D⟩,full⟩
  · obtain ⟨u⟩ := Embedding.nonempty_of_card_le (α:=Slot) (β:=I) (by rw [slots]; omega)
    exact ⟨u,fun x => gl _ (injective u x)⟩
  have k8 : 8≤k := by have := space D.order; omega
  exact ⟨place D k8,fun x => full.2 _ (isometry (paired D k8) x)⟩

lemma pull {A B D : Type} [Monoid A] [Monoid B] [Monoid D]
    (a : A →* D) (b : B →* D) (h : Injective b)
    (cover : ∀ x, ∃ y, b y=a x) : ∃ f : A →* B, ∀ x, b (f x)=a x := by
  choose f hf using cover
  exact ⟨⟨⟨f,h (by rw [hf,map_one,map_one])⟩,fun x y => h (by
    change b (f (x*y))=b (f x*f y)
    rw [map_mul,hf,hf,hf,map_mul])⟩,hf⟩

lemma dies [IsSolvable Q] {m : ℕ} (l : 8≤m) (f : Even m →* Q) (x : Even m) : f x=1 := by
  letI := Alt.alt_simple (E:=Fin m) (by simpa)
  have good : ⁅(⊤ : Subgroup (Even m)),⊤⁆=⊤ :=
    Series.perfect (Alt.alt_nonab (by rw [Fintype.card_fin]; omega))
  have up (n : ℕ) : (⊤ : Subgroup (Even m)).map f ≤ derivedSeries Q n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [derivedSeries_succ]
      refine le_trans ?_ (Subgroup.commutator_mono ih ih)
      rw [← Subgroup.map_commutator,good]
  obtain ⟨n,h⟩ := IsSolvable.solvable (G:=Q)
  have e : f x∈derivedSeries Q n := up n ⟨x,Subgroup.mem_top _,rfl⟩
  rwa [h,Subgroup.mem_bot] at e

lemma lift [IsSolvable Q] (geom : Ambient τ) (full : Cover ρ τ q)
    (h : Injective ρ) (dim : 128≤Fintype.card I) :
    ∃ (u : Slot ↪ I) (a : Small →* K), ∀ x, ρ (a x)=matrices u F x := by
  obtain ⟨u,hg⟩ := contained geom dim
  obtain ⟨f,hf⟩ := pull _ _ full.faith hg
  refine ⟨u,pull _ _ h ?_⟩
  intro x
  obtain ⟨a,ha⟩ := (full.ker (f x)).mp (dies le_rfl (q.comp f) x)
  exact ⟨a,by rw [← full.agree,ha,hf]⟩

theorem factors [IsSolvable Q] [Fintype F] (geom : Ambient τ) (full : Cover ρ τ q)
    (m : Projective ρ p) (dim : 128≤Fintype.card I) :
    ∃ a : Small →* K, Nonempty (Factors a ρ Slot) ∧ Injective (p.comp a) := by
  obtain ⟨u,a,ha⟩ := lift geom full m.faith dim
  have low (x) : Update Slot (ρ (a x)) := by rw [ha]; exact update u x
  choose U V h using (fun x => low x)
  refine ⟨a,⟨⟨U,V,h⟩⟩,?_⟩
  intro x y e
  have same := m.unique (J:=Slot) (by rw [slots]; omega) (low x) (low y) e
  apply distinct (F:=F) u
  rw [← ha,← ha,same]

end
end DFA.Revision.MatrixGroup.Block
