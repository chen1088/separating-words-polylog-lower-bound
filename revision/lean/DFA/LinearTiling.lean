import DFA.KernelLabels

/-!
# A direct sum of simple submodules meeting all labels
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : G →* End F V} {W D : Submodule F V} {N K : Subgroup G}

open Finset
variable [N.Normal] {s : Finset (Tile ρ N)}

instance [Finite V] [Finite G] : Finite (Tile ρ N) := by
  apply Finite.of_injective (fun t : Tile ρ N => (t.W,t.i))
  rintro ⟨a,i,u,x⟩ ⟨b,j,v,y⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

def total (s : Finset (Tile ρ N)) := s.sup Tile.W

lemma total_contains {t : Tile ρ N} (a : t∈s) : t.W≤total s :=
  Finset.le_sup (f:=Tile.W) a

lemma total_stable (s : Finset (Tile ρ N)) :
    Stable (ρ.comp (labelAction ρ N).ker.subtype) (total s) := by
  intro g
  change total s ≤ (total s).comap (ρ g.val)
  apply Finset.sup_le
  intro t ht v hv
  exact total_contains ht (t.simple.stable g v hv)

lemma separates {t : Tile ρ N} (ne : ¬t.W≤total s) (j : Labels ρ N) {a b : V}
    (u : a∈t.W) (w : b∈total s) (fixed : a+b∈space ρ j.val) :
    a∈space ρ j.val ∧ b∈space ρ j.val := by
  have joint (g) (hg : g∈j.val) : ρ g a=a ∧ ρ g b=b := by
    have ker : g∈(labelAction ρ N).ker := label_kernel _ N (j.property.sub hg)
    have eq := fixed_iff.mp fixed g hg
    rw [map_add] at eq
    have rel : ρ g a - a=b-ρ g b := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm b]
      exact eq
    have mem : ρ g a - a ∈ t.W ⊓ total s := by
      refine ⟨t.W.sub_mem (t.simple.stable ⟨g,ker⟩ a u) u,?_⟩
      rw [rel]
      exact (total s).sub_mem w (total_stable s ⟨g,ker⟩ b w)
    rw [t.simple.apart (total_stable s) ne,Submodule.mem_bot] at mem
    exact ⟨sub_eq_zero.mp mem,(sub_eq_zero.mp (rel.symm.trans mem)).symm⟩
  exact ⟨fixed_iff.mpr (fun g hg => (joint g hg).1),fixed_iff.mpr (fun g hg => (joint g hg).2)⟩

structure Direct (s : Finset (Tile ρ N)) : Prop where
  size : finrank F (total s)=∑ t∈s, finrank F t.W
  seen : ∀ i : Labels ρ N, ∀ v∈total s, v≠0 → v∈space ρ i.val → i∈s.image Tile.i

lemma empty_direct : Direct (∅ : Finset (Tile ρ N)) := by
  constructor
  · simp [total]
  intro i v hv nz _
  exact (nz (by simpa [total] using hv)).elim

lemma Direct.add [Finite V] [Finite G] (h : Direct s) {t : Tile ρ N}
    (ne : ¬ t.W ≤ total s) : Direct (insert t s) := by
  have fresh : t∉s := fun e => ne (total_contains e)
  have eq : total (insert t s)=t.W ⊔ total s := Finset.sup_insert
  constructor
  · have d := Submodule.finrank_sup_add_finrank_inf_eq t.W (total s)
    rw [t.simple.apart (total_stable s) ne,finrank_bot,add_zero] at d
    rw [eq,d,h.size,sum_insert fresh]
  intro i v hv nz fix
  rw [eq,Submodule.mem_sup] at hv
  obtain ⟨a,u,b,w,rfl⟩ := hv
  obtain ⟨x,y⟩ := separates ne i u w fix
  rw [image_insert,mem_insert]
  by_cases az : a=0
  · exact Or.inr (h.seen i b w (fun z => nz (by rw [az,z,add_zero])) y)
  exact Or.inl (t.single_label i az u x).symm

theorem full_direct [Finite V] [Finite G] (irr : Irred ρ) (i : Labels ρ N) :
    ∃ s : Finset (Tile ρ N), Direct s ∧ total s=⊤ := by
  letI := Fintype.ofFinite (Tile ρ N)
  let all := {s : Finset (Tile ρ N) | Direct s}
  obtain ⟨s,a,m⟩ := Set.Finite.exists_maximal_wrt id all (Set.toFinite _) ⟨∅,empty_direct⟩
  change Direct s at a
  have inc (t : Tile ρ N) : t.W≤total s := by
    by_contra ne
    have e : s=insert t s := m _ (a.add ne) (subset_insert _ _)
    exact ne (total_contains (e.ge (mem_insert_self _ _)))
  have stable : Stable ρ (total s) := by
    intro g
    change total s ≤ (total s).comap (ρ g)
    apply Finset.sup_le
    intro t _ v hv
    exact inc (t.translate g) ⟨v,hv,rfl⟩
  obtain ⟨t⟩ := Tile.exists_tile i
  exact ⟨s,a,(irr _ stable).resolve_left fun z =>
    t.simple.live (bot_unique ((inc t).trans z.le))⟩

lemma Direct.many [Finite G] (h : Direct s) (full : total s=⊤) :
    Fintype.card (Labels ρ N) ≤ s.card := by
  have e : s.image Tile.i=univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨v,hv,nz⟩ := (space ρ i.val).ne_bot_iff.mp i.property.live
    exact h.seen i v (full.ge Submodule.mem_top) nz hv
  rw [←card_univ,←e]
  exact card_image_le

end
end DFA.Revision.Composition
