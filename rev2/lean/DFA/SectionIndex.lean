import DFA.CosetStages

/-!
# A section has a subgroup of small index

Take a minimal subgroup still surjecting onto the section.
Any proper point stabilizer there has proper image, and passage
to a quotient can only decrease its index.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Equiv Descent MulAction Subgroup
attribute [local instance] Socle.finite_subgroups

variable {G T : Type} [Group G] [Group T] {n : ℕ}

lemma point (q : G →* Sym n) (x : Fin n) :
    ∃ K : Subgroup G, K.index≤n ∧ ∀ g, g∈K ↔ q g x=x := by
  letI : MulAction G (Fin n) := MulAction.compHom _ q
  refine ⟨stabilizer G x,?_,fun _ => mem_stabilizer_iff⟩
  rw [index_stabilizer,← Set.Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective (Subtype.val : ↥(orbit G x) → Fin n)
    Subtype.val_injective).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin n))

theorem section_index [Finite G] [Nontrivial T] (q : G →* Sym n) (inj : Injective q)
    (π : G →* T) (onto : Surjective π) : ∃ K : Subgroup T, K≠⊤ ∧ K.index≤n := by
  let s := {H : Subgroup G | H.map π=⊤}
  obtain ⟨A,h,min⟩ := Set.Finite.exists_minimal_wrt id s (Set.toFinite _)
    ⟨⊤,map_top_of_surjective _ onto⟩
  let f := π.comp A.subtype
  have sur : Surjective f := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp,range_subtype]
    exact h
  obtain ⟨z,ne⟩ := exists_ne (1 : T)
  obtain ⟨g,rfl⟩ := sur z
  have moved : g≠1 := fun e => ne (e ▸ map_one f)
  let u := q.comp A.subtype
  obtain ⟨x,hx⟩ := move_of_ne (u:=u) (inj.comp A.subtype_injective) moved
  obtain ⟨B,lo,fix⟩ := point u x
  refine ⟨B.map f,?_,(Nat.le_of_dvd (index_pos B) (B.index_map_dvd sur)).trans lo⟩
  intro top
  have e : A=B.map A.subtype :=
    min _ (show (B.map A.subtype).map π=⊤ by rw [map_map]; exact top) (map_subtype_le _)
  obtain ⟨b,hb,eq⟩ := (show g.val∈B.map A.subtype from e.le g.property)
  exact hx ((fix g).mp ((show b=g from Subtype.ext eq) ▸ hb))

namespace Schedule
variable {P : Type} [Group P] {H : ℕ → Subgroup P} {r t j : ℕ}
    (C : Schedule r t H)
include C

lemma coset_step [Finite G] (K : Subgroup G) (small : K.index≤deep t) (f : H j →* G) :
    Lands H j 1 f K := by
  obtain ⟨q,x,_,fix⟩ := coset K
  intro y hy
  have h := (C.basic j).small K.index small (q.comp f) y hy
  apply (fix (f y)).mp
  rw [show q (f y)=1 from h]
  rfl

lemma tiny [Finite G] (small : Nat.card G≤deep t) (f : H j →* G) : Gone H j 1 f := by
  intro x hx
  exact mem_bot.mp (C.coset_step ⊥ (index_bot.trans_le small) f x hx)

end Schedule
end
end DFA.Revision
