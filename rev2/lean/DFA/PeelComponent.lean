import DFA.ChiefPieces
import DFA.SchurField

/-!
# Removing one simple factor from a central extension

Lift a simple factor and the product of the others. Commutators
in the first lift centralize the second by the three subgroups
lemma. They still map onto the whole first factor.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Module Solvable Socle Subgroup Finset Sampling
variable {G Q : Type} [Group G] [Group Q] {f : G →* Q} {A M : Subgroup G}
  {a : Pieces Q} {s : Finset (Pieces Q)}

lemma commutes_after (f : G →* Q) (ce : f.ker≤center G)
    (c : A.map f≤centralizer ((M.map f) : Set Q)) :
    ⁅A,A⁆≤centralizer (M : Set G) := by
  have z : ⁅A,M⁆≤f.ker := by
    apply (Subgroup.map_eq_bot_iff _).mp
    rw [map_commutator]
    exact commutator_eq_bot_iff_le_centralizer.mpr c
  have l := commutator_eq_bot_iff_le_centralizer.mpr
    (z.trans (ce.trans (center_le_centralizer (A : Set G))))
  apply commutator_eq_bot_iff_le_centralizer.mp
  exact commutator_commutator_eq_bot_of_rotate l (by rwa [commutator_comm M A])

lemma fresh_commutes (ne : a∉s) :
    a.val ≤ centralizer (generated s : Set Q) := by
  apply le_centralizer_iff.mpr
  apply Finset.sup_le
  intro b hb
  exact b.property.comm a.property (fun e => ne ((Subtype.ext e : b=a) ▸ hb))

lemma peel (sz : f.range=generated (insert a s)) (ce : f.ker≤center G)
    (ne : a∉s) (na : Nonabelian a.val) :
    ∃ M C : Subgroup G, M.map f=generated s ∧ M.Normal ∧ C⊔M=⊤ ∧
      C≤centralizer (M : Set G) ∧ ¬ C≤centralizer (C : Set G) := by
  rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert] at sz
  let L := a.val.comap f
  let R := (generated s).comap f
  have left : L.map f=a.val := map_comap_eq_self (le_sup_left.trans sz.ge)
  have right : R.map f=generated s := map_comap_eq_self (le_sup_right.trans sz.ge)
  let C := ⁅L,L⁆
  have top : C.map f=a.val := by rw [show C=⁅L,L⁆ from rfl,map_commutator,left,perfect_piece _ na]
  have all : C⊔R=⊤ := by
    rw [←comap_map_eq_self ((ker_le_comap f (generated s)).trans
      (show R≤C⊔R from le_sup_right)),Subgroup.map_sup,top,right,←sz]
    exact top_unique (fun g _ => mem_comap.mpr ⟨g,rfl⟩)
  have comm : C≤centralizer (R : Set G) := commutes_after f ce
    (by rw [left,right]; exact fresh_commutes ne)
  have norm : R.Normal := normalizer_eq_top_iff.mp (top_unique (all.ge.trans
    (sup_le (central_normalizes comm le_rfl) le_normalizer)))
  refine ⟨R,C,right,norm,all,comm,?_⟩
  intro ab
  have bot := commutator_eq_bot_iff_le_centralizer.mpr ab
  have e := congrArg (Subgroup.map f) bot
  rw [map_commutator,top,perfect_piece _ na,Subgroup.map_bot] at e
  obtain ⟨_,_,h⟩ := a.property
  exact h.ne e

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {ρ : G →* End F V} {W : Submodule F V}

lemma faithful_restrict (inj : Injective ρ) (irr : Irred ρ) (s : Piece (ρ.comp M.subtype) W)
    (gen : A⊔M=⊤) (comm : A≤centralizer (M : Set G)) :
    Injective s.stable.action := by
  apply faithful_piece _ s
  intro K h
  have all := gen.ge.trans (sup_le (central_normalizes comm h.sub) h.norm)
  have st : Stable ρ (space ρ K) := fun g => space_stable _ all ⟨g,mem_top _⟩
  have top := (irr _ st).resolve_left h.live
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  apply inj
  rw [map_one]
  exact LinearMap.ext fun v => fixed_iff.mp (top.ge Submodule.mem_top) _ hx

theorem component_rank [Finite V] [Nontrivial V]
    (inj : Injective ρ) (irr : Irred ρ) (sz : f.range=generated s)
    (ce : f.ker≤center G) (r : rich s) :
    2^s.card ≤ finrank F V := by
  induction s using Finset.induction_on generalizing V G with
  | empty =>
    rw [card_empty,pow_zero]
    exact finrank_pos
  | @insert a s ne ih =>
    obtain ⟨M,C,rest,norm,all,comm,na⟩ := peel sz ce ne (r a (mem_insert_self _ _))
    obtain ⟨W,t⟩ := any_piece (ρ.comp M.subtype)
    haveI := Submodule.nontrivial_iff_ne_bot.mpr t.live
    have one := faithful_restrict inj irr t all comm
    have le := central_half inj irr t comm na
    let p := f.comp M.subtype
    have rg : p.range=generated s := by
      rw [show p=f.comp M.subtype from rfl,MonoidHom.range_comp,range_subtype,rest]
    have z : p.ker≤center M := by
      intro x hx
      apply mem_center_iff.mpr
      intro y
      exact Subtype.ext (mem_center_iff.mp (ce (show x.val∈f.ker from hx)) y.val)
    have lim := ih one t.irred rg z (fun b hb => r b (mem_insert_of_mem hb))
    rw [card_insert_of_not_mem ne,pow_succ']
    exact (Nat.mul_le_mul_left 2 lim).trans le

end
end DFA.Revision.Composition
