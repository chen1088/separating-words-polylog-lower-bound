import DFA.LengthOuter

/-!
# Paying for the components of a primitive group

Choose components until their orbits stop growing. Each increase
pays for the new factor through its return index. The unused factors
centralize a transitive group, so their product has order at most
the degree.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent Verification Socle Sampling Equiv Subgroup Finset MulAction

open scoped Pointwise
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U} {s : Finset (Pieces U)}

lemma separate_component (red : Reduced U) (ne : a∉s) :
    a.val ⊓ generated s = ⊥ := by
  haveI := a.property.simple
  apply bot_unique
  intro x hx
  let y : a.val := ⟨x,hx.1⟩
  have comm := le_centralizer_iff.mp (factors_commute ne) hx.2
  have z : y∈Subgroup.center a.val :=
    Subgroup.mem_center_iff.mpr fun t => Subtype.ext (mem_centralizer_iff.mp comm _ t.property)
  have e := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center a.val) inferInstance)
  rcases e with e|e
  · exact mem_bot.mpr (congrArg Subtype.val (mem_bot.mp (e.le z)))
  obtain ⟨u,v,h⟩ := a.property.nonabelian red
  exact (h (Subgroup.mem_center_iff.mp (e.ge (mem_top v)) u)).elim

lemma order_step (red : Reduced U) (ne : a∉s) :
    Nat.card a.val * Nat.card (generated s) ≤ Nat.card (generated (insert a s)) := by
  rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert,←Nat.card_prod]
  let p : a.val × generated s → ↥(a.val ⊔ generated s : Subgroup U) :=
    fun ⟨x,y⟩ => ⟨x.val*y.val,Subgroup.mul_mem _ ((show a.val≤a.val ⊔ generated s from le_sup_left) x.property)
        ((show generated s≤a.val ⊔ generated s from le_sup_right) y.property)⟩
  apply Nat.card_le_card_of_injective p
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have e : x.val*y.val=u.val*v.val := congrArg Subtype.val h
  have eq : u.val⁻¹*x.val=v.val*y.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,←e,mul_inv_cancel_right]
  have mem : u.val⁻¹*x.val∈a.val ⊓ generated s :=
    ⟨a.val.mul_mem (a.val.inv_mem u.property) x.property,
      eq.symm ▸ (generated s).mul_mem v.property ((generated s).inv_mem y.property)⟩
  have xu := inv_mul_eq_one.mp (mem_bot.mp ((separate_component red ne).le mem))
  rw [xu] at e
  exact Prod.ext (Subtype.ext xu.symm) (Subtype.ext (mul_left_cancel e))

def bill (s : Finset (Pieces U)) := ∑ a ∈ s, weight a.val

lemma by_product (k : Reference.Kohl) (red : Reduced U) (s : Finset (Pieces U)) :
    bill s ≤ 2*Nat.log 2 (Nat.card (generated s)) := by
  induction s using Finset.induction_on with
  | empty => simp [bill]
  | @insert a s ne ih =>
    haveI := a.property.simple
    have l := (log_product (Nat.card_pos (α:=a.val)) (Nat.card_pos (α:=generated s))).trans
      (Nat.log_mono_right (order_step red ne))
    have p := by_card k (a.property.nonabelian red)
    rw [bill,sum_insert ne]
    unfold bill at ih
    omega

theorem buy_transitive (k : Reference.Kohl) (red : Reduced U)
    (tr : transitive (generated (univ : Finset (Pieces U)))) (x : Fin n) :
    ∃ s : Finset (Pieces U), transitive (generated s) ∧ bill s ≤ 5*Nat.log 2 n := by
  let good := {s : Finset (Pieces U) | bill s ≤ 5*Nat.log 2 (volume (generated s) x)}
  have non : good.Nonempty := ⟨∅,by simp [good,bill]⟩
  obtain ⟨s,ok,maximal⟩ := Set.Finite.exists_maximal_wrt id good (Set.toFinite _) non
  change bill s ≤ 5*Nat.log 2 (volume (generated s) x) at ok
  have back (a : Pieces U) (ne : a∉s) : returning (factors_commute ne) x=⊤ := by
    by_contra bad
    haveI := a.property.simple
    let M := returning (factors_commute ne) x
    have pay := by_index k (a.property.nonabelian red) bad
    have step : M.index * volume (generated s) x ≤ volume (generated (insert a s)) x := by
      rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert]
      exact volume_growth _ _
    have e := (log_product (show 0<M.index from
      lt_trans Nat.zero_lt_one (one_lt_index_of_ne_top bad)) (volume_pos (generated s) x)).trans
        (Nat.log_mono_right step)
    have add : insert a s∈good := by
      change bill (insert a s) ≤ _
      rw [bill,sum_insert ne]
      unfold bill at ok
      change weight a.val ≤ 5*Nat.log 2 M.index at pay
      omega
    have fixed : s=insert a s := maximal (insert a s) add (subset_insert _ _)
    exact ne (fixed.ge (mem_insert_self _ _))
  refine ⟨s,?_,ok.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (volume_bound _ _)))⟩
  have keep : generated (univ : Finset (Pieces U)) ≤ stabilizer U (orbit (generated s) x) := by
    apply Finset.sup_le
    intro a _
    by_cases h : a ∈ s
    · exact (Finset.le_sup (f:=fun b : Pieces U => b.val) h).trans (home _ _)
    exact stays (factors_commute h) x (back a h)
  have all (y : Fin n) : y∈orbit (generated s) x := by
    obtain ⟨g,hg,rfl⟩ := tr x y
    exact (mem_stabilizer_set.mp (keep hg) x).mpr (mem_orbit_self x)
  intro y z
  obtain ⟨d,hd⟩ := all y
  obtain ⟨f,hf⟩ := all z
  refine ⟨f.val*d.val⁻¹,(generated s).mul_mem f.property ((generated s).inv_mem d.property),?_⟩
  change d.val.val x=y at hd
  change f.val.val x=z at hf
  change f.val.val (d.val.val⁻¹ y)=z
  rw [←hd,Perm.inv_apply_self,hf]

theorem orbit_bill (k : Reference.Kohl) (red : Reduced U)
    (tr : transitive (generated (univ : Finset (Pieces U)))) (x : Fin n) :
    bill (univ : Finset (Pieces U)) ≤ 7*Nat.log 2 n := by
  obtain ⟨s,act,l⟩ := buy_transitive k red tr x
  have remain := (by_product k red sᶜ).trans
    (Nat.mul_le_mul_left _ (Nat.log_mono_right (centralizer_bound act x (outside_commutes s))))
  unfold bill at *
  rw [←sum_add_sum_compl s]
  omega

end
end DFA.Revision.Composition
