import DFA.MarotiReference
import DFA.Descent

/-!
# Counting the components through the orbits they generate
-/

/-! A second verification of the primitive step.  We bound the number of
simple components using only the finite permutation action. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup MulAction
open Socle
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {N : Subgroup U}

/-- Orbit notation for subgroups of the permutation group under consideration. -/
def transitive (N : Subgroup U) : Prop :=
  ∀ x y : Fin n, ∃ g ∈ N, g.val x = y

lemma normal_transitive (prim : IsPreprimitive U (Fin n)) (norm : N.Normal)
    (ne : N ≠ ⊥) : transitive N := by
  haveI : N.Normal := norm
  haveI : IsPreprimitive U (Fin n) := prim
  have moved : fixedPoints N (Fin n) ≠ Set.univ := by
    intro eq
    apply ne
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Perm.ext
    intro x
    exact mem_fixedPoints.mp (eq.ge (Set.mem_univ x)) ⟨g,hg⟩
  haveI := IsQuasiPreprimitive.isPretransitive_of_normal moved
  intro x y
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq N x y
  exact ⟨g,g.property,hg⟩

lemma centralizer_inj (h : transitive N) (x : Fin n) {a b : U}
    (ha : a ∈ centralizer (N : Set U)) (hb : b ∈ centralizer (N : Set U))
    (eq : a.val x=b.val x) : a=b := by
  apply Subtype.ext
  apply Perm.ext
  intro y
  obtain ⟨g,hg,rfl⟩ := h x y
  change (a*g : U).val x=(b*g : U).val x
  rw [← mem_centralizer_iff.mp ha _ hg,← mem_centralizer_iff.mp hb _ hg]
  exact congrArg g.val eq

lemma centralizer_bound (h : transitive N) (x : Fin n) {B : Subgroup U}
    (incl : B≤centralizer (N : Set U)) : Nat.card B ≤ n := by
  have inj : Injective (fun b : B => b.val.val x) :=
    fun a b e => Subtype.ext (centralizer_inj h x (incl a.property) (incl b.property) e)
  exact (Nat.card_le_card_of_injective _ inj).trans_eq ((Nat.card_eq_fintype_card).trans (Fintype.card_fin n))

lemma full_socle (prim : IsPreprimitive U (Fin n)) (x : Fin n)
    (other : ∃ y, x ≠ y) : transitive (generated (Finset.univ : Finset (Pieces U))) := by
  obtain ⟨y,ne⟩ := other
  have nt : (⊤ : Subgroup U) ≠ ⊥ := by
    intro eq
    haveI : IsPreprimitive U (Fin n) := prim
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq U x y
    have gone := Subgroup.mem_bot.mp (eq.le (mem_top g))
    rw [gone,one_smul] at hg
    exact ne hg
  obtain ⟨M,_,h⟩ := has_atom (le_refl (⊤ : Subgroup U)) le_normalizer nt
  obtain ⟨A,_,a⟩ := has_atom (le_refl M) le_normalizer h.ne
  have inc : M≤generated (Finset.univ : Finset (Pieces U)) := by
    apply h.span a
    intro g
    let t : Pieces U := ⟨Socle.move g A,M,h,h.moved a g⟩
    exact Finset.le_sup (f:=fun b : Pieces U => b.val) (Finset.mem_univ t)
  intro u v
  obtain ⟨g,hg,e⟩ := normal_transitive prim h.normal h.ne u v
  exact ⟨g,inc hg,e⟩

lemma generates_normalizes (a : Pieces U) :
    generated (Finset.univ : Finset (Pieces U)) ≤ a.val.normalizer := by
  apply Finset.sup_le
  intro b _
  by_cases eq : b.val=a.val
  · rw [eq]
    exact le_normalizer
  exact central_normalizes (b.property.comm a.property eq) le_rfl

lemma moves_point (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (a : Pieces U) (x : Fin n) : ∃ g ∈ a.val, g.val x ≠ x := by
  by_contra! fixed
  obtain ⟨_,_,h⟩ := a.property
  apply h.ne
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Perm.ext
  intro y
  obtain ⟨b,hb,rfl⟩ := tr x y
  have keep := (mem_normalizer_iff.mp (generates_normalizes a
    ((generated _).inv_mem hb)) g).mp hg
  rw [inv_inv] at keep
  have e := congrArg b.val (fixed _ keep)
  change (b*(b⁻¹*g*b) : U).val x = b.val x at e
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul] at e
  exact e

end
end DFA.Verification

/-! If a group commutes with the current subgroup, its translates of
the current orbit coincide or are disjoint.  Count these translates
by the index of the orbit stabilizer. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {A B : Subgroup U}

def volume (B : Subgroup U) (x : Fin n) := Nat.card (orbit B x)

lemma volume_pos (B : Subgroup U) (x : Fin n) : 0<volume B x := by
  haveI : Nonempty ↥(orbit B x) := ⟨⟨x,mem_orbit_self x⟩⟩
  exact Nat.card_pos

lemma volume_bound (B : Subgroup U) (x : Fin n) : volume B x ≤ n :=
  (Nat.card_le_card_of_injective (Subtype.val : ↥(orbit B x) → Fin n)
    Subtype.val_injective).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin n))

def returning (c : A ≤ centralizer (B : Set U)) (x : Fin n) : Subgroup A where
  carrier := {g | g.val.val x ∈ orbit B x}
  one_mem' := mem_orbit_self x
  mul_mem' := by
    intro g h hg hh
    obtain ⟨b,hb⟩ := mem_orbit_iff.mp (show h.val.val x ∈ orbit B x from hh)
    obtain ⟨d,hd⟩ := mem_orbit_iff.mp (show g.val.val x ∈ orbit B x from hg)
    change b.val.val x = h.val.val x at hb
    change d.val.val x = g.val.val x at hd
    refine mem_orbit_iff.mpr ⟨b*d,?_⟩
    change b.val.val (d.val.val x)=g.val.val (h.val.val x)
    rw [hd,←hb]
    exact congrArg (fun u : U => u.val x) (mem_centralizer_iff.mp (c g.property) _ b.property)
  inv_mem' := by
    intro g hg
    obtain ⟨b,hb⟩ := mem_orbit_iff.mp (show g.val.val x ∈ orbit B x from hg)
    change b.val.val x = g.val.val x at hb
    refine mem_orbit_iff.mpr ⟨b⁻¹,?_⟩
    apply g.val.val.injective
    change (g.val*b.val⁻¹ : U).val x = g.val.val (g.val.val⁻¹ x)
    rw [←mem_centralizer_iff.mp (c g.property) _ (B.inv_mem b.property)]
    change b.val.val⁻¹ (g.val.val x) = g.val.val (g.val.val⁻¹ x)
    rw [←hb,Perm.inv_apply_self,Perm.apply_inv_self]

lemma volume_growth (c : A ≤ centralizer (B : Set U)) (x : Fin n) :
    (returning c x).index * volume B x ≤ volume (A ⊔ B) x := by
  let Q := A ⧸ returning c x
  choose rep hrep using (QuotientGroup.mk_surjective (s:=returning c x))
  let f : Q × ↥(orbit B x) → ↥(orbit ↥(A ⊔ B) x) := fun t =>
    ⟨(rep t.1).val.val t.2.val,by
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp t.2.property
      refine ⟨⟨(rep t.1).val * g.val,Subgroup.mul_mem_sup (rep t.1).property g.property⟩,?_⟩
      exact congrArg (rep t.1).val.val hg⟩
  have inj : Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have e : (rep i).val.val u.val = (rep j).val.val v.val := congrArg Subtype.val h
    have same : i=j := by
      obtain ⟨a,ha⟩ := mem_orbit_iff.mp u.property
      obtain ⟨b,hb⟩ := mem_orbit_iff.mp v.property
      change a.val.val x=u.val at ha
      change b.val.val x=v.val at hb
      rw [←ha,←hb] at e
      have t : ((rep i)⁻¹ * rep j).val.val (b.val.val x) = a.val.val x := by
        change (rep i).val.val⁻¹ ((rep j).val.val (b.val.val x))=_
        rw [←e,Perm.inv_apply_self]
      have z : (rep i)⁻¹ * rep j ∈ returning c x := by
        refine mem_orbit_iff.mpr ⟨b⁻¹*a,?_⟩
        apply b.val.val.injective
        change b.val.val (b.val.val⁻¹ (a.val.val x)) =
          (b.val * ((rep i)⁻¹ * rep j).val : U).val x
        rw [Perm.apply_inv_self,mem_centralizer_iff.mp
          (c ((rep i)⁻¹ * rep j).property) _ b.property]
        exact t.symm
      exact (hrep i).symm.trans ((QuotientGroup.eq.mpr z).trans (hrep j))
    subst j
    exact Prod.ext rfl (Subtype.ext ((rep i).val.val.injective e))
  rw [Subgroup.index_eq_card,volume,← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

end
end DFA.Verification

/-! A finite family of commuting simple factors. To get a transitive
subfamily, add one factor at a time, doubling the orbit on each step. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
open scoped Pointwise
variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U} {s : Finset (Pieces U)}
    {A B : Subgroup U}

lemma factors_commute (fresh : a∉s) :
    a.val ≤ centralizer (generated s : Set U) := by
  apply le_centralizer_iff.mpr
  apply Finset.sup_le
  intro b hb
  exact b.property.comm a.property (fun e => fresh ((Subtype.ext e : b=a) ▸ hb))

lemma outside_commutes (s : Finset (Pieces U)) :
    generated sᶜ ≤ centralizer (generated s : Set U) := by
  apply Finset.sup_le
  intro b hb
  exact factors_commute (Finset.mem_compl.mp hb)

lemma stays (c : A ≤ centralizer (B : Set U)) (x : Fin n)
    (back : returning c x = ⊤) : A ≤ stabilizer U (orbit B x) := by
  intro g hg
  rw [mem_stabilizer_set_iff_smul_set_subset (Set.toFinite _)]
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  have ok : (⟨g,hg⟩ : A) ∈ returning c x := back.ge (mem_top _)
  obtain ⟨d,hd⟩ := mem_orbit_iff.mp (show g.val x∈orbit B x from ok)
  refine ⟨b*d,?_⟩
  change b.val.val (d.val.val x) = (g*b.val : U).val x
  change d.val.val x = g.val x at hd
  rw [hd,←mem_centralizer_iff.mp (c hg) _ b.property]
  rfl

lemma home (B : Subgroup U) (x : Fin n) : B ≤ stabilizer U (orbit B x) := by
  intro g hg
  rw [mem_stabilizer_set_iff_smul_set_subset (Set.toFinite _)]
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  exact ⟨(⟨g,hg⟩ : B)*b,rfl⟩

lemma expand_or_stop (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) (s : Finset (Pieces U)) :
    transitive (generated s) ∨
    ∃ a ∉ s, 2*volume (generated s) x ≤ volume (generated (insert a s)) x := by
  by_cases grow : ∃ a : Pieces U, ∃ h : a ∉ s, returning (factors_commute h) x ≠ ⊤
  · obtain ⟨a,h,e⟩ := grow
    refine Or.inr ⟨a,h,?_⟩
    rw [show generated (insert a s)=a.val ⊔ generated s from Finset.sup_insert]
    exact (Nat.mul_le_mul_right _ (one_lt_index_of_ne_top e)).trans (volume_growth _ _)
  left
  have keep : generated (Finset.univ : Finset (Pieces U)) ≤
      stabilizer U (orbit (generated s) x) := by
    apply Finset.sup_le
    intro a _
    by_cases h : a ∈ s
    · exact (Finset.le_sup (f:=fun b : Pieces U => b.val) h).trans (home _ _)
    exact stays (factors_commute h) x (by by_contra bad; exact grow ⟨a,h,bad⟩)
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

end
end DFA.Verification

/-! Counting the components of a primitive group with trivial solvable
radical. No estimate on the order of the entire group is required. -/
namespace DFA.Verification
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}
    {a : Pieces U} {s : Finset (Pieces U)}

lemma short_list (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) : ∃ s : Finset (Pieces U), s.card≤Nat.log 2 n ∧ transitive (generated s) := by
  have go (j : ℕ) :
      (∃ s : Finset (Pieces U), s.card<j ∧ transitive (generated s)) ∨
      ∃ s : Finset (Pieces U), s.card=j ∧ 2^j≤volume (generated s) x := by
    induction j with
    | zero => exact .inr ⟨∅,rfl,by rw [pow_zero]; exact volume_pos _ _⟩
    | succ j ih =>
      rcases ih with ⟨s,c,h⟩|⟨s,c,h⟩
      · exact .inl ⟨s,by omega,h⟩
      rcases expand_or_stop tr x s with done|⟨a,fresh,large⟩
      · exact .inl ⟨s,by omega,done⟩
      exact .inr ⟨insert a s,by rw [Finset.card_insert_of_not_mem fresh,c],by
        rw [pow_succ']; exact (Nat.mul_le_mul_left 2 h).trans large⟩
  rcases go (Nat.log 2 n+1) with ⟨s,c,h⟩|⟨s,_,h⟩
  · exact ⟨s,by omega,h⟩
  exact (not_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
    (h.trans (volume_bound _ _))).elim

theorem component_count (red : Reduced U)
    (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) : Fintype.card (Pieces U) ≤ 2*Nat.log 2 n := by
  obtain ⟨s,l,h⟩ := short_list tr x
  have k := (subset_size red sᶜ).trans (centralizer_bound h x (outside_commutes s))
  have b := (Nat.pow_le_iff_le_log (by decide : 1<2) (by have := x.isLt; omega : n≠0)).mp k
  rw [Finset.card_compl] at b
  omega

lemma small_of_normal (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) (normal : (stabilizer a.val x).Normal) : Nat.card a.val ≤ n := by
  let K := stabilizer a.val x
  haveI : IsSimpleGroup a.val := a.property.simple
  have small : K = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal K normal).resolve_right
    obtain ⟨g,hg,ne⟩ := moves_point tr a x
    intro eq
    exact ne (mem_stabilizer_iff.mp (show (⟨g,hg⟩ : a.val) ∈ K from eq.ge (mem_top _)))
  have eq := K.index_mul_card
  rw [Subgroup.card_eq_one.mpr small,mul_one] at eq
  rw [←eq]
  unfold K
  rw [index_stabilizer]
  exact volume_bound a.val x

theorem return_small (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (fresh : a ∉ s) (x : Fin n) (back : returning (factors_commute fresh) x=⊤) :
    Nat.card a.val ≤ n := by
  let K := stabilizer a.val x
  have normal : K.Normal := by
    constructor
    intro g hg h
    have ret : h⁻¹ ∈ returning (factors_commute fresh) x := back.ge (mem_top _)
    obtain ⟨b,hb⟩ := mem_orbit_iff.mp
      (show (h⁻¹ : a.val).val.val x ∈ orbit (generated s) x from ret)
    change b.val.val x=h.val.val⁻¹ x at hb
    change g.val.val x=x at hg
    change h.val.val (g.val.val (h.val.val⁻¹ x))=x
    have com := mem_centralizer_iff.mp (factors_commute fresh g.property) _ b.property
    rw [←hb,show g.val.val (b.val.val x) = b.val.val (g.val.val x)
      from congrArg (fun z : U => z.val x) com.symm,hg,hb,Perm.apply_inv_self]
  exact small_of_normal tr x normal

end
end DFA.Verification
