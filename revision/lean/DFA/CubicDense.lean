import DFA.LocalAction
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A short alternating section in a set with variable density

The cost is polynomial in the ambient degree even when the density is
as small as B^(-m). A maximal set with no short triple controls every
other point, by way of the three-cycle through that point. The argument
uses just one such set, without summing over a partition.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling

variable {m t b M : ℕ}

lemma choose_bound (m j : ℕ) : m.choose j ≤ 2^m := by
  rcases Nat.eq_zero_or_pos m with rfl | p
  · cases j <;> simp
  exact (Nat.choose_le_two_pow m j p).le

lemma power_factorial (m : ℕ) : m^m ≤ 4^m*m.factorial := by
  calc
    _ ≤ (2*m+1-m)^m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (2*m).descFactorial m := Nat.pow_sub_le_descFactorial _ _
    _ ≤ m.factorial * 2^(2*m) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (choose_bound _ _)
    _ = 4^m*m.factorial := by rw [mul_comm,pow_mul]; rfl

lemma factorial_half (le : t ≤ m) (small : t.factorial ≤ b^m) :
    (2*t).factorial ≤ (4*b^2)^m := by
  rw [←Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ 2*t),
    show 2*t-t=t by omega, mul_assoc, ←sq,mul_pow, pow_right_comm b]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left small _)
  apply (choose_bound _ _).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 4) le

variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)} {U : Finset E}

def HasTriple (P : Set (Perm E)) (U : Finset E) : Prop :=
  ∃ g, Sampling.Cost P 8 g ∧ g.IsThreeCycle ∧ g.support ⊆ U

lemma free_small (d : (Fintype.card E).factorial ≤ b^Fintype.card E * Fintype.card P)
    (free : ¬HasTriple P U) : U.card.factorial ≤ (4*b^2)^Fintype.card E := by
  have h : ¬∀ D ⊆ U, BaseOn P U D → (U \ D).card < D.card :=
    fun a => free (triple_of_long a)
  push_neg at h
  obtain ⟨D, sub, hd, h⟩ := h
  have := card_sdiff_add_card_eq_card sub
  apply (Nat.factorial_le (by omega : U.card ≤ 2*(U \ D).card)).trans
  have pos : 0 < Fintype.card P := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at d
    exact (not_le_of_gt (Nat.factorial_pos _)) d
  exact factorial_half (card_le_univ _) (Nat.le_of_mul_le_mul_right ((point_bound hd).trans d) pos)

/-- The support of a three-cycle lies in one component. -/
lemma support_link {g : Perm E} (h : g.IsThreeCycle) (hg : g ∈ Subgroup.closure P)
    (x y : E) (a : x ∈ g.support) (c : y ∈ g.support) :
    Linked (Subgroup.closure P) x y := by
  obtain ⟨i,j,k,ij,ik,jk,s,e⟩ := triple_form h
  rw [e] at hg
  have t : Trip (Subgroup.closure P) i k j := hg
  have f (z : E) (hz : z ∈ g.support) : Linked (Subgroup.closure P) i z := by
    rw [s] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_,ik,jk,t.flip⟩
    · exact .inr ⟨_,ij,jk.symm,t⟩
  exact (f _ a).symm.trans (f _ c)

lemma maximal_free (P : Set (Perm E)) :
    ∃ U, ¬HasTriple P U ∧ ∀ x ∉ U, HasTriple P (insert x U) := by
  let A := univ.filter fun U : Finset E => ¬HasTriple P U
  have empty : (∅ : Finset E) ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨g,_,t,s⟩
    have := card_le_card s
    rw [t.card_support,card_empty] at this
    omega
  obtain ⟨U,h,maximal⟩ := exists_max_image A card ⟨_,empty⟩
  refine ⟨_,(mem_filter.mp h).2,?_⟩
  intro x hx
  by_contra bad
  have a := maximal (insert x U) (mem_filter.mpr ⟨mem_univ _,bad⟩)
  rw [card_insert_of_not_mem hx] at a
  omega


lemma linked_free (free : ¬HasTriple P U) (maximal : ∀ x ∉ U, HasTriple P (insert x U))
    {x : E} (hx : x ∉ U) :
    HasTriple P (blockOf (Subgroup.closure P) x) ∧
      ∃ y ∈ U, Linked (Subgroup.closure P) x y := by
  obtain ⟨g,c,t,s⟩ := maximal x hx
  have h : g ∈ Subgroup.closure P := (short_iff g).mpr ⟨8,c⟩
  have a : x ∈ g.support := by
    by_contra ne
    apply free
    refine ⟨g,c,t,fun y hy => ?_⟩
    exact (mem_insert.mp (s hy)).resolve_left (by rintro rfl; exact ne hy)
  have sub : g.support ⊆ blockOf (Subgroup.closure P) x :=
    fun y hy => block_mem.mpr (support_link t h x y a hy)
  refine ⟨⟨g,c,t,sub⟩,?_⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (g.support.erase x).card by
    rw [card_erase_of_mem a,t.card_support]; decide)
  obtain ⟨ne,b⟩ := mem_erase.mp hy
  exact ⟨y,(mem_insert.mp (s b)).resolve_left ne,block_mem.mp (sub b)⟩

lemma same_free (free : ¬HasTriple P U) (maximal : ∀ x ∉ U, HasTriple P (insert x U))
    {g : Perm E} (hg : g ∈ Subgroup.closure P) (fix : Fixed U g)
    {x : E} (hx : x ∉ U) : g x ∈ blockOf (Subgroup.closure P) x := by
  obtain ⟨y,hy,e⟩ := (linked_free free maximal hx).2
  have w := e.transport hg
  rw [fix y hy] at w
  exact block_mem.mpr (e.trans w.symm)

lemma residual_bound (pos : 0 < M)
    (free : ¬HasTriple P U) (maximal : ∀ x ∉ U, HasTriple P (insert x U))
    (small : ∀ x ∉ U, (blockOf (Subgroup.closure P) x).card ≤ M) :
    Fintype.card P ≤ U.card.factorial * (Fintype.card E).choose U.card * M^Fintype.card E := by
  let f (p : P) : ↥U ↪ E := (Function.Embedding.subtype (· ∈ U)).trans p.val.toEmbedding
  have cnt : Fintype.card (↥U ↪ E) = U.card.factorial * (Fintype.card E).choose U.card := by
    rw [Fintype.card_embedding_eq,Fintype.card_coe,Nat.descFactorial_eq_factorial_mul_choose]
  rw [←cnt]
  apply fiber_count f
  intro i q
  let X := {g // f g=i}
  let a (p : X) := q.val.val⁻¹*p.val.val
  have mem (p : X) : a p ∈ Subgroup.closure P :=
    (Subgroup.closure P).mul_mem
      ((Subgroup.closure P).inv_mem (Subgroup.subset_closure q.val.property))
      (Subgroup.subset_closure p.val.property)
  have fix (p : X) : Fixed U (a p) := by
    intro x hx
    have eq : p.val.val x = q.val.val x :=
      DFunLike.congr_fun (p.property.trans q.property.symm) (⟨x,hx⟩ : ↥U)
    unfold a
    rw [Perm.mul_apply,eq,Perm.inv_apply_self]
  let enc (x : E) (hx : x ∉ U) := Classical.choice (Function.Embedding.nonempty_of_card_le
      (show Fintype.card (↥(blockOf (Subgroup.closure P) x)) ≤ Fintype.card (Fin M) by
        rw [Fintype.card_coe,Fintype.card_fin]; exact small x hx))
  let code (p : X) (x : E) : Fin M := if hx : x ∈ U then ⟨0,pos⟩ else
    enc x hx ⟨a p x,same_free free maximal (mem p) (fix p) hx⟩
  have inj : Function.Injective code := by
    intro p r e
    apply Subtype.ext
    apply Subtype.ext
    apply mul_left_cancel (a:=q.val.val⁻¹)
    apply Perm.ext
    intro x
    change a p x = a r x
    by_cases hx : x ∈ U
    · exact (fix p x hx).trans (fix r x hx).symm
    have h := congrFun e x
    simp only [code,dif_neg hx] at h
    exact congrArg Subtype.val ((enc x hx).injective h)
  apply le_trans (b:=Fintype.card X)
  · exact le_of_eq (congrArg (@Fintype.card X) (Subsingleton.elim _ _))
  apply (Fintype.card_le_of_injective code inj).trans
  rw [Fintype.card_fun,Fintype.card_fin]


/-- An entirely integral density estimate. No limiting qualification on m. -/
theorem block_exists (pos : 0 < M)
    (large : 32*b^3*M < Fintype.card E)
    (d : (Fintype.card E).factorial ≤ b^Fintype.card E * Fintype.card P) :
    ∃ x, M < (blockOf (Subgroup.closure P) x).card ∧
      HasTriple P (blockOf (Subgroup.closure P) x) := by
  obtain ⟨U,h,maximal⟩ := maximal_free P
  by_contra! bad
  have small (x : E) (hx : x ∉ U) : (blockOf (Subgroup.closure P) x).card ≤ M :=
    le_of_not_gt (fun a => bad x a (linked_free h maximal hx).1)
  let m := Fintype.card E
  have up := (residual_bound pos h maximal small).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (free_small d h) (choose_bound _ _)))
  have bound : m^m ≤ (32*b^3*M)^m := by
    calc
      _ ≤ 4^m * (b^m * ((4*b^2)^m * 2^m * M^m)) :=
        (power_factorial m).trans (Nat.mul_le_mul_left _ (d.trans (Nat.mul_le_mul_left _ up)))
      _ = (32*b^3*M)^m := by
        rw [←mul_pow,←mul_pow,←mul_pow,←mul_pow]
        congr 1
        ring
  exact (not_le_of_gt (Nat.pow_lt_pow_left large (by omega))) bound

theorem short_section (pos : 5 ≤ M)
    (large : 32*b^3*M < Fintype.card E)
    (d : (Fintype.card E).factorial ≤ b^Fintype.card E * Fintype.card P) :
    ∃ D : Finset E, M < D.card ∧ ∀ v : alternatingGroup (↥D),
      Sampling.Cost P (D.card*(2*Fintype.card E^3+8)) (ofSubtype v.val) := by
  obtain ⟨x,num,t,ct,ht,s⟩ := block_exists (by omega) large d
  let D := blockOf (Subgroup.closure P) x
  have all : ∀ a ∈ D, ∀ b ∈ D, Linked (Subgroup.closure P) a b :=
    fun _ a _ b => (block_mem.mp a).symm.trans (block_mem.mp b)
  refine ⟨D,num,fun v => ?_⟩
  have w := Alt.cycle_spelling D.card v.val (mem_alternatingGroup.mp v.property)
    ((card_le_univ _).trans_eq (Fintype.card_coe D))
  apply (w.project ofSubtype).bind
  rintro _ ⟨u,hu,rfl⟩
  exact component_cycle all (le_trans pos num.le) ct ht s hu

end
end DFA.DiameterProof.Cubic
