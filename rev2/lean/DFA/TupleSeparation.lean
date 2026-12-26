import DFA.SectionGates

/-!
# Recognizing a specified generating tuple in a small group

Order ranks replace tests for proper sections. A section of at least
the same rank must actually be the full group.
-/
namespace DFA.Deep
noncomputable section
open Classical Function NormalWords Inverting Sampling Selector

def rank (G : Type) [Fintype G] := Nat.log 2 (Fintype.card G)
variable {X G H K : Type} [Group G] [Group H] [Group K] [Fintype G] [Fintype H]
  {D E : ℕ}

omit [Group G] in
lemma rank_le (h : Fintype.card G ≤ 2^E) : rank G≤E :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide : 1<2) _)

lemma rank_lt (d : Fintype.card G ∣ Fintype.card H) (h : Fintype.card G < Fintype.card H) :
    rank G < rank H := by
  obtain ⟨k,e⟩ := d
  have lo : 2≤k := by
    by_contra! l
    have p := Nat.mul_le_mul_left (Fintype.card G) (show k≤1 by omega)
    rw [←e,mul_one] at p
    omega
  apply (Nat.pow_le_iff_le_log (by decide : 1 < (2:ℕ)) Fintype.card_pos.ne').mp
  rw [pow_succ]
  apply (Nat.mul_le_mul (Nat.pow_log_le_self 2 Fintype.card_pos.ne') lo).trans
  rw [←e]

lemma rank_card (d : Fintype.card G ∣ Fintype.card H) (le : rank H≤rank G) :
    Fintype.card G=Fintype.card H :=
  (Nat.le_of_dvd Fintype.card_pos d).eq_or_lt.resolve_right
    (fun lt => not_lt.mpr le (rank_lt d lt))

lemma factor_iso (p : K →* G) (q : K →* H) (onto : Surjective p)
    (inc : q.ker ≤ p.ker) (le : rank H≤rank G) :
    ∃ e : G ≃* H, ∀ x, e (p x)=q x := by
  have small : q.rangeRestrict.ker ≤ p.ker :=
    fun _ hx => inc (MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))
  obtain ⟨f,s,_⟩ := factor q.rangeRestrict_surjective onto small
  have eq := rank_card (dvd_trans (divides f s) (subgroup_dvd q.range)) le
  have onto' : Surjective q := by
    have bound := Fintype.card_le_of_surjective _ s
    rw [eq] at bound
    have full := (Fintype.bijective_iff_injective_and_card q.range.subtype).mpr
      ⟨q.range.subtype_injective,le_antisymm
        (Fintype.card_le_of_injective _ q.range.subtype_injective) bound⟩
    exact full.2.comp q.rangeRestrict_surjective
  obtain ⟨v,sv,h⟩ := factor onto' onto inc
  let e := MulEquiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card v).mpr ⟨sv,eq.symm⟩)
  refine ⟨e.symm,fun x => ?_⟩
  apply e.injective
  rw [MulEquiv.apply_symm_apply]
  exact (h x).symm

lemma pair_word (z : X → G) (v : X → H) (full : Stream.Full z)
    (le : rank H≤rank G) (no : ¬ ∃ e : G ≃* H, e ∘ z = v) (n : monolith G) :
    ∃ w : Signed X, w.length≤Fintype.card G*Fintype.card H ∧ eval z w=n.val ∧ eval v w=1 := by
  let a := fun x => (z x,v x)
  let U := Subgroup.closure (Set.range a)
  let r := fun x => (⟨a x,Subgroup.subset_closure ⟨x,rfl⟩⟩ : U)
  let p := (MonoidHom.fst G H).comp U.subtype
  let q := (MonoidHom.snd G H).comp U.subtype
  have onto : Surjective p := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← full]
    exact (Subgroup.closure_le _).mpr (by rintro _ ⟨x,rfl⟩; exact ⟨r x,rfl⟩)
  have diff : ¬q.ker≤p.ker := by
    intro inc
    obtain ⟨e,h⟩ := factor_iso p q onto inc le
    exact no ⟨e,funext fun x => h (r x)⟩
  obtain ⟨g,hg,eg⟩ := inside_image p onto q.normal_ker diff n.property
  have gen := Stream.full_on_subtype r rfl
  obtain ⟨w,l,t⟩ := spell (finite_diameter gen g)
  have cap := Fintype.card_le_of_injective _ U.subtype_injective
  rw [Fintype.card_prod] at cap
  refine ⟨w,l.trans cap,?_,?_⟩
  · exact (eval_map p r w).trans ((congrArg p t).trans eg)
  exact (eval_map q r w).trans ((congrArg q t).trans (MonoidHom.mem_ker.mp hg))

variable {i : Index D}

def fails (i : Index D) (z : X → Model i) : Ban D X :=
  fun j v => rank (Model j)≤rank (Model i) ∧ ¬ ∃ e : Model i ≃* Model j, e ∘ z=v

lemma plain (z : X → Model i) (full : Stream.Full z) (cap : D.factorial≤2^E) :
    Gate i (· = z) (fun _ => True) (fun _ _ => False) (E+E) := by
  intro n
  obtain ⟨w,l,h⟩ := spell (finite_diameter full n.val)
  exact ⟨w,l.trans (((model_section i).size cap).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))),by rintro _ rfl; simpa [eval],
    fun _ _ h => h.elim⟩

abbrev Input (D : ℕ) (X : Type) := Σ j : Index D, X → Model j

def block (z : X → Model i) (t : Input D X) : Ban D X :=
  fun j v => (⟨j,v⟩ : Input D X)=t ∧ fails i z j v

lemma block_gate (z : X → Model i) (full : Stream.Full z) (cap : D.factorial≤2^E)
    (t : Input D X) :
    Gate i (· = z) (fun _ => True) (block z t) (E+E) := by
  obtain ⟨j,v⟩ := t
  by_cases b : fails i z j v
  · intro n
    obtain ⟨w,l,h,e⟩ := pair_word z v full b.1 b.2 n
    rw [pow_add]
    refine ⟨w,l.trans (Nat.mul_le_mul ((model_section i).size cap)
      ((model_section j).size cap)),by rintro _ rfl; simpa,?_⟩
    rintro k u ⟨p,_⟩
    cases p
    exact e
  apply (plain z full cap).change le_rfl
  rintro k u ⟨p,m⟩
  cases p
  exact b m

def tupleBits (E : ℕ) := E+E+7*((E*E+E*E)+E*(E+1))+E

theorem recognize [Fintype X] (active : Active (Model i))
    (z : X → Model i) (full : Stream.Full z) (cap : D.factorial≤2^E) (few : Fintype.card X≤E+1) :
    Gate i (· = z) (fun _ => True) (fails i z) (tupleBits E) := by
  have size : Fintype.card (Input D X) ≤ 2^((E*E+E*E)+E*(E+1)) := by
    rw [Fintype.card_sigma,pow_add]
    apply (Finset.sum_le_card_nsmul _ _ (2^(E*(E+1))) ?_).trans
    · rw [Finset.card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (model_count cap)
    intro j _
    rw [Fintype.card_fun,pow_mul]
    exact (Nat.pow_le_pow_left ((model_section j).size cap) _).trans
      (Nat.pow_le_pow_right (by positivity) few)
  exact join_all active cap (block z) (plain z full cap) (block_gate z full cap) size
    fun j a h => ⟨⟨j,a⟩,rfl,h⟩

end
end DFA.Deep
