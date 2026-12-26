import DFA.RoughAction
import DFA.SimpleRounds

/-!
# One model of each section of a symmetric group

A section is represented by two subgroups. Each subgroup needs at
most E generators if the ambient group has order at most 2^E.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Finset Stream Descent
variable {X G T : Type} [Group G] [Group T] {D E : ℕ}

lemma find_generators [Fintype G] (a : X → G) (gen : Stream.Full a)
    (cap : Fintype.card G≤2^E) :
    ∃ s : Finset X, s.card ≤ E ∧ Subgroup.closure (a '' (s : Set X))=⊤ := by
  let U := fun s : Finset X => Subgroup.closure (a '' (s : Set X))
  have go (j : ℕ) :
      (∃ s : Finset X, s.card<j ∧ U s=⊤) ∨
      ∃ s : Finset X, s.card≤j ∧ 2^j≤Nat.card (U s) := by
    induction j with
    | zero => exact .inr ⟨∅,le_rfl,by rw [pow_zero]; exact Nat.card_pos⟩
    | succ j ih =>
      rcases ih with ⟨s,c,h⟩|⟨s,c,h⟩
      · exact .inl ⟨s,by omega,h⟩
      by_cases full : U s=⊤
      · exact .inl ⟨s,by omega,full⟩
      have no : ¬Set.range a ⊆ U s := by
        intro inc
        have le := (Subgroup.closure_le _).mpr inc
        exact full (top_unique ((show Subgroup.closure (Set.range a)=⊤ from gen).ge.trans le))
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_subset.mp no
      refine .inr ⟨insert x s,(card_insert_le _ _).trans (Nat.succ_le_succ c),?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ h).trans (Socle.twice (Subgroup.closure_mono
        (Set.image_mono (fun _ e => mem_insert_of_mem e)))
        (fun le => hx (le (Subgroup.subset_closure ⟨x,mem_insert_self _ _,rfl⟩))))
  rcases go (E+1) with ⟨s,c,h⟩|⟨s,_,h⟩
  · exact ⟨s,by omega,h⟩
  have k := Nat.card_le_card_of_injective _ (U s).subtype_injective
  rw [Nat.card_eq_fintype_card (α:=G)] at k
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self E))
    (h.trans (k.trans cap))).elim

lemma tuple [Fintype G] [Nonempty X] (a : X → G) (gen : Stream.Full a)
    (cap : Fintype.card G≤2^E) : ∃ z : Fin E → X, Stream.Full (a ∘ z) := by
  obtain ⟨s,c,h⟩ := find_generators a gen cap
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=s) (β:=Fin E) (by simpa using c)
  let z := extend e (fun i : s => i.val) (fun _ => Classical.arbitrary X)
  refine ⟨z,top_unique (h.ge.trans (Subgroup.closure_mono ?_))⟩
  rintro _ ⟨x,hx,rfl⟩
  let i : s := ⟨x,hx⟩
  exact ⟨e i,congrArg a (e.injective.extend_apply _ _ i)⟩

lemma same_on_full {a : X → G} (gen : Stream.Full a) {p q : G →* T}
    (eq : ∀ i, p (a i)=q (a i)) : p=q := by
  ext x
  have hx : x∈Subgroup.closure (Set.range a) := gen.ge (Subgroup.mem_top x)
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact eq i
  | one => rw [map_one,map_one]
  | mul _ _ _ _ h k => rw [map_mul,map_mul,h,k]
  | inv _ _ h => rw [map_inv,map_inv,h]

lemma aut_count [Fintype G] [Fintype (MulAut G)] (cap : Fintype.card G≤2^E) :
    Fintype.card (MulAut G) ≤ 2^(E*E) := by
  obtain ⟨z,hz⟩ := tuple (id : G → G) (by simp [Stream.Full]) cap
  let ι := fun e : MulAut G => e ∘ z
  have inj : Injective ι := by
    intro e f h
    exact MulEquiv.toMonoidHom_injective
      (same_on_full hz (p:=e.toMonoidHom) (q:=f.toMonoidHom) fun i => congrFun h i)
  apply (Fintype.card_le_of_injective ι inj).trans
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left cap _

lemma subgroup_count [Fintype G] [Fintype (Subgroup G)] (cap : Fintype.card G≤2^E) :
    Fintype.card (Subgroup G) ≤ 2^(E*E) := by
  let v := fun a : Fin E → G => Subgroup.closure (Set.range a)
  have sur : Surjective v := by
    intro K
    have size := (Fintype.card_le_of_injective K.subtype K.subtype_injective).trans cap
    obtain ⟨a,h⟩ := tuple (id : K → K) (by simp [Stream.Full]) size
    refine ⟨K.subtype ∘ a,?_⟩
    have eq : Subgroup.closure (Set.range a)=⊤ := h
    unfold v
    rw [Set.range_comp,← MonoidHom.map_closure,eq,← MonoidHom.range_eq_map,Subgroup.range_subtype]
  apply (Fintype.card_le_of_surjective v sur).trans
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left cap _


def Section (D : ℕ) (G : Type) [Group G] :=
  ∃ H : Subgroup (Sym D), ∃ π : H →* G, Surjective π

lemma Section.sym (D : ℕ) : Section D (Sym D) :=
  ⟨⊤,Subgroup.subtype _,fun g => ⟨⟨g,Subgroup.mem_top g⟩,rfl⟩⟩

lemma Section.image (h : Section D G) (p : G →* T) (s : Surjective p) : Section D T := by
  obtain ⟨H,π,onto⟩ := h
  exact ⟨H,p.comp π,s.comp onto⟩

lemma Section.sub (h : Section D G) (K : Subgroup G) : Section D K := by
  obtain ⟨H,π,onto⟩ := h
  let L := K.comap π
  let U := L.map H.subtype
  have le : U ≤ H := Subgroup.map_subtype_le L
  let v := π.comp (Subgroup.inclusion le)
  have ok (x : U) : v x ∈ K := by
    obtain ⟨y,hy,ey⟩ := x.property
    have e : Subgroup.inclusion le x = y := Subtype.ext ey.symm
    rw [show v x = π (Subgroup.inclusion le x) from rfl,e]
    exact hy
  refine ⟨U,v.codRestrict K ok,?_⟩
  intro z
  obtain ⟨y,hy⟩ := onto z.val
  have k : y∈L := show π y∈K from hy.symm ▸ z.property
  exact ⟨⟨y.val,y,k,rfl⟩,Subtype.ext hy⟩

lemma Section.dvd [Fintype G] (h : Section D G) : Fintype.card G ∣ D.factorial := by
  obtain ⟨H,π,onto⟩ := h
  have d := dvd_trans (divides π onto) (subgroup_dvd H)
  unfold Descent.Sym at d
  rwa [Fintype.card_perm,Fintype.card_fin] at d

lemma Section.size [Fintype G] (h : Section D G) (cap : D.factorial ≤ 2^E) :
    Fintype.card G ≤ 2^E := (Nat.le_of_dvd (Nat.factorial_pos _) h.dvd).trans cap

lemma Section.pow [Fintype G] (h : Section D G) (x : G) : x^D.factorial=1 :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_card (x:=x)) h.dvd)

attribute [local instance] Socle.finite_subgroups

abbrev Rep (D : ℕ) := Σ H : Subgroup (Sym D), {K : Subgroup H // K.Normal}
instance Rep.norm (i : Rep D) : i.2.val.Normal := i.2.property

abbrev SectionGroup (i : Rep D) := i.1 ⧸ i.2.val
def iso (D : ℕ) : Setoid (Rep D) where
  r i j := Nonempty (SectionGroup i ≃* SectionGroup j)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Index (D : ℕ) := Quotient (iso D)
abbrev Model (i : Index D) := SectionGroup i.out

instance index_finite (D : ℕ) : Fintype (Index D) :=
  letI : Finite (Rep D) := inferInstance
  Fintype.ofFinite _

theorem model_section (i : Index D) : Section D (Model i) :=
  ⟨i.out.1,QuotientGroup.mk' _,QuotientGroup.mk'_surjective _⟩

theorem unique {i j : Index D} (h : Nonempty (Model i ≃* Model j)) : i=j :=
  i.out_eq.symm.trans ((Quotient.sound (s:=iso D) h).trans j.out_eq)

theorem capture (h : Section D G) : ∃ i : Index D, Nonempty (Model i ≃* G) := by
  obtain ⟨H,π,p⟩ := h
  let z : Rep D := ⟨H,π.ker,inferInstance⟩
  let i : Index D := Quotient.mk _ z
  obtain ⟨e⟩ : Nonempty (Model i ≃* SectionGroup z) :=
    Quotient.exact (s:=iso D) (show Quotient.mk _ i.out = Quotient.mk _ z from i.out_eq)
  exact ⟨i,⟨e.trans (QuotientGroup.quotientKerEquivOfSurjective π p)⟩⟩

theorem model_count (cap : D.factorial ≤ 2^E) :
    Fintype.card (Index D) ≤ 2^(E*E+E*E) := by
  letI : Fintype (Subgroup (Sym D)) := Fintype.ofFinite _
  letI : ∀ H : Subgroup (Sym D), Fintype (Subgroup H) := fun _ => Fintype.ofFinite _
  letI : ∀ H : Subgroup (Sym D), Fintype {K : Subgroup H // K.Normal} :=
    fun _ => Fintype.ofFinite _
  have le := (Section.sym D).size cap
  apply (Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s:=iso D))).trans
  rw [Fintype.card_sigma,pow_add]
  apply (sum_le_card_nsmul _ _ (2^(E*E)) ?_).trans
  · rw [card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (subgroup_count le)
  intro H _
  exact (Fintype.card_subtype_le _).trans (subgroup_count
    ((Fintype.card_le_of_injective _ H.subtype_injective).trans le))

end
end DFA.Deep
