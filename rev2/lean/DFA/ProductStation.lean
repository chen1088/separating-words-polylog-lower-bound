import DFA.QuotientCount

/-!
# Independent factors in a point stabilizer

In one ordering, a failed projection costs one bit of the orbit.
Use the reverse ordering too, then a commutator to isolate the factor.
-/
namespace DFA.DiameterProof.Packing
open Classical Function Equiv Subgroup Sampling Finset Cubic.Factors
noncomputable section

variable {I J E G T : Type} [Group G] [Group T]

def coord (p : G →* (I → T)) (i : I) : G →* T :=
  (Pi.evalMonoidHom (fun _ : I => T) i).comp p

def axis (p : G →* (I → T)) (i : I) : Subgroup G where
  carrier := {g | ∀ j, j ≠ i → p g j = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb j ne
    simp [ha j ne,hb j ne]
  inv_mem' := by
    intro a ha j ne
    simp [ha j ne]

instance normal_axis (p : G →* (I → T)) (i : I) : (axis p i).Normal := by
  constructor
  intro g hg a j ne
  simp [show p g j=1 from hg j ne]

variable {p : G →* (I → T)} {f : G →* Perm E} {x : E}

lemma axis_of_ker (p : G →* (I → T)) (i : I) : p.ker ≤ axis p i :=
  fun _ h _ _ => congrFun (MonoidHom.mem_ker.mp h) _

lemma axis_ker {i : I} {g : G} (m : g ∈ axis p i) (e : p g i=1) : p g=1 := by
  funext j
  by_cases a : j=i
  · exact a.symm ▸ e
  exact m j a

lemma axis_onto (s : Surjective p) (i : I) :
    Surjective ((coord p i).comp (axis p i).subtype) := by
  intro a
  obtain ⟨g,h⟩ := s (Pi.mulSingle i a)
  exact ⟨⟨g,fun j ne => by rw [h]; exact Pi.mulSingle_eq_of_ne ne _⟩,
    show p g i=a by rw [h]; exact Pi.mulSingle_eq_same _ _⟩

def Available [LinearOrder J] (p : G →* (I → T)) (f : G →* Perm E)
    (x : E) (o : I → J) (i : I) :=
  ∀ a : T, ∃ g : G, f g x=x ∧ p g i=a ∧ ∀ j, o j < o i → p g j=1

def Single (p : G →* (I → T)) (f : G →* Perm E) (x : E) (i : I) :=
  ∀ a : T, ∃ g ∈ axis p i, f g x=x ∧ p g i=a

variable [Fintype I] [Fintype E]

lemma bad_bits [LinearOrder J] (s : Surjective p) (f : G →* Perm E)
    (x : E) (o : I → J) :
    (univ.filter fun i => ¬ Available p f x o i).card ≤ Nat.log 2 (Fintype.card E) := by
  let B := univ.filter fun i => ¬ Available p f x o i
  have absent (i : ↥B) : ∃ a, ∀ g, f g x=x → p g i.val=a →
      ¬ ∀ j, o j < o i.val → p g j=1 := by
    have h := (mem_filter.mp i.property).2
    unfold Available at h
    push_neg at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun g t e w => by
      obtain ⟨j,l,ne⟩ := ha g t e
      exact ne (w j l)⟩
  choose a no using absent
  let code (b : ↥B → Bool) (j : I) : T :=
    if h : j ∈ B then if b ⟨j,h⟩ then a ⟨j,h⟩ else 1 else 1
  choose w hw using fun b => s (code b)
  let out (b) := f (w b) x
  have inj : Injective out := by
    intro b c same
    by_contra ne
    have diff : (univ.filter (fun i => b i ≠ c i)).Nonempty := by
      obtain ⟨i,h⟩ := Function.ne_iff.mp ne
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    obtain ⟨i,m,first⟩ := exists_min_image _ (fun i : ↥B => o i.val) diff
    have agree (j : I) (l : o j < o i.val) : code b j=code c j := by
      unfold code
      by_cases h : j ∈ B
      · have e : b ⟨j,h⟩=c ⟨j,h⟩ := by
          by_contra v
          exact (not_le.mpr l) (first ⟨j,h⟩ (mem_filter.mpr ⟨mem_univ _,v⟩))
        simp [h,e]
      simp [h]
    have test (b c : ↥B → Bool) (eq : out b=out c) (eb : b i=false) (ec : c i=true)
        (earlier : ∀ j, o j < o i.val → code b j=code c j) : False := by
      apply no i ((w b)⁻¹*w c)
      · rw [map_mul,map_inv,Perm.mul_apply,←show f (w b) x=f (w c) x from eq,Perm.inv_apply_self]
      · simp only [map_mul,map_inv,hw,Pi.mul_apply,Pi.inv_apply,code,dif_pos i.property]
        simp [eb,ec]
      intro j l
      simp [hw,earlier j l]
    have ih := (mem_filter.mp m).2
    cases eb : b i <;> cases ec : c i
    · exact ih (eb.trans ec.symm)
    · exact test b c same eb ec agree
    · exact test c b same.symm ec eb (fun j l => (agree j l).symm)
    exact ih (eb.trans ec.symm)
  have z := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at z
  exact Nat.le_log_of_pow_le (by decide) z

omit [Fintype E] [Fintype I] in
lemma single_of_both [IsSimpleGroup T] [LinearOrder J] (na : Nonabelian T) {i : I}
    {o : I → J} (inj : Injective o) (left : Available p f x o i)
    (right : Available p f x (OrderDual.toDual ∘ o) i) : Single p f x i := by
  let M := (MulAction.stabilizer (Perm E) x).comap f
  let q := (coord p i).comp M.subtype
  let N := (axis p i).comap M.subtype
  have full : Surjective q := by
    intro a
    obtain ⟨g,h,t,_⟩ := left a
    exact ⟨⟨g,h⟩,t⟩
  haveI : N.Normal := (normal_axis _ _).comap _
  have onto : Surjective (q.comp N.subtype) := by
    apply (either full N).resolve_left
    intro h
    obtain ⟨a,b,u⟩ := na
    obtain ⟨g,hg,pg,before⟩ := left a
    obtain ⟨k,hk,pk,after⟩ := right b
    let v : M := ⟨g,hg⟩
    let w : M := ⟨k,hk⟩
    have t : ⁅v,w⁆ ∈ N := by
      intro j ne
      change p ⁅g,k⁆ j=1
      rw [map_commutatorElement]
      change ⁅p g j,p k j⁆=1
      rcases lt_or_gt_of_ne (inj.ne ne) with l|l
      · rw [before _ l,commutatorElement_eq_one_iff_mul_comm,one_mul,mul_one]
      rw [after j l,commutatorElement_eq_one_iff_mul_comm,one_mul,mul_one]
    have e := MonoidHom.mem_ker.mp (h t)
    rw [map_commutatorElement,show q v=a from pg,show q w=b from pk] at e
    exact u (commutatorElement_eq_one_iff_mul_comm.mp e)
  intro z
  obtain ⟨g,hg⟩ := onto z
  exact ⟨g.val.val,g.property,g.val.property,hg⟩

theorem losses [IsSimpleGroup T] (na : Nonabelian T) (s : Surjective p)
    (f : G →* Perm E) (x : E) :
    (univ.filter fun i => ¬ Single p f x i).card ≤ 2 * Nat.log 2 (Fintype.card E) := by
  let o := Fintype.equivFin I
  have a := bad_bits s f x o
  have b := bad_bits s f x (OrderDual.toDual ∘ o)
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add a b)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and,mem_union] at hi ⊢
  exact or_iff_not_imp_left.mpr fun l r => hi (single_of_both na o.injective (of_not_not l) r)

end
end DFA.DiameterProof.Packing
