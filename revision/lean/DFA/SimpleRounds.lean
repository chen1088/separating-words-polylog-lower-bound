import DFA.Preparation
import DFA.Abelian
import DFA.Comparison
import DFA.Differences

/-!
# Lifting simple comparisons to literal binary words
-/

/-! Converting a replacement into the next binary code. -/
namespace DFA.Assembly
noncomputable section
open Classical Function NormalWords Descent
variable {l r u : ℕ} {Q : Effect r}

lemma accept_code (C : Code l) (w : Next r → List C.X) (inj : Injective w)
    (same : ∀ j, (w j).length=(w 0).length)
    (cost : (w 0).length≤2^u)
    (ok : ∀ z : Tests r, let A := C.diff z
                          let B := differences (val (C.read z) ∘ w) 0
                          Below A B ∧ Q A B) :
    ∃ D : State r, C.Within D u ∧
      ∀ z : Tests r, Below (C.diff z) (D.diff z) ∧ Q (C.diff z) (D.diff z) := by
  refine ⟨C.advance (next_size r) (first r) (second r) (apart r) w inj same,
    C.advance_fee (next_size r) (first r) (second r) (apart r) w inj same cost,?_⟩
  intro z
  rw [Code.advance_diff]
  exact ok z

lemma within_wide (C : State r) : Fintype.card C.X ≤ 2^wide r :=
  C.small.trans (Nat.pow_le_pow_right (by decide) (by unfold limit wide; omega))

theorem abelian_round (C : State r) : Achieve C (fee r 0) Abelian := by
  obtain ⟨w,inj,same,b,works⟩ := Delta.abelian_replacement
    (points r) (window r) (inputLog r) (E:=Fin (points r))
    (Fintype.card_fin _).le (ambient_any r _) _ (population r)
    (fun z => C.read z) C.ne
  have price := b.trans (walk_cost (within_wide C) (ab_cost r))
  apply Achieve.weaken _ (ab_fee r)
  apply accept_code C w inj same price
  intro z
  obtain ⟨sub,norm,h⟩ := works z (Finset.mem_univ _)
  exact ⟨.step .same sub norm,fun A _ => of_comm h A⟩

end
end DFA.Assembly

/-! Reading an orbit through a simple quotient. A generating first
window makes equivalence of two windows force equal kernels. -/
namespace DFA.Stream
noncomputable section
open Function Physical Phases Rows Sampling Splitting
variable {I X G H : Type} [Group G] [Group H] {R c n : ℕ}
variable (α : MulAut G) (d : X → G) (π : G →* H)

def orbit : Series X G := fun t x => (α^t) (d x)
def project : Series X H := fun t x => π (orbit α d t x)

lemma see_project (R t : ℕ) :
    see (project α d π) R t=atTime α π t ∘ see (orbit α d) R 0 := by
  funext p
  simp only [Function.comp_apply,see,project,orbit,atTime,zero_add,pow_add,MulAut.mul_apply]
  rfl

lemma project_strong (p : Surjective π) (gen : Full (see (orbit α d) R 0)) :
    Strong (project α d π) R := by
  intro t
  have onto : Surjective (atTime α π t) := p.comp (α^t).surjective
  rw [Full,see_project,Set.range_comp,← MonoidHom.map_closure,gen,
    Subgroup.map_top_of_surjective _ onto]

lemma project_distinct (gen : Full (see (orbit α d) R 0)) :
    Distinct (project α d π) R (period α π) := by
  intro s hs t ht φ e
  rw [see_project,see_project] at e
  have eq : φ.toMonoidHom.comp (atTime α π s)=atTime α π t := by
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨x,rfl⟩
    exact congrFun e x
  apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=Phases.act α) (x:=π.ker) hs ht).mp
  rw [act_iter,act_iter,← eq]
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply]
  exact (map_eq_one_iff _ φ.injective).symm

lemma project_travels {h : ℕ} {v : H} (inner : ∀ g, MulAut.conj v (π g)=π ((α^h) g)) :
    Travels (project α d π) h v := by
  intro t x
  rw [project,project,inner,orbit,orbit,Nat.add_comm t h,pow_add,MulAut.mul_apply]

lemma observed_project (t : ℕ) (w : Tape X) :
    observed (project α d π) t w=π (observed (orbit α d) t w) := by
  induction w generalizing t with
  | nil => rw [observed,observed,map_one]
  | cons z w ih =>
    rw [observed,observed,ih,map_mul]
    cases z
    · rw [slot,slot,map_one]
    rfl

variable {F : I → Type} [∀ i, Group (F i)] [Fintype G] [∀ i, Fintype (F i)]
  [∀ i, IsSimpleGroup (F i)] {w : Tape X}

theorem from_orbit (gen : Full (see (orbit α d) R 0)) (card : Fintype.card G≤2^R)
    (pos : 0<n) (e : α^n=1) (rough : Rough c n) (kill : Covers F R c w)
    (i : I) (ha : Nonabelian (F i)) (outer : SmallOuter (F i) c)
    (f : G →* F i) (onto : Surjective f) :
    f (observed (orbit α d) 0 w)=1 := by
  obtain ⟨lo,hi,ok,v,⟨inn,_⟩,_⟩ := inner_return α f onto ha card pos e rough outer
  rw [← observed_project]
  exact kill i _ _ v (candidate.mpr ⟨lo,hi,ok⟩) (project_travels _ _ _ inn)
    (project_strong _ _ _ onto gen) (project_distinct _ _ _ gen)

end
end DFA.Stream

/-! The source of a stream is the subgroup of equal-length
differences. The clock is conjugation by the chosen baseline. -/
namespace DFA.Stream
noncomputable section
open Classical NormalWords Physical
variable {X G : Type} [Group G] {R : ℕ} (a : X → G) (x : X)

def clock [Fintype G] : MulAut (differences a x) :=
  (differences a x).normalizerMonoidHom ⟨a x,diff_normal a x (letter_mem a x)⟩

def delta (y : X) : differences a x := ⟨a y*(a x)⁻¹,diff_letter a x y⟩

lemma clock_order [Fintype G] : clock a x ^ orderOf (a x)=1 := by
  rw [clock,← map_pow]
  rw [← map_one (differences a x).normalizerMonoidHom]
  congr 1
  exact Subtype.ext (pow_orderOf_eq_one _)

lemma orbit_val [Fintype G] (t : ℕ) (y : X) :
    (Stream.orbit (clock a x) (delta a x) t y).val=entry a x t y := by
  rw [Stream.orbit,clock,← map_pow]
  rfl

lemma full_on_subtype {H : Subgroup G} (d : X → H)
    (gen : Subgroup.closure (Set.range (H.subtype ∘ d))=H) : Full d := by
  apply Subgroup.map_injective H.subtype_injective
  rw [MonoidHom.map_closure,← Set.range_comp,gen]
  apply Subgroup.ext
  exact fun g => ⟨fun hg => ⟨⟨g,hg⟩,Subgroup.mem_top _,rfl⟩,fun ⟨u,_,e⟩ => e ▸ u.property⟩

lemma difference_full [Fintype G] (hc : Fintype.card G≤2^R) :
    Full (see (Stream.orbit (clock a x) (delta a x)) R 0) := by
  apply full_on_subtype
  refine Eq.trans ?_ (window_generates a x R hc)
  unfold window
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨⟨i,y⟩,rfl⟩
    refine ⟨i.val,i.isLt,y,?_⟩
    simp only [Function.comp_apply,Subgroup.subtype_apply,see,zero_add,orbit_val]
  rintro ⟨i,hi,y,rfl⟩
  refine ⟨(⟨i,hi⟩,y),?_⟩
  simp only [Function.comp_apply,Subgroup.subtype_apply,see,zero_add,orbit_val]

end
end DFA.Stream

/-! A blank is filled by the baseline letter. Comparing the result
with a constant word realizes exactly the observed stream product. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Phases NormalWords Sampling
variable {I X G : Type} [Group G] [Fintype G]
  {R c u : ℕ} (a : X → G) (x : X)

def fill (x : X) (p : Option X) := p.getD x

lemma consume (t : ℕ) (p : Option X) :
    a x^t * a (fill x p) =
      (slot (Stream.orbit (clock a x) (delta a x) t) p).val * a x^(t+1) := by
  cases p with
  | none => simp [slot,fill,pow_succ]
  | some y =>
    simp only [slot,orbit_val,entry,MulAut.conj_apply,fill,Option.getD_some,pow_succ,
      mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

lemma reading (t : ℕ) (w : Tape X) :
    a x^t * val a (w.map (fill x)) =
      (observed (Stream.orbit (clock a x) (delta a x)) t w).val * a x^(t+w.length) := by
  induction w generalizing t with
  | nil => simp [observed]
  | cons p w ih =>
    rw [List.map_cons,val_cons,← mul_assoc,consume,mul_assoc,ih,observed,Subgroup.coe_mul,
      mul_assoc,List.length_cons,show t+(w.length+1)=t+1+w.length by omega]

lemma compare_actual (w : Tape X) :
    val a (w.map (fill x)) * (val a (List.replicate w.length x))⁻¹ =
      (observed (Stream.orbit (clock a x) (delta a x)) 0 w).val := by
  have h := reading a x 0 w
  rw [pow_zero,one_mul,zero_add] at h
  rw [h,val_replicate,mul_inv_cancel_right]

variable {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] [∀ i, IsSimpleGroup (F i)]

theorem invisible (hc : Fintype.card G≤2^R) (rough : Rough c (orderOf (a x)))
    {w : Tape X} (kill : Covers F R c w) (i : I) (ha : Nonabelian (F i))
    (outer : SmallOuter (F i) c) :
    Invisible (differences a x)
      (val a (w.map (fill x)) * (val a (List.replicate w.length x))⁻¹) (F i) := by
  rw [compare_actual]
  intro π onto _
  exact from_orbit _ _ (difference_full a x hc) ((size_le _).trans hc)
    (orderOf_pos _) (clock_order a x) rough kill i ha outer π onto

omit [Group G] [Fintype G] in
theorem simple_pair (mask : Comparison X F R c u) {x y : X} (ne : x≠y)
    (nonab : ∀ i, Nonabelian (F i)) (outer : ∀ i, SmallOuter (F i) c) :
    ∃ p q : List X, p≠q ∧ p.length=q.length ∧ p.length≤2^u ∧
      ∀ (A : Type) [Group A] [Fintype A], Fintype.card A≤2^R →
        ∀ z : X → A, Rough c (orderOf (z x)) → ∀ i,
          Invisible (differences z x) (val z q * (val z p)⁻¹) (F i) := by
  obtain ⟨w,len,kill⟩ := mask y
  let t := some y::w
  refine ⟨List.replicate t.length x,t.map (fill x),?_,?_,?_,?_⟩
  · rw [show t.length=w.length+1 from rfl,List.replicate_succ]
    exact fun h => ne (List.cons.inj h).1
  · rw [List.length_replicate,List.length_map]
  · rw [List.length_replicate]; exact len
  exact fun A _ _ h z rough i => invisible z x h rough kill i (nonab i) (outer i)

end
end DFA.Stream

/-! One nonabelian comparison includes both its preparation and
the normal replacement. Its conclusion holds on every binary input. -/
namespace DFA.Assembly
noncomputable section
open Classical NormalWords Descent Sampling Phases
variable {I : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
  [∀ i, IsSimpleGroup (F i)] {r u : ℕ}

def AllModels {I : Type} (F : I → Type) [∀ i, Group (F i)] {P : Type}
    [Group P] (A B : Subgroup P) := ∀ i, Peels A B (F i)

theorem simple_round (g : ℕ) (C : State r) (nonab : ∀ i, Nonabelian (F i))
    (outer : ∀ i, SmallOuter (F i) (cut r g))
    (mask : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (window r) (cut r g) u) :
    Achieve C (fee r (u+surcharge r g)) (AllModels F) := by
  obtain ⟨D,cost,ready,equal⟩ := warm g C
  obtain ⟨p,q,ne,same,b,kill⟩ := Stream.simple_pair (mask D.X D.small) D.ne nonab outer
  obtain ⟨w,inj,len,price,works⟩ := quotient_replacement (window r) (inputLog r)
    (ambient r) _ (population r) (fun z => D.read z) D.x p q ne same
  have total := price.trans (walk_cost D.small b)
  have step (z : Tests r) :
      let A := D.diff z
      let B := differences (val (D.read z) ∘ w) 0
      Below A B ∧ AllModels F A B := by
    obtain ⟨sub,norm,h⟩ := works z (Finset.mem_univ _)
    exact ⟨.step .same sub norm,fun i =>
      of_simple (h _ (kill _ (ambient r) (D.read z) (ready z) i))⟩
  obtain ⟨E,time,h⟩ := accept_code D w inj len total (Q:=AllModels F) step
  refine ⟨E,(cost.trans time).mono (fee_sum r g u),?_⟩
  intro z
  rw [← equal]
  exact h z

end
end DFA.Assembly

/-! A common index set for all finite nonabelian simple groups
through an order ceiling. We do not count its elements. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling Descent

structure Index (b : ℕ) where
  H : Subgroup (Sym (2^b))
  simple : IsSimpleGroup H
  nonab : Nonabelian H
  card : Nat.card H ≤ 2^b

abbrev GroupAt {b : ℕ} (i : Index b) := ↥i.H
instance {b : ℕ} (i : Index b) : IsSimpleGroup (GroupAt i) := i.simple

lemma Index.size {b : ℕ} (i : Index b) : Fintype.card (GroupAt i) ≤ 2^b :=
  (Nat.card_eq_fintype_card.symm.le.trans i.card)

variable {b : ℕ} {S : Type} [Group S] [Fintype S] [IsSimpleGroup S]

lemma capture (ha : Nonabelian S) (size : Fintype.card S≤2^b) :
    ∃ i : Index b, Nonempty (GroupAt i ≃* S) := by
  obtain ⟨f,hf⟩ := regular size
  let e := MonoidHom.ofInjective hf
  letI : Nontrivial f.range := e.symm.toEquiv.nontrivial
  have sm : IsSimpleGroup f.range := IsSimpleGroup.isSimpleGroup_of_surjective
    f.rangeRestrict f.rangeRestrict_surjective
  have nonab : Nonabelian f.range := by
    obtain ⟨x,y,h⟩ := ha
    refine ⟨e x,e y,fun u => h ?_⟩
    simpa only [MulEquiv.symm_apply_apply] using u.map e.symm
  refine ⟨⟨f.range,sm,nonab,?_⟩,⟨e.symm⟩⟩
  rw [Nat.card_congr e.symm.toEquiv,Nat.card_eq_fintype_card]
  exact size

theorem all_bounded {P : Type} [Group P] {A B : Subgroup P}
    (ok : ∀ i : Index b, Peels A B (GroupAt i)) : Bounded A B b := by
  intro H _ _ _ nonab size
  obtain ⟨i,⟨e⟩⟩ := capture nonab size
  exact (ok i).copy e

end
end DFA.Uniform
