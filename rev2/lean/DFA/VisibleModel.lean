import DFA.Comparison
import DFA.SeedList
import DFA.SectionGates

/-!
# Reading a model and a distinguished point from a complete dictionary

Use one candidate for each model, each assignment of generator labels and
each possible preimage of the point. The table of products, the
coverage test and the test of the point cost a bounded number of
balanced layers. A single choice works for all subsequent requests.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Bounds Sampling NormalWords Selector Uniform Inverting

variable {I X Y : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
  {G : Y → Type} [∀ y, Group (G y)] {A : X → ∀ y, G y} {b : ℕ}

structure ModelWords (H : Type) [Group H] (b : ℕ) where
  z : Fin 11 → H
  w : H → Signed (Fin 11)
  len : ∀ x, (w x).length ≤ 2^b
  correct : ∀ x, Deep.eval z (w x) = x

lemma model_words {H : Type} [Group H] [Fintype H]
    (seeds : Seeds H) (size : Fintype.card H ≤ 2^b) : Nonempty (ModelWords H b) := by
  obtain ⟨z,gen⟩ := seeds
  choose w len ok using fun x => spell (finite_diameter gen x)
  exact ⟨z,w,fun x => (len x).trans size,ok⟩

abbrev Trial (F : I → Type) (X : Type) := Σ i, (Fin 11 → X) × F i

omit [∀ i, Group (F i)] in
lemma trial_size [Fintype I] [Fintype X] (few : Fintype.card I ≤ 2^b)
    (size : ∀ i, Fintype.card (F i) ≤ 2^b) (width : Upper b 101 (Fintype.card X)) :
    Upper b 1113 (Fintype.card (Trial F X)) := by
  apply Upper.mk
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : I, 2^(1112*(b+1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      exact ((width.pow 11).mul (Upper.initial (size i))).out
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact ((Upper.initial few).mul (show Upper b 1112 (2^(1112*(b+1))) from ⟨le_rfl⟩)).out

variable (A) (p : ∀ i, ModelWords (F i) b) (v : ∀ y, G y) (t : Trial F X)

def table (x : F t.1) := Deep.eval A (Deep.relabel t.2.1 ((p t.1).w x))

omit [∀ i, Fintype (F i)] in
lemma table_cost (x : F t.1) : Cheap A b 1 (table A p t x) := by
  apply Cheap.of_cost (signed_cost _)
  rw [Deep.name_len]
  exact Upper.initial ((p t.1).len x)

def Passes (y : Y) :=
  (∀ x z, table A p t (x*z) y = (table A p t x*table A p t z) y) ∧
  (∀ j, ¬∀ x, ¬table A p t x y = A j y) ∧
  table A p t t.2.2 y = v y

variable [Fintype X] [∀ y, Fintype (G y)]

lemma passes_test (ctx : Context A b 101) (known : Cheap A b 0 v)
    (size : ∀ i, Fintype.card (F i) ≤ 2^b) :
    Shallow A b 3 106 (Passes A p v t) := by
  have u := Upper.initial (size t.1)
  have lt := table_cost A p t
  have mul : Shallow A b 3 2 (fun y =>
      ∀ x z, table A p t (x*z) y = (table A p t x*table A p t z) y) := by
    apply Shallow.every u
    intro x
    apply Shallow.every u
    exact fun z => (lt _).eqTest ((lt _).mul (lt _))
  have sur : Shallow A b 3 104 (fun y => ∀ j, ¬∀ x, ¬table A p t x y = A j y) := by
    apply Shallow.every ctx.width
    intro j
    apply Shallow.neg
    apply Shallow.every u
    intro x
    exact (((lt x).eqTest (.letter j)).mono (by decide : max 1 0+1≤3) le_rfl).neg
  exact mul.both (sur.both (((lt _).eqTest known).mono (by decide) (le_refl 0)))


omit [∀ i, Fintype (F i)] in
lemma some_trial (ctx : Context A b 101) (y : Y) (i : I) (e : F i ≃* G y) :
    ∃ t, Passes A p v t y := by
  choose j hj using fun k => ctx.all y (Set.mem_univ (e ((p i).z k)))
  let t : Trial F X := ⟨i,j,e.symm (v y)⟩
  have eq : atInput A y ∘ j = e.toMonoidHom ∘ (p i).z := funext hj
  have val (x : F i) : table A p t x y = e x := by
    rw [table,Deep.eval,evaluate_signs]
    change Deep.eval (atInput A y) (Deep.relabel j ((p i).w x)) = _
    rw [Deep.eval_name,eq,Deep.eval_map,(p i).correct]
    rfl
  refine ⟨t,fun x z => ?_,fun a h => ?_,?_⟩
  · rw [Pi.mul_apply,val,val,val,map_mul]
  · exact h (e.symm (A a y)) ((val _).trans (e.apply_symm_apply _))
  exact (val _).trans (e.apply_symm_apply _)

variable [∀ i, IsSimpleGroup (F i)] [∀ y, IsSimpleGroup (G y)]

omit [∀ i, Fintype (F i)] in
lemma trial_iso (ctx : Context A b 101) (y : Y) (ok : Passes A p v t y) :
    ∃ e : F t.1 ≃* G y, e t.2.2 = v y ∧ ∀ x, e x = table A p t x y := by
  let f := MonoidHom.mk' (fun x => table A p t x y) ok.1
  have sur : Surjective f := by
    intro z
    obtain ⟨j,h⟩ := ctx.all y (Set.mem_univ z)
    exact (not_forall.mp (ok.2.1 j)).imp (fun x hx => (not_not.mp hx).trans h)
  exact ⟨MulEquiv.ofBijective f ⟨simple_injective f sur,sur⟩,ok.2.2,fun _ => rfl⟩

def readPrice := 1113+(3+Uniform.charge 101 (106+1113+2))

structure Visible (A : X → ∀ y, G y) (F : I → Type) [∀ i, Group (F i)] (b : ℕ)
    (v : ∀ y, G y) where
  i : Y → I
  e : ∀ y, F (i y) ≃* G y
  known : ∀ W : ∀ i, F i → F i,
    Cheap A b readPrice (fun y => e y (W (i y) ((e y).symm (v y))))

theorem visible [Fintype I] (seeds : ∀ i, Seeds (F i))
    (few : Fintype.card I ≤ 2^b) (size : ∀ i, Fintype.card (F i) ≤ 2^b)
    (ctx : Context A b 101) (known : Cheap A b 0 v)
    (fit : ∀ y, ∃ i, Nonempty (F i ≃* G y)) : Nonempty (Visible A F b v) := by
  let P := fun i => choice (model_words (seeds i) (size i))
  have yes (y : Y) : ∃ t, Passes A P v t y := by
    obtain ⟨i,⟨e⟩⟩ := fit y
    exact some_trial A P v ctx y i e
  have s := trial_size few size ctx.width
  obtain ⟨k,h,low⟩ := shallow_pick s (fun t => passes_test A P v t ctx known size) yes
  choose e he hv using fun y => trial_iso A P v (k y) ctx y (h y)
  refine ⟨fun y => (k y).1,e,fun W => ?_⟩
  let f (t : Trial F X) := table A P t (W t.1 t.2.2)
  apply ctx.branch s k f low (fun t => (table_cost A P t _).mono (by decide))
  intro y
  rw [← he y,MulEquiv.symm_apply_apply]
  exact (hv y _).symm

end
end DFA.Revision
