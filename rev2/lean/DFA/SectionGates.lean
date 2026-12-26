import DFA.SignalWords

/-!
# Boolean gates for one section

At the end of a circuit of depth s we have written every value in
the support of the s-th walk. One final product writes an arbitrary
element of the monolith. It costs at most E extra bits when the
section has order at most 2^E.
-/
namespace DFA.Deep
noncomputable section
open Classical Function NormalWords Inverting Selector Averaging Finset
attribute [local instance] Socle.finite_subgroups
variable {X Y G : Type} [Group G] {s b c D E : ℕ} {i : Index D}
  {A P Q S : (X → Model i) → Prop} {B C U : Ban D X}

def Level (i : Index D) (A P : (X → Model i) → Prop) (B : Ban D X) (b s : ℕ) :=
  ∀ n, (regular (monolith (Model i)) s).ok n → Writes i A P B (2^b) n

lemma Gate.start (h : Gate i A P B b) : Level i A P B b 0 := fun u _ => h u

lemma Level.change (h : Level i A P B b s) (le : b≤c) (inc : ∀ j x, C j x → B j x) :
    Level i A P C c s := by
  intro n m
  obtain ⟨w,l,p,q⟩ := h n m
  exact ⟨w,l.trans (Nat.pow_le_pow_right (by decide) le),p,fun j x hx => q j x (inc j x hx)⟩

lemma Level.finish (h : Level i A P B b s) (active : Active (Model i)) (cap : D.factorial≤2^E) :
    Gate i A P B (b+E) := by
  intro n
  have size := ((model_section i).sub (monolith (Model i))).size cap
  have e := combine (regular_diameter (perfect active) size s n) h
  rw [add_comm,pow_add]
  exact e

lemma Level.join (h : Level i A P B b s) (k : Level i A Q C b s)
    (base : Gate i A S U b) (ok : ∀ a, P a → Q a → S a) :
    Level i A (fun a => P a ∧ Q a) (fun j a => B j a ∨ C j a) (b+6) (s+1) := by
  intro n hn
  rw [pow_add]
  apply Writes.weaken _ (show 8*(6*2^b)≤2^b*2^6 by omega)
  apply combine (step_cost _ _ _ hn)
  rintro _ ⟨x,hx,y,hy,g,_,rfl⟩
  exact (h _ hx).join (k _ hy) (show Writes i A S U _ _ from base g) ok

lemma Level.next (h : Level i A P B b s) (base : Gate i A (fun _ => True) B b) :
    Level i A P B (b+6) (s+1) := by
  simpa only [and_self,or_self] using h.join h base (fun _ _ _ => trivial)

lemma Level.neg (h : Level i A P B b s) (base : Gate i A (fun _ => True) B b) :
    Level i A (fun a => ¬P a) B (b+7) (s+1) := by
  intro n hn
  obtain ⟨w,l,yes₀,off⟩ := base n
  obtain ⟨v,m,yes,no⟩ := h.next base n hn
  refine ⟨w++inverse v,?_,?_,?_⟩
  · rw [List.length_append,inv_len,pow_add]
    rw [pow_add] at m
    omega
  · intro a ha
    rw [eval_append,eval_inverse,yes₀ a ha,yes a ha]
    by_cases g : P a <;> simp [g]
  intro j a ha
  rw [eval_append,eval_inverse,off _ _ ha,no _ _ ha,inv_one,one_mul]

lemma levels {input : ((X → Model i) → Prop) → Prop} (k : Gate i A (fun _ => True) B b)
    (atom : ∀ P, input P → Gate i A P B b) (test : Depth input s P) :
    Level i A P B (b+7*s) s := by
  induction test with
  | atom h => exact (atom _ h).start
  | truth => exact k.start
  | neg _ ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact ih.neg (k.weaken (by omega))
  | both _ _ ih ik =>
    rw [Nat.mul_succ,← add_assoc]
    exact (ih.join ik (k.weaken (by omega)) (fun _ _ _ => trivial)).change (by omega)
      (fun _ _ t => .inl t)
  | later _ ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact (ih.next (k.weaken (by omega))).change (by omega) (fun _ _ => id)

theorem gates (active : Active (Model i)) (cap : D.factorial≤2^E)
    {input : ((X → Model i) → Prop) → Prop} (k : Gate i A (fun _ => True) B b)
    (atom : ∀ P, input P → Gate i A P B b) (test : Depth input s P) :
    Gate i A P B (b+7*s+E) :=
  (levels k atom test).finish active cap

theorem join (blocks : Y → Ban D X) (base : Gate i A P (fun _ _ => False) b)
    (step : ∀ y, Gate i A P (blocks y) b) (a : Finset Y) (small : a.card ≤ 2^c) :
    Level i A P (fun j x => ∃ y∈a, blocks y j x) (b+7*c) c := by
  induction c generalizing a with
  | zero =>
    by_cases u : a.Nonempty
    · obtain ⟨x,hx⟩ := u
      apply (step x).start.change le_rfl
      rintro j t ⟨y,hy,e⟩
      rwa [card_le_one_iff.mp small hx hy]
    apply base.start.change le_rfl
    rintro _ _ ⟨y,hy,_⟩
    exact u ⟨y,hy⟩
  | succ n ih =>
    obtain ⟨r,_,d,f⟩ := Sampling.halve a small
    have g := (ih r d).join (ih _ f) (base.weaken (by omega)) (fun _ p _ => p)
    simp only [and_self] at g
    rw [Nat.mul_succ,← add_assoc]
    apply g.change (by omega)
    rintro j t ⟨y,hy,e⟩
    by_cases m : y∈r
    · exact .inl ⟨y,m,e⟩
    exact .inr ⟨y,mem_sdiff.mpr ⟨hy,m⟩,e⟩

theorem join_all [Fintype Y] (active : Active (Model i)) (cap : D.factorial≤2^E)
    (blocks : Y → Ban D X) (base : Gate i A P (fun _ _ => False) b)
    (step : ∀ y, Gate i A P (blocks y) b) (small : Fintype.card Y ≤ 2^c)
    (cover : ∀ j a, B j a → ∃ y, blocks y j a) :
    Gate i A P B (b+7*c+E) := by
  apply Level.finish (s:=c) _ active cap
  apply (join blocks base step univ (by simpa using small : (univ : Finset Y).card≤2^c)).change le_rfl
  intro j a h
  obtain ⟨y,e⟩ := cover j a h
  exact ⟨y,mem_univ _,e⟩

def bundle [Fintype Y] (w : Y → Signed X) := univ.toList.flatMap w

lemma bundle_len [Fintype Y] {w : Y → Signed X} (le : ∀ y, (w y).length ≤ 2^b)
    (cap : Fintype.card Y ≤ 2^c) :
    (bundle w).length ≤ 2^(c+b) := by
  have upper (l : List Y) : (l.flatMap w).length ≤ l.length*2^b := by
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (le y)
  apply (upper _).trans
  rw [length_toList,card_univ,pow_add]
  exact Nat.mul_le_mul_right _ cap

lemma list_blank (a : X → G) {w : Y → Signed X} (l : List Y)
    (off : ∀ y∈l, eval a (w y)=1) : eval a (l.flatMap w)=1 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons,eval_append,off y List.mem_cons_self,one_mul]
    exact ih fun _ m => off _ (List.mem_cons_of_mem _ m)

lemma bundle_blank [Fintype Y] (a : X → G) {w : Y → Signed X}
    (off : ∀ y, eval a (w y)=1) : eval a (bundle w)=1 :=
  list_blank a _ fun _ _ => off _

lemma bundle_value [Fintype Y] (a : X → G) {w : Y → Signed X} (y : Y)
    (off : ∀ z, z≠y → eval a (w z)=1) : eval a (bundle w)=eval a (w y) := by
  suffices u : ∀ l : List Y, y∈l → l.Nodup → eval a (l.flatMap w)=eval a (w y) by
    exact u _ (mem_toList.mpr (mem_univ _)) (nodup_toList _)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.mem_cons,List.nodup_cons,List.flatMap_cons,eval_append]
    rintro (rfl|m) ⟨ne,nd⟩
    · rw [list_blank a l (fun z hz => off z (fun e => ne (e ▸ hz))),mul_one]
    rw [off x (fun e => ne (e.symm ▸ m)),one_mul,ih m nd]

end
end DFA.Deep
