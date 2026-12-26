import DFA.SectionModels
import DFA.BracketTree

/-!
# Boolean tests on one model with prescribed vanishing elsewhere

The output group is the monolith. At each level we realize the
support of a low-bias distribution. We obtain every value after
one final product. The cost parameter b counts bits of length.
-/
namespace DFA.Deep
noncomputable section
open Classical Function NormalWords Inverting Selector

variable {X Y G H : Type} [Group G] [Group H] {s b c : ℕ}

def eval (a : X → G) (w : Signed X) : G := val (signs a) w
def inverse (w : Signed X) := (w.map (fun x => (x.1,!x.2))).reverse
def relabel (z : X → Y) (w : Signed X) := w.map fun x => (z x.1,x.2)
def bracket (u v : Signed X) := u++v++inverse u++inverse v

@[simp] lemma eval_nil (a : X → G) : eval a []=1 := rfl

@[simp] lemma eval_append (a : X → G) (u v : Signed X) :
    eval a (u++v)=eval a u*eval a v := val_append _ _ _

@[simp] lemma inv_len (w : Signed X) : (inverse w).length=w.length := by simp [inverse]
@[simp] lemma name_len (z : X → Y) (w : Signed X) :
    (relabel z w).length=w.length := List.length_map _

@[simp] lemma eval_inverse (a : X → G) (w : Signed X) : eval a (inverse w)=(eval a w)⁻¹ := by
  induction w with
  | nil => simp [inverse]
  | cons x w ih =>
    rw [show inverse (x::w)=inverse w++[(x.1,!x.2)] by simp [inverse],eval_append,ih]
    cases x with
    | mk x s => cases s <;> simp [eval,signs]

lemma eval_name (a : Y → G) (z : X → Y) (w : Signed X) :
    eval a (relabel z w)=eval (a ∘ z) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change eval a ([(z x.1,x.2)]++relabel z w) = eval (a ∘ z) ([x]++w)
    rw [eval_append,eval_append,ih]
    rfl

lemma eval_map (f : G →* H) (a : X → G) (w : Signed X) :
    eval (f ∘ a) w = f (eval a w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons x w ih =>
    change eval (f ∘ a) ([x]++w) = f (eval a ([x]++w))
    rw [eval_append,eval_append,ih,map_mul]
    cases x with
    | mk x s => cases s <;> simp [eval,signs]

variable {D : ℕ} {i : Index D}
abbrev Ban (D : ℕ) (X : Type) := ∀ j : Index D, (X → Model j) → Prop

def Gate (i : Index D) (attached test : (X → Model i) → Prop) (off : Ban D X) (b : ℕ) :=
  ∀ n : monolith (Model i), ∃ w : Signed X, w.length≤2^b ∧
    (∀ a, attached a → eval a w=if test a then n.val else 1) ∧
    ∀ j a, off j a → eval a w=1

variable {A P Q : (X → Model i) → Prop} {B C : Ban D X}

lemma Gate.change (h : Gate i A P B b) (le : b≤c) (inc : ∀ j x, C j x → B j x) :
    Gate i A P C c := by
  intro n
  obtain ⟨w,len,yes₀,left⟩ := h n
  exact ⟨w,len.trans (Nat.pow_le_pow_right (by decide) le),yes₀,
    fun j x hx => left j x (inc j x hx)⟩

lemma Gate.weaken (h : Gate i A P B b) (le : b≤c) : Gate i A P B c :=
  h.change le (fun _ _ => id)

def Writes (i : Index D) (A P : (X → Model i) → Prop) (B : Ban D X) (l : ℕ)
    (n : monolith (Model i)) :=
  ∃ w : Signed X, w.length ≤ l ∧
    (∀ a, A a → eval a w=if P a then n.val else 1) ∧
    ∀ j a, B j a → eval a w=1

variable {x y : monolith (Model i)} {l m : ℕ}

lemma Writes.one : Writes i A P B l 1 := by
  exact ⟨[],Nat.zero_le _,fun _ _ => by simp,fun _ _ _ => rfl⟩

lemma Writes.weaken (h : Writes i A P B l x) (le : l≤m) : Writes i A P B m x := by
  obtain ⟨w,n,p,q⟩ := h
  exact ⟨w,n.trans le,p,q⟩

lemma Writes.inv (h : Writes i A P B l x) : Writes i A P B l x⁻¹ := by
  obtain ⟨w,n,p,q⟩ := h
  refine ⟨inverse w,by simpa,fun a ha => ?_,fun j a ha => ?_⟩
  · rw [eval_inverse,p a ha]
    split <;> simp
  rw [eval_inverse,q _ _ ha,inv_one]

lemma Writes.mul (h : Writes i A P B l x) (k : Writes i A P B m y) :
    Writes i A P B (l+m) (x*y) := by
  obtain ⟨u,n,p,q⟩ := h
  obtain ⟨v,r,g,f⟩ := k
  refine ⟨u++v,?_,fun a ha => ?_,fun j a ha => ?_⟩
  · rw [List.length_append]; omega
  · rw [eval_append,p a ha,g a ha]
    split <;> simp
  rw [eval_append,q _ _ ha,f _ _ ha,mul_one]

lemma combine {S : Set (monolith (Model i))} (h : Sampling.Cost S m x)
    (k : ∀ z∈S, Writes i A P B l z) : Writes i A P B (m*l) x := by
  obtain ⟨w,rfl,le,all⟩ := h
  apply Writes.weaken _ (Nat.mul_le_mul_right _ le)
  clear le
  induction w with
  | nil => exact Writes.one
  | cons z w ih =>
    have v : Writes i A P B l z := by
      rcases all z List.mem_cons_self with e|e
      · exact k _ e
      simpa only [inv_inv] using (k _ e).inv
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.prod_cons]
    exact v.mul (ih (fun _ e => all _ (List.mem_cons_of_mem _ e)))

lemma eval_bracket (a : X → G) (u v : Signed X) :
    eval a (bracket u v)=⁅eval a u,eval a v⁆ := by
  simp only [bracket,eval_append,eval_inverse,commutatorElement_def]

lemma Writes.join {S : (X → Model i) → Prop} {U : Ban D X} {g : monolith (Model i)}
    (h : Writes i A P B l x) (k : Writes i A Q C l y) (f : Writes i A S U l g)
    (active : ∀ a, P a → Q a → S a) :
    Writes i A (fun a => P a ∧ Q a) (fun j a => B j a ∨ C j a) (6*l) (g⁻¹*⁅x,y⁆*g) := by
  obtain ⟨u,hu,yes,no⟩ := h
  obtain ⟨v,hv,on_v,off_v⟩ := k
  obtain ⟨w,hw,goal,_⟩ := f
  refine ⟨inverse w++bracket u v++w,?_,?_,?_⟩
  · simp only [bracket,List.length_append,inv_len]; omega
  · intro a ha
    rw [eval_append,eval_append,eval_inverse,eval_bracket,yes a ha,on_v a ha]
    by_cases p : P a <;> by_cases q : Q a
    · rw [goal a ha]
      simp [p,q,active a p q,commutatorElement_def]
    all_goals simp [p,q,commutatorElement_def]
  intro j a ha
  rw [eval_append,eval_append,eval_inverse,eval_bracket]
  rcases ha with out|out
  · simp [no _ _ out,commutatorElement_def]
  simp [off_v _ _ out,commutatorElement_def]

end
end DFA.Deep
