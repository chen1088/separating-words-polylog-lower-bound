import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Basic

/-!
# Finite distributions, hitting probabilities, and simultaneous choices
-/

/-!
We need only finite averages of rational-valued functions. A law records
which outputs are allowed, a linear expectation, and a maximizing witness.
All laws below are built from points, finite uniform choices and mixtures.
-/
namespace DFA
noncomputable section
open Finset
open scoped BigOperators
open Classical

def bit (P : Prop) : ℚ := if P then 1 else 0

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

@[simp] lemma bit_true {P : Prop} (hp : P) : bit P = 1 := if_pos hp
@[simp] lemma bit_false {P : Prop} (hp : ¬P) : bit P = 0 := if_neg hp
lemma bit_not (P : Prop) : bit (¬P) = 1 - bit P := by
  by_cases h : P <;> simp [bit,h]

structure Law (X : Type) where
  ok : X → Prop
  avg : (X → ℚ) → ℚ
  fixed : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ c f, avg (fun x => c * f x) = c * avg f
  pick : ∀ f, ∃ x, ok x ∧ avg f ≤ f x

namespace Law
variable {X Y I : Type}

lemma sub (L : Law X) (f g : X → ℚ) :
    L.avg (fun x => f x - g x) = L.avg f - L.avg g := by
  have e := L.add f (fun x => (-1:ℚ)*g x)
  rw [L.scale] at e
  simpa only [neg_one_mul,sub_eq_add_neg] using e

lemma pick_min (L : Law X) (f : X → ℚ) : ∃ x, L.ok x ∧ f x ≤ L.avg f := by
  obtain ⟨x,hx,he⟩ := L.pick (fun y => (0:ℚ) - f y)
  rw [L.sub,L.fixed] at he
  exact ⟨x,hx,by linarith⟩

lemma mono (L : Law X) {f g : X → ℚ} (h : ∀ x, L.ok x → f x ≤ g x) :
    L.avg f ≤ L.avg g := by
  obtain ⟨x,hx,he⟩ := L.pick (fun y => f y - g y)
  rw [L.sub] at he
  linarith [h x hx]

lemma congr (L : Law X) {f g : X → ℚ} (h : ∀ x, L.ok x → f x = g x) :
    L.avg f = L.avg g :=
  le_antisymm (L.mono fun x hx => (h x hx).le) (L.mono fun x hx => (h x hx).ge)

lemma upper (L : Law X) {f : X → ℚ} {c : ℚ} (h : ∀ x, L.ok x → f x ≤ c) :
    L.avg f ≤ c := by
  obtain ⟨x,hx,he⟩ := L.pick f
  exact he.trans (h x hx)

lemma lower (L : Law X) {f : X → ℚ} {c : ℚ} (h : ∀ x, L.ok x → c ≤ f x) :
    c ≤ L.avg f := by
  obtain ⟨x,hx,he⟩ := L.pick_min f
  exact (h x hx).trans he

lemma sum (L : Law X) (S : Finset I) (f : I → X → ℚ) :
    L.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, L.avg (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [L.fixed]
  | @insert i S h ih =>
    simp only [Finset.sum_insert h]
    rw [L.add,ih]

lemma missing (L : Law X) (P : X → Prop) :
    L.avg (fun x => bit (¬P x)) = 1 - L.avg (fun x => bit (P x)) := by
  simp only [bit_not]
  rw [L.sub,L.fixed]

def point (x : X) : Law X where
  ok y := y=x
  avg f := f x
  fixed _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  pick _ := ⟨x,rfl,le_rfl⟩

def map (L : Law X) (a : X → Y) : Law Y where
  ok y := ∃ x, L.ok x ∧ a x = y
  avg f := L.avg (fun x => f (a x))
  fixed c := L.fixed c
  add f g := L.add _ _
  scale c f := L.scale _ _
  pick f := by
    obtain ⟨x,ok,he⟩ := L.pick (fun x => f (a x))
    exact ⟨a x,⟨x,ok,rfl⟩,he⟩

def bind (L : Law X) (F : X → Law Y) : Law Y where
  ok y := ∃ x, L.ok x ∧ (F x).ok y
  avg f := L.avg (fun x => (F x).avg f)
  fixed c := by simp only [Law.fixed]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  pick f := by
    obtain ⟨x,hx,ex⟩ := L.pick (fun x => (F x).avg f)
    obtain ⟨y,hy,ey⟩ := (F x).pick f
    exact ⟨y,⟨x,hx,hy⟩,ex.trans ey⟩

def mix (p : ℚ) (hp : 0 ≤ p) (hq : p ≤ 1) (A B : Law X) : Law X where
  ok x := A.ok x ∨ B.ok x
  avg f := p*A.avg f + (1-p)*B.avg f
  fixed c := by rw [A.fixed,B.fixed]; ring
  add f g := by rw [A.add,B.add]; ring
  scale c f := by rw [A.scale,B.scale]; ring
  pick f := by
    obtain ⟨x,hx,ex⟩ := A.pick f
    obtain ⟨y,hy,ey⟩ := B.pick f
    rcases le_total (f x) (f y) with le|le
    · refine ⟨y,Or.inr hy,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left (ex.trans le) hp,
         mul_le_mul_of_nonneg_left ey (sub_nonneg.mpr hq)]
    · refine ⟨x,Or.inl hx,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left ex hp,
         mul_le_mul_of_nonneg_left (ey.trans le) (sub_nonneg.mpr hq)]

def uniform (S : Finset X) (hs : S.Nonempty) : Law X where
  ok x := x ∈ S
  avg f := (∑ x ∈ S, f x) / (S.card : ℚ)
  fixed c := by
    have hc : (S.card:ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  add f g := by rw [Finset.sum_add_distrib,add_div]
  scale c f := by rw [← Finset.mul_sum,mul_div_assoc]
  pick f := by
    obtain ⟨x,hx,h⟩ := Finset.exists_max_image S f hs
    refine ⟨x,hx,?_⟩
    have hc : (0:ℚ) < S.card := by exact_mod_cast hs.card_pos
    apply (div_le_iff₀ hc).mpr
    calc
      ∑ y ∈ S, f y ≤ ∑ _y ∈ S, f x := Finset.sum_le_sum h
      _ = f x * S.card := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

lemma uniform_mul (S : Finset X) (hs : S.Nonempty) (f : X → ℚ) :
    (S.card:ℚ) * (uniform S hs).avg f = ∑ x ∈ S, f x := by
  have hc : (S.card:ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  change (S.card:ℚ) * ((∑ x ∈ S, f x) / S.card) = _
  field_simp

lemma summand_le {S : Finset X} (hs : S.Nonempty) {f : X → ℚ}
    (hf : ∀ x ∈ S, 0 ≤ f x) {x : X} (hx : x ∈ S) :
    f x ≤ (S.card:ℚ) * (uniform S hs).avg f := by
  rw [uniform_mul]
  exact Finset.single_le_sum hf hx

lemma atom {S : Finset X} (hs : S.Nonempty) {P : X → Prop}
    (h : ∃ x ∈ S, P x) :
    1 / (S.card:ℚ) ≤ (uniform S hs).avg (fun x => bit (P x)) := by
  obtain ⟨x,hx,hp⟩ := h
  have a := summand_le hs (f := fun x => bit (P x)) (fun y _ => bit_nonneg _) hx
  simp only [bit_true hp] at a
  apply (div_le_iff₀ (by exact_mod_cast hs.card_pos : 0 < (S.card:ℚ))).mpr
  rwa [mul_comm]

end Law

lemma sum_bits {I : Type} (S : Finset I) (P : I → Prop) [DecidablePred P] :
    (∑ i ∈ S, bit (P i)) = ((S.filter P).card : ℚ) := by
  calc
    _ = ∑ _i ∈ S.filter P, (1:ℚ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [bit,h]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma geometric_decay {x : ℚ} (_hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    (1-x)^n * (1+n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr h1) _)
    nlinarith [mul_nonneg (show (0:ℚ) ≤ (n:ℚ)+1 by positivity) (sq_nonneg x)]

end
end DFA

/-! Choose one list of allowed actions for all the original inputs. -/
namespace DFA
noncomputable section
open Finset
open scoped BigOperators
open Classical

variable {I X : Type}

/-- The action at an indicated cut succeeds, with success allowed to
depend on the history of all the actions before that cut. -/
def Hit (test : I → List X → X → Prop) (i : I) (w : List X) : Prop :=
  ∃ u a v, w = u ++ a :: v ∧ test i u a

def missed (t : Finset I) (test : I → List X → X → Prop) (w : List X) : Finset I :=
  t.filter fun i => ¬ Hit test i w

lemma miss_subset (t : Finset I) (test : I → List X → X → Prop) (w : List X) (a : X) :
    missed t test (w ++ [a]) ⊆ (missed t test w).filter (fun i => ¬ test i w a) := by
  intro i hi
  obtain ⟨it,bad⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨it,?_⟩,?_⟩
  · rintro ⟨u,b,v,rfl,hb⟩
    exact bad ⟨u,b,v ++ [a],by simp, hb⟩
  · intro ha
    exact bad ⟨w,a,[],rfl,ha⟩

lemma covers_step (L : Law X) (t : Finset I) (test : I → List X → X → Prop)
    {p : ℚ} (hp : ∀ i ∈ t, ∀ u, p ≤ L.avg (fun a => bit (test i u a))) (w : List X) :
    ∃ a, L.ok a ∧ ((missed t test (w ++ [a])).card:ℚ) ≤
        (1-p)*(missed t test w).card := by
  let s := missed t test w
  let cost := fun a => ∑ i ∈ s, bit (¬ test i w a)
  obtain ⟨a,ha,step⟩ := L.pick_min cost
  refine ⟨a,ha,?_⟩
  calc
    ((missed t test (w ++ [a])).card:ℚ) ≤ cost a := by
      dsimp only [cost]
      rw [sum_bits]
      exact_mod_cast Finset.card_le_card (miss_subset t test w a)
    _ ≤ L.avg cost := step
    _ = ∑ i ∈ s, L.avg (fun x => bit (¬ test i w x)) :=
      L.sum s (fun i x => bit (¬ test i w x))
    _ ≤ ∑ _i ∈ s, (1-p) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [L.missing (fun x => test i w x)]
      exact sub_le_sub_left (hp i (Finset.mem_filter.mp hi).1 w) 1
    _ = (1-p)*(missed t test w).card := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

lemma covers_steps (L : Law X) (t : Finset I) (test : I → List X → X → Prop)
    {p : ℚ} (p1 : p ≤ 1) (hp : ∀ i ∈ t, ∀ u, p ≤ L.avg (fun a => bit (test i u a)))
    (n : ℕ) :
    ∃ w : List X, w.length = n ∧ (∀ a ∈ w, L.ok a) ∧
      ((missed t test w).card:ℚ) ≤ (1-p)^n*t.card := by
  induction n with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    rw [pow_zero,one_mul]
    exact_mod_cast Finset.card_le_card (show missed t test [] ⊆ t from Finset.filter_subset _ _)
  | succ n ih =>
    obtain ⟨w,hn,hw,hwc⟩ := ih
    obtain ⟨a,ha,step⟩ := covers_step L t test hp w
    refine ⟨w++[a],by simp [hn],?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hw b hb
      · have e := List.mem_singleton.mp hb
        exact e.symm ▸ ha
    · rw [pow_succ',mul_assoc]
      exact step.trans (mul_le_mul_of_nonneg_left hwc (sub_nonneg.mpr p1))

lemma inverse_le_one {m : ℕ} (hm : 0 < m) : (1:ℚ) / m ≤ 1 := by
  have h : (1:ℚ) ≤ m := by exact_mod_cast hm
  exact div_le_self (by norm_num) h

lemma covers_decay {m q r : ℕ} (hm : 0 < m) (hr : r ≤ 2^q) :
    (1-(1:ℚ)/m)^(m*(q+1)) * r < 1 := by
  have pos : (0:ℚ) < m := by exact_mod_cast hm
  have hn := inverse_le_one hm
  have hp : 0 ≤ 1-(1:ℚ)/m := sub_nonneg.mpr hn
  have small : (1-(1:ℚ)/m)^m ≤ 1/2 := by
    have dec := geometric_decay (by positivity : 0 ≤ (1:ℚ)/m) hn m
    rw [mul_one_div_cancel pos.ne'] at dec
    linarith
  rw [pow_mul]
  calc
    _ ≤ ((1:ℚ)/2)^(q+1)*2^q := by
      exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hp _) small _)
        (by exact_mod_cast hr) (by positivity) (by positivity)
    _ = 1/2 := by rw [pow_succ,mul_right_comm,← mul_pow]; norm_num
    _ < 1 := by norm_num

theorem covers (L : Law X) (t : Finset I) (test : I → List X → X → Prop)
    {m q : ℕ} (hm : 0 < m) (ht : t.card ≤ 2^q)
    (hp : ∀ i ∈ t, ∀ u, (1:ℚ)/m ≤ L.avg (fun a => bit (test i u a))) :
    ∃ w : List X, w.length = m*(q+1) ∧ (∀ a ∈ w, L.ok a) ∧
      ∀ i ∈ t, Hit test i w := by
  obtain ⟨w,n,ok,small⟩ := covers_steps L t test (inverse_le_one hm) hp (m*(q+1))
  have hsmall := lt_of_le_of_lt small (covers_decay hm ht)
  refine ⟨w,n,ok,?_⟩
  intro i hi
  by_contra miss
  have pos : 0 < (missed t test w).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,miss⟩⟩
  exact (not_le.mpr hsmall) (by exact_mod_cast pos)

theorem covers_static (L : Law X) (t : Finset I) (test : I → X → Prop)
    {m q : ℕ} (hm : 0 < m) (ht : t.card ≤ 2^q)
    (hp : ∀ i ∈ t, (1:ℚ)/m ≤ L.avg (fun a => bit (test i a))) :
    ∃ w : List X, w.length = m*(q+1) ∧ (∀ a ∈ w, L.ok a) ∧
      ∀ i ∈ t, ∃ a ∈ w, test i a := by
  obtain ⟨w,n,ok,hit⟩ := covers L t (fun i _ => test i) hm ht (fun i it _ => hp i it)
  refine ⟨w,n,ok,?_⟩
  intro i it
  obtain ⟨u,a,v,rfl,ha⟩ := hit i it
  exact ⟨a,by simp,ha⟩

end
end DFA
