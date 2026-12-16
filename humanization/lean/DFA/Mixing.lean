import DFA.Averages
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Option

/-!
# A common positive walk from signed diameter
-/

/-! A finite rational substitute for the entropy estimate. A sum of
dyadic convex functions detects a change in any test of values in [0,1].
Only the elementary square inequality is needed. -/
namespace DFA.Entropy
noncomputable section
open Finset

def width (i : ℕ) : ℚ := 1 / 2^i
lemma width_pos (i : ℕ) : 0 < width i := div_pos (by norm_num) (pow_pos (by norm_num) _)
lemma width_succ (i : ℕ) : 2 * width (i+1) = width i := by
  unfold width
  rw [pow_succ]
  field_simp
  ring

def part (i : ℕ) (x : ℚ) := x^2 / (x + width i)
def slope (i : ℕ) (y : ℚ) := 1 - (width i)^2 / (y+width i)^2
def rem (i : ℕ) (x y : ℚ) := part i x - part i y - slope i y * (x-y)
def score (R : ℕ) (x : ℚ) := ∑ i ∈ range (R+1), part i x
def tangent (R : ℕ) (y : ℚ) := ∑ i ∈ range (R+1), slope i y
def gap (R : ℕ) (x y : ℚ) := score R x - score R y - tangent R y * (x-y)

variable {R i : ℕ} {x y : ℚ}

lemma part_nonneg (hx : 0 ≤ x) (i : ℕ) : 0 ≤ part i x := by
  have := width_pos i
  exact div_nonneg (sq_nonneg _) (add_nonneg hx this.le)

lemma part_le (hx : 0 ≤ x) (i : ℕ) : part i x ≤ x := by
  have hp := width_pos i
  apply (div_le_iff₀ (by positivity : 0 < x + width i)).mpr
  nlinarith [mul_nonneg hx hp.le]

lemma score_nonneg (hx : 0 ≤ x) (R : ℕ) : 0 ≤ score R x :=
  sum_nonneg fun i _ => part_nonneg hx i

lemma score_le (hx : 0 ≤ x) (R : ℕ) : score R x ≤ ((R:ℚ)+1)*x := by
  apply (sum_le_sum (s := range (R+1)) fun i _ => part_le hx i).trans
  simp [nsmul_eq_mul]

lemma rem_mul (i : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+width i)*(y+width i)^2 * rem i x y = (width i)^2*(x-y)^2 := by
  have := width_pos i
  have px : x+width i ≠ 0 := by positivity
  have py : y+width i ≠ 0 := by positivity
  unfold rem part slope
  field_simp
  ring

lemma rem_nonneg (i : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ rem i x y := by
  have := width_pos i
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (x+width i)*(y+width i)^2)
  rw [rem_mul _ hx hy]
  positivity

lemma gap_sum (R : ℕ) (x y : ℚ) : gap R x y = ∑ i ∈ range (R+1), rem i x y := by
  simp only [gap,score,tangent,rem,sum_sub_distrib,sum_mul]

lemma gap_nonneg (R : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gap R x y := by
  rw [gap_sum]
  exact sum_nonneg fun i _ => rem_nonneg i hx hy

lemma choose_width (R : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    ∃ i ≤ R, x ≤ width i ∧ y ≤ width i ∧ width i ≤ 2*(x+y+width R) := by
  let t := (range (R+1)).filter (fun i => x ≤ width i ∧ y ≤ width i)
  have ht : 0 ∈ t := by simp [t,width,hx',hy']
  obtain ⟨i,hi,hm⟩ := exists_max_image t id ⟨0,ht⟩
  have h := mem_filter.mp hi
  have hiR := Nat.le_of_lt_succ (mem_range.mp h.1)
  refine ⟨i,hiR,h.2.1,h.2.2,?_⟩
  by_cases eq : i = R
  · rw [eq]
    linarith [width_pos R]
  have no : i+1 ∉ t := fun a => (Nat.not_succ_le_self i) (hm _ a)
  by_contra! hh
  apply no
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),?_⟩
  constructor <;> linarith [width_succ i,width_pos R]

lemma square_bound (R : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    (x-y)^2 ≤ 16*(x+y+width R)*gap R x y := by
  obtain ⟨i,hi,xi,yi,size⟩ := choose_width R hx hy hx' hy'
  have small : rem i x y ≤ gap R x y := by
    rw [gap_sum]
    exact single_le_sum (fun j _ => rem_nonneg j hx hy) (mem_range.mpr (by omega))
  have pw := width_pos i
  have pr := width_pos R
  have coeff : (x+width i)*(y+width i)^2 ≤ (width i)^2 * (16*(x+y+width R)) := by
    calc
      _ ≤ (2 * width i) * (2 * width i)^2 := by gcongr <;> linarith
      _ = (width i)^2 * (8*width i) := by ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (width i)^2)
  rw [← rem_mul i hx hy, ← mul_assoc]
  exact mul_le_mul coeff small (rem_nonneg _ hx hy) (by positivity)

lemma pay (R : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (D : ℚ) {f : ℚ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    D * (f*x - f*y) ≤ 16*D^2*gap R x y + (x+y+width R) := by
  have hp := width_pos R
  have ss : 0 < x+y+width R := by positivity
  have key : D*(x-y) ≤ 16*D^2*gap R x y + (x+y+width R) := by
    apply le_of_mul_le_mul_left _ ss
    have mc := mul_le_mul_of_nonneg_left (square_bound R hx hy hx' hy') (sq_nonneg D)
    nlinarith only [mc,sq_nonneg (D*(x-y) - (x+y+width R)/2),
      sq_nonneg (x+y+width R)]
  rw [show D * (f*x - f*y) = f*(D*(x-y)) by ring]
  exact (mul_le_mul_of_nonneg_left key hf).trans
    (mul_le_of_le_one_left (add_nonneg
      (mul_nonneg (by positivity) (gap_nonneg R hx hy)) ss.le) hf')

end
end DFA.Entropy

/-! Change in the expected score under averaging. We apply only
rational identities and inequalities on finite distributions. -/
namespace DFA.Entropy
noncomputable section
open Finset Classical
variable {G X : Type}

def atom (M : Law G) (v : G) : ℚ := M.avg fun u => bit (u=v)
lemma atom_nonneg (M : Law G) (v : G) : 0 ≤ atom M v :=
  M.lower fun _ _ => bit_nonneg _
lemma atom_le (M : Law G) (v : G) : atom M v ≤ 1 :=
  M.upper fun _ _ => bit_le _

variable [Fintype G]

lemma by_atoms (M : Law G) (f : G → ℚ) :
    (∑ v, f v * atom M v) = M.avg f := by
  calc
    _ = ∑ v, M.avg fun u => f v * bit (u=v) := by simp only [Law.scale,atom]
    _ = M.avg (fun u => ∑ v, f v * bit (u=v)) :=
        (M.sum univ fun v u => f v * bit (u=v)).symm
    _ = _ := by
      apply M.congr
      intro u _
      simp [bit]

lemma total (M : Law G) : (∑ v, atom M v) = 1 := by
  simpa only [one_mul,Law.fixed] using by_atoms M (fun _ => 1)

def pot (R : ℕ) (M : Law G) := ∑ v, score R (atom M v)
def jump (R : ℕ) (M N : Law G) := ∑ v, gap R (atom M v) (atom N v)

lemma pot_nonneg (R : ℕ) (M : Law G) : 0 ≤ pot R M :=
  sum_nonneg fun v _ => score_nonneg (atom_nonneg M v) R

lemma pot_le (R : ℕ) (M : Law G) : pot R M ≤ (R:ℚ)+1 := by
  apply (sum_le_sum (s := univ) fun v _ => score_le (atom_nonneg M v) R).trans
  rw [← mul_sum,total,mul_one]

lemma pot_map (R : ℕ) (M : Law G) (e : G ≃ G) :
    pot R (M.map e) = pot R M := by
  unfold pot
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro v _
  have eq : atom (M.map e) (e v) = atom M v := by
    change M.avg (fun u => bit (e u = e v)) = _
    simp only [Equiv.apply_eq_iff_eq,atom]
  rw [eq]

lemma jump_nonneg (R : ℕ) (M N : Law G) : 0 ≤ jump R M N :=
  sum_nonneg fun v _ => gap_nonneg R (atom_nonneg M v) (atom_nonneg N v)

lemma avg_jump (R : ℕ) (L : Law X) (A : X → Law G) :
    L.avg (fun x => jump R (A x) (L.bind A)) =
      L.avg (fun x => pot R (A x)) - pot R (L.bind A) := by
  let N := L.bind A
  have atN (v : G) : L.avg (fun x => atom (A x) v) = atom N v := rfl
  unfold jump pot
  rw [L.sum univ (fun v x => gap R (atom (A x) v) (atom N v)),
      L.sum univ (fun v x => score R (atom (A x) v)),← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [gap,Law.sub,Law.scale,Law.fixed,atN,sub_self,mul_zero,sub_zero]
  rfl

lemma width_total (R : ℕ) (card : Fintype.card G ≤ 2^R) :
    (∑ _v : G, width R) ≤ 1 := by
  rw [sum_const,nsmul_eq_mul,card_univ,width,← mul_div_assoc,mul_one]
  exact (div_le_iff₀ (by positivity : (0:ℚ)<2^R)).mpr (by rw [one_mul]; exact_mod_cast card)

lemma event_change (R : ℕ) (card : Fintype.card G ≤ 2^R)
    (M N : Law G) (D : ℚ) (f : G → ℚ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    D * (M.avg f - N.avg f) ≤ 16*D^2*jump R M N + 3 := by
  rw [← by_atoms M,← by_atoms N,← sum_sub_distrib,mul_sum]
  apply (sum_le_sum (s := univ) fun v _ =>
    pay R (atom_nonneg M v) (atom_nonneg N v) (atom_le M v) (atom_le N v) D
      (hf v) (hf' v)).trans
  simp only [sum_add_distrib,← mul_sum,total,jump]
  linarith [width_total (G:=G) R card]

/-- A bound for one component of an average of relabelings. -/
lemma jump_translate (R : ℕ) (M : Law G) (s : Finset X) (ne : s.Nonempty)
    (a : X → G ≃ G) (x : X) (hx : x ∈ s) :
    let N := (Law.uniform s ne).bind fun i => M.map (a i)
    jump R (M.map (a x)) N ≤ (s.card:ℚ)*(pot R M - pot R N) := by
  let N := (Law.uniform s ne).bind fun i => M.map (a i)
  have h := Law.summand_le ne (f:= fun i => jump R (M.map (a i)) N)
    (fun i _ => jump_nonneg R (M.map (a i)) N) hx
  have eq := avg_jump R (Law.uniform s ne) (fun i => M.map (a i))
  simp only [pot_map,Law.fixed] at eq
  rw [eq] at h
  exact h

end
end DFA.Entropy

/-! A lazy positive word, with time averaged over a polynomial interval.
The law depends on the alphabet and a bound on the log of the group order.
It does not depend on the assignment of the generators to group elements. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical Entropy
variable {X G : Type} [Group G]

def val (a : X → G) (w : List X) := (w.map a).prod

@[simp] lemma val_nil (a : X → G) : val a [] = 1 := rfl
@[simp] lemma val_cons (a : X → G) (x : X) (w : List X) :
    val a (x::w) = a x * val a w := by simp [val]
@[simp] lemma val_append (a : X → G) (u v : List X) :
    val a (u++v) = val a u * val a v := by simp [val]

variable [Fintype X]

def choose (X : Type) [Fintype X] : Law (Option X) :=
  Law.uniform univ univ_nonempty

def walk (X : Type) [Fintype X] : ℕ → Law (List X)
  | 0 => Law.point []
  | n+1 => (choose X).bind fun i => (walk X n).map (i.toList ++ ·)

lemma walk_length {w : List X} {n : ℕ} (h : (walk X n).ok w) : w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    have hw : w = [] := h
    simp [hw]
  | succ n ih =>
    rw [walk] at h
    obtain ⟨i,_,v,hv,rfl⟩ := h
    have hi := ih hv
    cases i <;> simp <;> omega

def dist (a : X → G) (n : ℕ) := (walk X n).map (val a)
def shift (a : X → G) (j : Option X) : G ≃ G := Equiv.mulLeft (val a j.toList)

lemma dist_succ (a : X → G) (n : ℕ) (f : G → ℚ) :
    (dist a (n+1)).avg f =
    ((choose X).bind fun i => (dist a n).map (shift a i)).avg f := by
  unfold dist
  rw [walk]
  change (choose X).avg (fun i => (walk X n).avg fun w => f (val a (i.toList++w))) =
    (choose X).avg (fun i => (walk X n).avg fun w => f (val a i.toList * val a w))
  simp only [val_append]

variable [Fintype G]

lemma shift_charge (a : X → G) (R n : ℕ) (hc : Fintype.card G ≤ 2^R)
    (D : ℚ) (f : G → ℚ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) (i : Option X) :
    D * (((dist a n).map (shift a i)).avg f - (dist a (n+1)).avg f) ≤
      16*D^2*((Fintype.card X:ℚ)+1)*(pot R (dist a n) - pot R (dist a (n+1))) + 3 := by
  let N := (choose X).bind fun j => (dist a n).map (shift a j)
  have eq : pot R (dist a (n+1)) = pot R N := by
    unfold pot atom
    simp only [dist_succ,N]
  rw [dist_succ,eq]
  apply (event_change R hc ((dist a n).map (shift a i)) N D f hf hf').trans
  have h := jump_translate R (dist a n) univ univ_nonempty (shift a) i (mem_univ i)
  simp only [card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one] at h
  rw [mul_assoc (16*D^2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*D^2)) 3

lemma step_charge (a : X → G) (R n : ℕ) (hc : Fintype.card G ≤ 2^R)
    (D : ℚ) (f : G → ℚ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) (x : X) :
    D * ((dist a n).avg (fun z => f (a x * z)) - (dist a n).avg f) ≤
      32*D^2*((Fintype.card X:ℚ)+1)*(pot R (dist a n) - pot R (dist a (n+1))) + 6 := by
  have p := shift_charge a R n hc D f hf hf' (some x)
  have q := shift_charge a R n hc (-D) f hf hf' none
  have a₁ : ((dist a n).map (shift a (some x))).avg f =
      (dist a n).avg (fun z => f (a x * z)) := by
    change (dist a n).avg (fun z => f (val a [x]*z)) = _
    simp only [val_cons,val_nil,mul_one]
  have a₀ : ((dist a n).map (shift a none)).avg f = (dist a n).avg f := by
    change (dist a n).avg (fun z => f (val a []*z)) = _
    simp only [val_nil,one_mul]
  rw [a₁] at p
  rw [a₀] at q
  linarith only [p,q]

end
end DFA.NormalWords

/-! Signed words, positive substitution, and length after a later change
of alphabet which can have nonconstant block lengths. A true sign means
an occurrence of an inverse. -/
namespace DFA.Inverting
open NormalWords
variable {X Y G : Type} [Group G]

abbrev Tuple (X : Type) := X → List X
abbrev Signed (X : Type) := List (X × Bool)

def Correct (a : X → G) (P : Tuple X) := ∀ i, val a (P i) = (a i)⁻¹

def signs (a : X → G) (l : X × Bool) := if l.2 then (a l.1)⁻¹ else a l.1
def replace (P : Tuple X) (l : X × Bool) := if l.2 then P l.1 else [l.1]
def expand (P : Tuple X) (w : Signed X) := w.flatMap (replace P)

def mass (l : X → ℕ) (w : List X) := (w.map l).sum

@[simp] lemma mass_nil (l : X → ℕ) : mass l [] = 0 := rfl
@[simp] lemma mass_cons (l : X → ℕ) (x : X) (w : List X) :
    mass l (x::w) = l x + mass l w := by simp [mass]
@[simp] lemma mass_append (l : X → ℕ) (u v : List X) :
    mass l (u++v) = mass l u + mass l v := by simp [mass]

lemma mass_one (w : List X) : mass (fun _ => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons i w h => rw [mass_cons,h,List.length_cons,add_comm]

lemma flatten_mass (a : X → List Y) (w : List X) :
    (w.flatMap a).length = mass (fun i => (a i).length) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons,List.length_append,ih,mass_cons]

lemma flatten_value (b : Y → G) (a : X → List Y) (w : List X) :
    val b (w.flatMap a) = val (fun i => val b (a i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons,val_append,ih,val_cons]

theorem expansion {a : X → G} {P : Tuple X} (h : Correct a P) (w : Signed X) :
    val a (expand P w) = val (signs a) w := by
  have eq : (fun i => val a (replace P i)) = signs a := by
    funext i
    rcases i with ⟨i,_|_⟩
    · simp [replace,signs]
    · exact h i
  rw [expand,flatten_value,eq]

def Within (l : X → ℕ) (b : ℕ) (P : Tuple X) : Prop :=
  (∀ i, l i ≤ b) ∧ (∀ i, mass l (P i) ≤ b)

lemma expand_cost {l : X → ℕ} {b : ℕ} {P : Tuple X} (h : Within l b P) (w : Signed X) :
    mass l (expand P w) ≤ w.length*b := by
  induction w with
  | nil => simp [expand]
  | cons i w ih =>
    have le : mass l (replace P i) ≤ b := by
      rcases i with ⟨i,_|_⟩
      · simpa [replace] using h.1 i
      · exact h.2 i
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,expand,List.flatMap_cons,mass_append]
    exact Nat.add_le_add le ih

end DFA.Inverting

/-! Quantitative approximate invariance under short left translations.
No diameter of the group in the marked generators is required. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical Entropy
variable {X G : Type} [Fintype X] [Group G] [Fintype G]

def rate (R : ℕ) := 16*(R+1)^2
def budget (m R : ℕ) := 32*(rate R)^2*(m+1)*(R+1)

lemma budget_pos (m R : ℕ) : 0 < budget m R := by unfold budget rate; positivity

def time (X : Type) [Fintype X] (R : ℕ) : Law ℕ :=
  Law.uniform (range (budget (Fintype.card X) R))
    (nonempty_range_iff.mpr (budget_pos _ _).ne')

def sample (X : Type) [Fintype X] (R : ℕ) := (time X R).bind (walk X)

lemma sample_length {w : List X} {R : ℕ} (h : (sample X R).ok w) :
    w.length ≤ budget (Fintype.card X) R := by
  obtain ⟨n,hn,hw⟩ := h
  have lt : n < budget (Fintype.card X) R := mem_range.mp hn
  exact (walk_length hw).trans lt.le

lemma time_mul (R : ℕ) (f : ℕ → ℚ) :
    (budget (Fintype.card X) R:ℚ)*(time X R).avg f =
      ∑ n ∈ range (budget (Fintype.card X) R), f n := by
  unfold time
  simpa only [card_range] using
    Law.uniform_mul (range (budget (Fintype.card X) R))
      (nonempty_range_iff.mpr (budget_pos _ _).ne') f

lemma time_change (a : X → G) (R : ℕ) :
    32*(rate R:ℚ)^2*((Fintype.card X:ℚ)+1) *
      (time X R).avg (fun n => pot R (dist a n) - pot R (dist a (n+1))) ≤ 1 := by
  let q := budget (Fintype.card X) R
  have hq : 0 < (q:ℚ) := by exact_mod_cast budget_pos _ _
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm, time_mul, sum_range_sub' (fun n => pot R (dist a n)),mul_one]
  have b : (q:ℚ) = 32*(rate R:ℚ)^2*((Fintype.card X:ℚ)+1)*((R:ℚ)+1) := by
    simp [q,budget]
  apply le_trans _ b.ge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sub_le_self _ (pot_nonneg R _)).trans (pot_le _ _)

lemma letter_shift (a : X → G) (R : ℕ) (hc : Fintype.card G ≤ 2^R)
    (f : G → ℚ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) (x : X) :
    (rate R:ℚ) * ((sample X R).avg (fun w => f (a x * val a w)) -
      (sample X R).avg (fun w => f (val a w))) ≤ 7 := by
  have h := (time X R).mono (fun n _ => step_charge a R n hc (rate R) f hf hf' x)
  rw [Law.scale,Law.sub, Law.add,Law.scale,Law.fixed] at h
  apply h.trans
  linarith only [time_change a R]

theorem short_shift (a : X → G) (R : ℕ) (hc : Fintype.card G ≤ 2^R)
    (w : List X) (f : G → ℚ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    (rate R:ℚ) * ((sample X R).avg (fun v => f (val a w * val a v)) -
      (sample X R).avg (fun v => f (val a v))) ≤ 7*w.length := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    have h := ih (fun z => f (a x * z)) (fun z => hf _) (fun z => hf' _)
    have l := letter_shift a R hc f hf hf' x
    simp only [val_cons,mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h,l]

end
end DFA.NormalWords

/-! Finite test functions, changes of variables, the uniform law, and
a covering consequence when two laws are close to uniform. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset
variable {X Y G : Type} {A B C : ℚ}

def Near (M N : Law X) (A B : ℚ) : Prop :=
  ∀ f : X → ℚ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    A * (M.avg f - N.avg f) ≤ B

variable {M N P : Law X}

lemma Near.refl (M : Law X) (A : ℚ) : Near M M A 0 := by
  intro f _ _
  simp

lemma Near.symm (h : Near M N A B) : Near N M A B := by
  intro f lo hi
  have u := h (fun x => 1-f x) (fun x => sub_nonneg.mpr (hi x)) (fun x => sub_le_self _ (lo x))
  rw [M.sub,N.sub,M.fixed,N.fixed] at u
  linarith only [u]

lemma Near.trans (h : Near M N A B) (k : Near N P A C) : Near M P A (B+C) := by
  intro f lo hi
  linarith only [h f lo hi,k f lo hi]

lemma Near.weaken (h : Near M N A B) (le : B ≤ C) : Near M N A C :=
  fun f lo hi => (h f lo hi).trans le

lemma Near.map (h : Near M N A B) (t : X → Y) : Near (M.map t) (N.map t) A B :=
  fun f lo hi => h (fun x => f (t x)) (fun x => lo (t x)) (fun x => hi (t x))

def flat (X : Type) [Fintype X] [Nonempty X] : Law X :=
  Law.uniform univ univ_nonempty

lemma flat_mul [Fintype X] [Nonempty X] (f : X → ℚ) :
    (Fintype.card X:ℚ) * (flat X).avg f = ∑ x, f x := by
  simpa only [card_univ] using Law.uniform_mul univ univ_nonempty f

lemma flat_perm [Fintype X] [Nonempty X] (e : X ≃ X) (f : X → ℚ) :
    (flat X).avg (fun x => f (e x)) = (flat X).avg f := by
  have h : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_left_cancel₀ h
  rw [flat_mul,flat_mul,Equiv.sum_comp]

lemma flat_swap [Fintype X] [Nonempty X] (M : Law Y) (f : X → Y → ℚ) :
    (flat X).avg (fun x => M.avg (f x)) = M.avg (fun y => (flat X).avg fun x => f x y) := by
  have h : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_left_cancel₀ h
  rw [flat_mul,← M.scale]
  simp only [flat_mul]
  exact (M.sum univ f).symm

lemma flat_map [Fintype X] [Nonempty X] (e : X ≃ X)
    (h : Near M (flat X) A B) : Near (M.map e) (flat X) A B := by
  intro f lo hi
  have l := h (fun z => f (e z)) (fun z => lo (e z)) (fun z => hi (e z))
  rw [flat_perm] at l
  exact l

lemma meet [Fintype X] [Nonempty X] (m : Near M (flat X) A B)
    (n : Near N (flat X) A B) (lt : 2*B < A) : ∃ x, M.ok x ∧ N.ok x := by
  let f := fun x => bit (M.ok x)
  have lo (x) : 0 ≤ f x := bit_nonneg _
  have hi (x) : f x ≤ 1 := bit_le _
  have one : M.avg f = 1 := (M.congr (g:=fun _ => 1) fun _ h => bit_true h).trans (M.fixed _)
  obtain ⟨x,hx,h⟩ := N.pick f
  refine ⟨x,?_,hx⟩
  by_contra no
  have z : N.avg f = 0 := le_antisymm (h.trans (bit_false no).le) (N.lower fun _ _ => lo _)
  have t := m.trans n.symm f lo hi
  rw [one,z] at t
  linarith

lemma factor [Group G] [Fintype G] {U V : Law G} (m : Near U (flat G) A B)
    (n : Near V (flat G) A B) (lt : 2*B < A) (z : G) :
    ∃ x y, U.ok x ∧ V.ok y ∧ x*y=z := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft z)
  obtain ⟨x,hx,y,hy,he⟩ := meet m (flat_map e n) lt
  refine ⟨x,y,hx,hy,?_⟩
  rw [← he]
  change z * y⁻¹ * y = z
  simp

end
end DFA.Sampling

/-! A bounded signed diameter suffices for a short positive walk.
The same distance estimate will apply to ordered subgroup choices. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset NormalWords
variable {G X : Type} [Group G] {M : Law G} {A B C : ℚ} {side : Bool} {x y : G}

/-- True gives left multiplication, false gives the inverse right action. -/
def turn (side : Bool) (x : G) : G ≃ G :=
  if side then Equiv.mulLeft x else Equiv.mulRight x⁻¹

@[simp] lemma turn_one (side : Bool) (v : G) : turn side 1 v = v := by
  cases side <;> simp [turn]

lemma turn_mul (side : Bool) (x y v : G) :
    turn side (x*y) v = turn side x (turn side y v) := by
  cases side <;> simp [turn,mul_assoc]

lemma turn_average [Fintype G] (side : Bool) (v : G) (f : G → ℚ) :
    (flat G).avg (fun x => f (turn side x v)) = (flat G).avg f := by
  cases side
  · exact flat_perm ((Equiv.inv G).trans (Equiv.mulLeft v)) f
  · exact flat_perm (Equiv.mulRight v) f

def Moves (side : Bool) (M : Law G) (A B : ℚ) (x : G) : Prop :=
  Near (M.map (turn side x)) M A B

lemma moves_one (side : Bool) (M : Law G) (A : ℚ) : Moves side M A 0 1 := by
  intro f _ _
  change A*(M.avg (fun v => f (turn side 1 v)) - M.avg f) ≤ 0
  simp

lemma Moves.mul (hx : Moves side M A B x) (hy : Moves side M A C y) :
    Moves side M A (B+C) (x*y) := by
  intro f lo hi
  have l := hx f lo hi
  have r := hy (fun z => f (turn side x z)) (fun z => lo (turn side x z))
    (fun z => hi (turn side x z))
  change A*(M.avg (fun v => f (turn side (x*y) v)) - M.avg f) ≤ _
  change A*(M.avg (fun v => f (turn side x v)) - M.avg f) ≤ _ at l
  change A*(M.avg (fun v => f (turn side x (turn side y v))) -
    M.avg (fun v => f (turn side x v))) ≤ _ at r
  simp only [turn_mul]
  linarith only [l,r]

lemma Moves.inv (hx : Moves side M A B x) : Moves side M A B x⁻¹ := by
  intro f lo hi
  let e := turn side x⁻¹
  have h := Near.symm hx (fun z => f (e z)) (fun z => lo (e z)) (fun z => hi (e z))
  change A*(M.avg (fun z => f (e z)) - M.avg (fun z => f (e (turn side x z)))) ≤ B at h
  simp only [e,← turn_mul,inv_mul_cancel,turn_one] at h
  exact h

def Diameter (s : Set G) (d : ℕ) : Prop :=
  ∀ x : G, ∃ w : List G, w.prod = x ∧ w.length ≤ d ∧
    ∀ t ∈ w, t ∈ s ∨ t⁻¹ ∈ s

lemma word_moves {s : Set G} (step : ∀ x ∈ s, Moves side M A B x)
    (w : List G) (hw : ∀ t ∈ w, t ∈ s ∨ t⁻¹ ∈ s) :
    Moves side M A (B*w.length) w.prod := by
  induction w with
  | nil => simpa only [List.prod_nil,List.length_nil,Nat.cast_zero,mul_zero] using moves_one side M A
  | cons t w ih =>
    have h : Moves side M A B t := by
      rcases hw t (List.mem_cons_self) with h|h
      · exact step t h
      · simpa only [inv_inv] using (step _ h).inv
    have l := h.mul (ih fun v hv => hw _ (List.mem_cons_of_mem _ hv))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,List.prod_cons]
    exact l

lemma all_moves [Fintype G] (h : ∀ x, Moves side M A B x) : Near M (flat G) A B := by
  intro f lo hi
  have p := (flat G).upper fun x _ => Near.symm (h x) f lo hi
  change (flat G).avg (fun x =>
    A*(M.avg f - M.avg (fun v => f (turn side x v)))) ≤ B at p
  rw [Law.scale,Law.sub,Law.fixed,flat_swap M (fun x v => f (turn side x v))] at p
  simpa only [turn_average,Law.fixed] using p

lemma by_diameter [Fintype G] {s : Set G} {d : ℕ} (diam : Diameter s d)
    (positive : 0 ≤ B) (step : ∀ x ∈ s, Moves side M A B x) :
    Near M (flat G) A (B*d) := by
  apply all_moves (side:=side)
  intro x
  obtain ⟨w,rfl,len,ok⟩ := diam x
  exact Near.weaken (word_moves step w ok) (mul_le_mul_of_nonneg_left (by exact_mod_cast len) positive)

theorem positive_walk [Fintype G] [Fintype X] (a : X → G) (R d : ℕ)
    (hc : Fintype.card G ≤ 2^R) (diam : Diameter (Set.range a) d) :
    Near ((sample X R).map (val a)) (flat G) (rate R) (7*d) := by
  apply by_diameter (side:=true) diam (by norm_num)
  rintro _ ⟨x,rfl⟩ f lo hi
  have h := letter_shift a R hc f lo hi x
  exact h

end
end DFA.Sampling
