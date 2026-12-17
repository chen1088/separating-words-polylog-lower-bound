import DFA.Isolation
import DFA.Averages
import DFA.Frames
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Transport between copies and replacement in a normal subgroup
-/

/-! The analogue of normal generation for a single long product.
At each designated copy of the base word we see a prefix conjugate. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical
variable {X G I : Type} [Group G]

def base (u : List X) (zs : List (List X)) : List X :=
  zs.flatMap fun z => z++u

@[simp] lemma base_nil (u : List X) : base u [] = [] := rfl
@[simp] lemma base_cons (u z : List X) (zs : List (List X)) :
    base u (z::zs) = z++u++base u zs := by simp [base]
@[simp] lemma base_append (u : List X) (r s : List (List X)) :
    base u (r++s) = base u r ++ base u s := by simp [base]

def cut (a : X → G) (u : List X) (w : G) (p : List (List X)) (z : List X) :=
  MulAut.conj (val a (base u p) * val a z) w

def captures (a : X → G) (u : List X) (w : G) (zs : List (List X)) : Subgroup G :=
  Subgroup.closure {y | ∃ p z t, zs = p ++ z :: t ∧ cut a u w p z = y}

lemma captures_le (a : X → G) (u : List X) (w : G) (zs : List (List X)) :
    captures a u w zs ≤ normal a w := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨p,z,t,_,rfl⟩
  exact member ((group a).mul_mem (word_mem _ _) (word_mem _ _))

lemma cut_mem (a : X → G) (u : List X) (w : G) (p : List (List X))
    (z : List X) (t : List (List X)) : cut a u w p z ∈ captures a u w (p++z::t) := by
  apply Subgroup.subset_closure
  exact ⟨p,z,t,rfl,rfl⟩

lemma captures_mono (a : X → G) (u : List X) (w : G) (p t : List (List X)) :
    captures a u w p ≤ captures a u w (p++t) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨r,z,b,rfl,rfl⟩
  rw [List.append_assoc,List.cons_append]
  exact cut_mem _ _ _ _ _ _

def batch (R q : ℕ) := 2*(R+1)*(q+1)
def trials (R q : ℕ) := (R+1)*batch R q

variable [Fintype X] [Fintype G]

lemma many (R q n : ℕ) (hc : Fintype.card G ≤ 2^R) (T : Finset I)
    (ht : T.card ≤ 2^q) (a : I → X → G) (u : List X) (w : I → G) :
    ∃ zs : List (List X), zs.length = n*batch R q ∧
      (∀ z ∈ zs, (sample X R).ok z) ∧
      ∀ i ∈ T, normal (a i) (w i) ≤ captures (a i) u (w i) zs ∨
        2^n ≤ size (captures (a i) u (w i) zs) := by
  induction n with
  | zero =>
    refine ⟨[],by simp,by simp,fun i _ => .inr ?_⟩
    rw [pow_zero]
    exact size_pos _
  | succ n ih =>
    obtain ⟨p,lp,hp,prev⟩ := ih
    let test := fun i r z =>
      normal (a i) (w i) ≤ captures (a i) u (w i) (p++r) ∨
        cut (a i) u (w i) (p++r) z ∉ captures (a i) u (w i) (p++r)
    have prob (i : I) (_ : i ∈ T) (r : List (List X)) :
        1/((2*(R+1):ℕ):ℚ) ≤ (sample X R).avg (fun z => bit (test i r z)) := by
      by_cases h : normal (a i) (w i) ≤ captures (a i) u (w i) (p++r)
      · apply (inverse_le_one (show 0 < 2*(R+1) by omega)).trans
        exact (sample X R).lower fun z _ => (bit_true (show test i r z from .inl h)).ge
      · simp only [test,h,false_or]
        exact escape (a i) R hc _ (w i) h _ (word_mem _ _)
    obtain ⟨s,ls,hs,hit⟩ := covers (sample X R) T test (by omega) ht prob
    refine ⟨p++s,?_,?_,?_⟩
    · rw [List.length_append,lp,ls,Nat.succ_mul n,batch]
    · intro z hz
      exact (List.mem_append.mp hz).elim (hp z) (hs z)
    intro i it
    rcases prev i it with done|large
    · exact .inl (done.trans (captures_mono _ _ _ _ _))
    obtain ⟨r,z,t,rfl,hz⟩ := hit i it
    rw [← List.append_assoc]
    have le := captures_mono (a i) u (w i) (p++r) (z::t)
    rcases hz with done|inc
    · exact .inl (done.trans le)
    right
    rw [pow_succ']
    apply le_trans _ (double le (cut_mem _ _ _ _ _ _) inc)
    exact Nat.mul_le_mul_left _ (large.trans (size_mono (captures_mono _ _ _ p r)))

theorem generation (R q : ℕ) (hc : Fintype.card G ≤ 2^R) (T : Finset I)
    (ht : T.card ≤ 2^q) (a : I → X → G) (u : List X) (w : I → G) :
    ∃ zs : List (List X), zs.length = trials R q ∧
      (∀ z ∈ zs, z.length ≤ budget (Fintype.card X) R) ∧
      ∀ i ∈ T, captures (a i) u (w i) zs = normal (a i) (w i) := by
  obtain ⟨zs,l,ok,h⟩ := many R q (R+1) hc T ht a u w
  refine ⟨zs,l,fun z hz => sample_length (ok z hz),fun i hi =>
    le_antisymm (captures_le _ _ _ _) ?_⟩
  rcases h i hi with done|large
  · exact done
  have lt := large.trans ((size_le _).trans hc)
  rw [pow_succ] at lt
  have pos : 0 < 2^R := by positivity
  omega

end
end DFA.NormalWords

/-! Syntax of the variant words and the difference at a designated cut. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical
variable {X G : Type} [Group G]

def variants (u v : List X) : List (List X) → List (List X)
  | [] => []
  | z::zs => (z++v++base u zs) :: (variants u v zs).map ((z++u) ++ ·)

def code (u v : List X) (zs : List (List X)) := base u zs :: variants u v zs

lemma count (u v : List X) (zs : List (List X)) : (variants u v zs).length = zs.length := by
  induction zs <;> simp_all [variants]

lemma coded_length (u v : List X) (zs : List (List X)) :
    (code u v zs).length = zs.length+1 := by simp [code,count]

lemma base_bound (u : List X) (zs : List (List X)) {k : ℕ} (small : ∀ z ∈ zs, z.length ≤ k) :
    (base u zs).length ≤ zs.length*(k+u.length) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [base_cons,List.length_append,List.length_append,List.length_cons,Nat.succ_mul zs.length]
    have hk := small z (by simp)
    have prev := ih fun y hy => small y (List.mem_cons_of_mem _ hy)
    omega

lemma variant_length {u v : List X} (eq : u.length = v.length)
    (zs : List (List X)) (r : List X) (hr : r ∈ variants u v zs) :
    r.length = (base u zs).length := by
  induction zs generalizing r with
  | nil => simp [variants] at hr
  | cons z zs ih =>
    rw [variants] at hr
    rcases List.mem_cons.mp hr with h|h
    · simp [h,eq]
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    simp [ih s hs]

lemma distinct_blocks {u v : List X} (ne : u ≠ v) (eq : u.length = v.length)
    (z b c : List X) : z++u++b ≠ z++v++c := by
  intro h
  simp only [List.append_assoc] at h
  exact ne (List.append_inj_left (List.append_cancel_left h) eq)

lemma code_nodup {u v : List X} (ne : u ≠ v) (eq : u.length = v.length)
    (zs : List (List X)) : (code u v zs).Nodup := by
  unfold code
  induction zs with
  | nil => simp [variants]
  | cons z zs ih =>
    obtain ⟨hprev,hnd⟩ := List.nodup_cons.mp ih
    rw [variants,base_cons]
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_cons.mp h with h|h
      · exact distinct_blocks ne eq _ _ _ h
      obtain ⟨s,hs,he⟩ := List.mem_map.mp h
      exact hprev (List.append_cancel_left he ▸ hs)
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨s,_,he⟩ := List.mem_map.mp h
      exact distinct_blocks ne eq _ _ _ he
    · exact hnd.map fun _ _ => List.append_cancel_left

lemma variant_cut (u v : List X) (p : List (List X)) (z : List X)
    (t : List (List X)) : base u p ++ z ++ v ++ base u t ∈ variants u v (p ++ z::t) := by
  induction p with
  | nil => simp [variants]
  | cons r p ih =>
    rw [List.cons_append,variants]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_,ih,by simp⟩

lemma cut_variant (u v : List X) (zs : List (List X)) (r : List X)
    (hr : r ∈ variants u v zs) :
    ∃ p z t, zs = p ++ z::t ∧ base u p ++ z ++ v ++ base u t = r := by
  induction zs generalizing r with
  | nil => simp [variants] at hr
  | cons z zs ih =>
    rw [variants] at hr
    rcases List.mem_cons.mp hr with h|h
    · exact ⟨[],z,zs,rfl,by simp [h]⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,y,t,rfl,rfl⟩ := ih s hs
    exact ⟨z::p,y,t,rfl,by simp⟩

lemma cut_eq (a : X → G) (u v : List X) (p : List (List X)) (z : List X)
    (t : List (List X)) :
    val a (base u p ++ z ++ v ++ base u t) * (val a (base u (p++ z::t)))⁻¹ =
    cut a u (val a v * (val a u)⁻¹) p z := by
  simp only [base_append,base_cons,val_append,cut,MulAut.conj_apply,mul_inv_rev]
  simp only [mul_assoc,mul_inv_cancel_left]

end
end DFA.NormalWords

/-! The group of differences on a marked alphabet. It is normalized by
the whole group, and contains the differences of equal-length words. -/
namespace DFA.NormalWords
noncomputable section
open Classical
variable {X Y G : Type} [Group G]

def differences (a : X → G) (x : X) : Subgroup G :=
  Subgroup.closure {g | ∃ y, g ∈ orbit a (a y * (a x)⁻¹)}

lemma normal_in_diff (a : X → G) (x y : X) :
    normal a (a y * (a x)⁻¹) ≤ differences a x := by
  apply normal_le.mpr
  intro z hz
  apply Subgroup.subset_closure
  exact ⟨y,z,hz,rfl⟩

lemma diff_letter (a : X → G) (x y : X) : a y * (a x)⁻¹ ∈ differences a x :=
  normal_in_diff a x y (self_mem _ _)

lemma diff_min {a : X → G} {x : X} {U : Subgroup G}
    (hn : group a ≤ U.normalizer) (hd : ∀ y, a y * (a x)⁻¹ ∈ U) :
    differences a x ≤ U := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨y,hg⟩
  exact contained hn (hd y) (Subgroup.subset_closure hg)

lemma diff_group (a : X → G) (x : X) : differences a x ≤ group a := by
  apply diff_min Subgroup.le_normalizer
  exact fun y => (group a).mul_mem (letter_mem _ y) ((group a).inv_mem (letter_mem _ x))

lemma group_words (a : X → G) (words : Y → List X) :
    group (val a ∘ words) ≤ group a := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨y,rfl⟩
  exact word_mem _ _

lemma identical {a : X → G} {x : X} (h : differences a x = ⊥) (y : X) :
    a y = a x := by
  have l := diff_letter a x y
  rw [h,Subgroup.mem_bot] at l
  exact mul_inv_eq_one.mp l

variable [Fintype G]

lemma diff_normal (a : X → G) (x : X) : group a ≤ (differences a x).normalizer := by
  intro z hz
  apply forwards
  have incl : differences a x ≤ (differences a x).comap (MulAut.conj z).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,t,ht,rfl⟩
    change MulAut.conj z (MulAut.conj t (a y * (a x)⁻¹)) ∈ differences a x
    rw [← MulAut.mul_apply,← map_mul]
    exact normal_in_diff _ _ _ (member ((group a).mul_mem hz ht))
  exact fun _ hg => incl hg

lemma diff_words (a : X → G) (x : X) (u v : List X) (eq : u.length = v.length) :
    val a v * (val a u)⁻¹ ∈ differences a x := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp; exact (differences a x).one_mem
    | cons _ _ => simp at eq
  | cons i u ih =>
    cases v with
    | nil => simp at eq
    | cons j v =>
      have mem := ih v (Nat.succ.inj eq)
      have hj := diff_normal a x (letter_mem _ j)
      have act := (Subgroup.mem_normalizer_iff.mp hj _).mp mem
      have last := (differences a x).mul_mem (diff_letter a x j)
          ((differences a x).inv_mem (diff_letter a x i))
      have step := (differences a x).mul_mem act last
      simpa only [val_cons,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using step

lemma diff_shrinks (a : X → G) (x : X) (words : Y → List X) (y : Y)
    (equal : ∀ j, (words j).length = (words y).length) :
    differences (val a ∘ words) y ≤ differences a x :=
  diff_min ((group_words a words).trans (diff_normal a x)) fun j =>
    diff_words a x _ _ (equal j).symm

end
end DFA.NormalWords

/-! A single replacement of the alphabet, simultaneous over all old
assignments. This is the normal-closure substitution of the paper. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical
variable {I X Y G : Type} [Group G]

lemma list_alphabet {B : List X} {C : List (List X)} {n : ℕ} (len : C.length = n)
    (sep : (B::C).Nodup) :
    ∃ letters : Fin (n+1) → List X, letters 0 = B ∧ Function.Injective letters ∧
      (∀ r, (∃ i, letters i = r) ↔ r ∈ B::C) := by
  subst n
  let A : Fin (C.length+1) → List X := (B::C).get
  exact ⟨A,rfl,fun _ _ => sep.get_inj_iff.mp,fun r =>
    (List.mem_iff_get (l:=B::C) (a:=r)).symm⟩

variable [Fintype G]

lemma replacement_eq (a : X → G) (u v : List X) (zs : List (List X))
    (words : Y → List X) (y : Y) (fst : words y = base u zs)
    (all : ∀ r, (∃ j, words j = r) ↔ r ∈ code u v zs)
    (full : captures a u (val a v * (val a u)⁻¹) zs = normal a (val a v * (val a u)⁻¹)) :
    differences (val a ∘ words) y = normal a (val a v * (val a u)⁻¹) := by
  apply le_antisymm
  · apply diff_min ((group_words a words).trans (normalizes a _))
    intro j
    change val a (words j) * (val a (words y))⁻¹ ∈ _
    rw [fst]
    rcases List.mem_cons.mp ((all (words j)).mp ⟨j,rfl⟩) with he|he
    · rw [he,mul_inv_cancel]
      exact (normal _ _).one_mem
    obtain ⟨p,z,t,hz,hr⟩ := cut_variant u v zs (words j) he
    rw [hz,← hr,cut_eq]
    exact member ((group a).mul_mem (word_mem _ _) (word_mem _ _))
  · rw [← full]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p,z,t,hz,rfl⟩
    obtain ⟨j,hj⟩ := (all (base u p ++ z ++ v ++ base u t)).mpr
      (List.mem_cons_of_mem _ (hz.symm ▸ variant_cut u v p z t))
    have h := diff_letter (val a ∘ words) y j
    simp only [Function.comp_apply,hj,fst,hz,cut_eq] at h
    exact h

/-- No assumptions of simplicity, transitivity or bounded diameter.
The new alphabet size depends only on the two cardinality bounds.
The word length budget is polynomial in those bounds' exponents,
the number of old letters and the old comparison length. -/
theorem normal_replacement [Fintype X] (R q : ℕ) (hc : Fintype.card G ≤ 2^R)
    (T : Finset I) (ht : T.card ≤ 2^q) (a : I → X → G) (x : X) (u v : List X)
    (ne : u ≠ v) (eq : u.length = v.length) :
    ∃ letters : Fin (trials R q+1) → List X, Function.Injective letters ∧
      (∀ j, (letters j).length = (letters 0).length) ∧
      (letters 0).length ≤ trials R q * (budget (Fintype.card X) R + u.length) ∧
      ∀ i ∈ T, let H := differences (val (a i) ∘ letters) 0
               H = normal (a i) (val (a i) v * (val (a i) u)⁻¹) ∧
               group (a i) ≤ H.normalizer ∧ H ≤ differences (a i) x := by
  obtain ⟨zs,l,short,hit⟩ := generation R q hc T ht a u
    (fun i => val (a i) v * (val (a i) u)⁻¹)
  obtain ⟨letters,fst,inj,mem⟩ := list_alphabet ((count u v zs).trans l)
    (code_nodup ne eq zs)
  have same (j) : (letters j).length = (letters 0).length := by
    rw [fst]
    rcases List.mem_cons.mp ((mem (letters j)).mp ⟨j,rfl⟩) with h|h
    · rw [h]
    · exact variant_length eq zs _ h
  refine ⟨letters,inj,same,?_,?_⟩
  · rw [fst]
    simpa only [l] using base_bound u zs short
  · intro i hi
    have h := replacement_eq (a i) u v zs letters 0 fst mem (hit i hi)
    exact ⟨h,by rw [h]; exact normalizes _ _,diff_shrinks _ _ _ _ same⟩

end
end DFA.NormalWords

/-! Projecting a normal replacement to all target groups.
An individual kernel need not be invariant under the current generators. -/
namespace DFA.NormalWords
noncomputable section
open Classical
variable {I X G S : Type} [Group G] [Group S]

/-- The difference vanishes under every epimorphism to S. -/
def Invisible (H : Subgroup G) (w : G) (S : Type) [Group S] : Prop :=
  ∀ π : H →* S, Function.Surjective π → ∀ hw : w ∈ H, π ⟨w,hw⟩ = 1

/-- U is contained in the common kernel of the epimorphisms from H. -/
def Kills (H U : Subgroup G) (S : Type) [Group S] : Prop :=
  ∀ π : H →* S, Function.Surjective π → U ≤ π.ker.map H.subtype

theorem invisible_conjugates {a : X → G} {w : G} {H : Subgroup G}
    (inv : group a ≤ H.normalizer) (hw : w ∈ H) (h : Invisible H w S) :
    Kills H (normal a w) S := by
  intro π onto
  apply normal_le.mpr
  intro z hz
  let e := H.normalizerMonoidHom ⟨z,inv hz⟩
  have kill := h (π.comp e.toMonoidHom) (onto.comp e.surjective) hw
  exact Subgroup.mem_map.mpr ⟨e ⟨w,hw⟩, MonoidHom.mem_ker.mpr kill, rfl⟩

theorem Kills.on_element {H U : Subgroup G} (k : Kills H U S)
    (π : H →* S) (onto : Function.Surjective π) (g : H) (hg : (g:G) ∈ U) :
    π g = 1 := by
  obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp (k π onto hg)
  have eg : x = g := Subtype.ext he
  exact eg ▸ MonoidHom.mem_ker.mp hx

variable [Fintype G]

/-- The alphabet works simultaneously for *all* target groups on which
the input comparison succeeds. There is no bound on their number. -/
theorem quotient_replacement [Fintype X] (R q : ℕ) (hc : Fintype.card G ≤ 2^R)
    (T : Finset I) (ht : T.card ≤ 2^q) (a : I → X → G) (x : X) (u v : List X)
    (ne : u ≠ v) (eq : u.length = v.length) :
    ∃ letters : Fin (trials R q+1) → List X, Function.Injective letters ∧
      (∀ j, (letters j).length = (letters 0).length) ∧
      (letters 0).length ≤ trials R q * (budget (Fintype.card X) R + u.length) ∧
      ∀ i ∈ T, let H := differences (a i) x
               let U := differences (val (a i) ∘ letters) 0
               U ≤ H ∧ H ≤ U.normalizer ∧
               ∀ (F : Type) [Group F],
                 Invisible H (val (a i) v * (val (a i) u)⁻¹) F → Kills H U F := by
  obtain ⟨letters,inj,same,l,h⟩ := normal_replacement R q hc T ht a x u v ne eq
  refine ⟨letters,inj,same,l,?_⟩
  intro i hi
  obtain ⟨key,stable,small⟩ := h i hi
  refine ⟨small,(diff_group _ _).trans stable,?_⟩
  intro F f hf
  rw [key]
  exact invisible_conjugates (diff_normal _ _) (diff_words _ _ u v eq) hf

end
end DFA.NormalWords
