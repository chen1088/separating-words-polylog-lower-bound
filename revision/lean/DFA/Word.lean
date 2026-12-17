import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Binary words, finite tables, and paths
-/

/-!
A twofold increase in a separated set when passing back across one
replacement. This argument needs no probability and no finite graph library.
-/
namespace DFA
open Relation

variable {E I : Type} {g s : E → E → Prop} {x y z : E}

abbrev Path (g : E → E → Prop) := ReflTransGen g
def One (g : E → E → Prop) (x y : E) := x = y ∨ g x y
def Two (g : E → E → Prop) (x y : E) := ∃ a, One g x a ∧ One g a y
def Three (g : E → E → Prop) (x y : E) := ∃ a, Two g x a ∧ One g a y
def Incoming (s : E → E → Prop) (x : E) := ∃ y, s y x

lemma One.refl (g : E → E → Prop) (x : E) : One g x x := Or.inl rfl

lemma One.path (h : One g x y) : Path g x y := by
  rcases h with eq | edge
  · subst y
    exact .refl
  · exact .single edge

lemma One.two (h : One g x y) : Two g x y := ⟨x, .refl _ _, h⟩

lemma Two.path (h : Two g x y) : Path g x y := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact h₁.path.trans h₂.path

lemma Two.three (h : Two g x y) : Three g x y := ⟨y, h, .refl _ _⟩

lemma path_second (h : Path g x y) :
    One g x y ∨ ∃ z, Two g x z ∧ ¬ One g x z ∧ Path g z y := by
  induction h with
  | refl => exact .inl (.refl _ _)
  | @tail p q _ e ih =>
    rcases ih with hp | ⟨v,hv,nv,ev⟩
    · by_cases hq : One g x q
      · exact .inl hq
      · exact .inr ⟨q,⟨p,hp,.inr e⟩,hq,.refl⟩
    · exact .inr ⟨v,hv,nv,ev.tail e⟩

/-- The indexed vertices are in one component and no distinct pair
    is adjacent in both directions. -/
structure Separated (g : E → E → Prop) (p : I → E) : Prop where
  linked : ∀ i j, Path g (p i) (p j)
  apart : ∀ i j, One g (p i) (p j) → One g (p j) (p i) → i = j

lemma Separated.injective {p : I → E} (h : Separated g p) : Function.Injective p := by
  intro i j eq
  exact h.apart _ _ (.inl eq) (.inl eq.symm)

/-- A position u inside the old product, shared by all the states
    on one table. The new graph s uses words of the old graph g. -/
structure Bridge (g s : E → E → Prop) (u : E → E) : Prop where
  expand : ∀ x y, s x y → Path g x y
  enter : ∀ x, Path g x (u x)
  leave : ∀ x, Incoming s x → Path g (u x) x
  edge : ∀ x y z, Incoming s x → Incoming s y →
    Three g (u x) z → Three g (u y) z → s x y

lemma Bridge.path {u : E → E} (b : Bridge g s u) (h : Path s x y) :
    Path g x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (b.expand _ _ e)

/-- If there are at least two separated vertices in a new component,
    every vertex gives two separated vertices in a single old component. -/
theorem double_separated {u : E → E} {p : I → E} (b : Bridge g s u)
    (h : Separated s p) (other : ∀ i : I, ∃ j, i ≠ j) :
    ∃ q : I × Bool → E, Separated g q := by
  classical
  have incoming (i : I) : Incoming s (p i) := by
    obtain ⟨j,ne⟩ := other i
    rcases (h.linked j i).cases_tail with e | ⟨a,_,e⟩
    · exact (ne (h.injective e)).elim
    · exact ⟨a,e⟩
  let v := fun i => u (p i)
  have conn (i j : I) : Path g (v i) (v j) :=
    ((b.leave _ (incoming i)).trans (b.path (h.linked i j))).trans (b.enter _)
  have common (i j : I) (z : E) (a : Three g (v i) z) (c : Three g (v j) z) :
      i = j :=
    h.apart _ _ (.inr (b.edge _ _ _ (incoming i) (incoming j) a c))
      (.inr (b.edge _ _ _ (incoming j) (incoming i) c a))
  have next (i : I) : ∃ z, Two g (v i) z ∧ ¬ One g (v i) z ∧ Path g z (v i) := by
    obtain ⟨j,ne⟩ := other i
    rcases path_second (conn i j) with a | ⟨z,hz,nz,ez⟩
    · exact (ne (common i j (v j) a.two.three (One.refl _ _).two.three)).elim
    · exact ⟨z,hz,nz,ez.trans (conn j i)⟩
  let w := fun i => Classical.choose (next i)
  have hw (i : I) : Two g (v i) (w i) ∧ ¬ One g (v i) (w i) ∧ Path g (w i) (v i) :=
    Classical.choose_spec (next i)
  let q : I × Bool → E := fun (i,t) => if t then w i else v i
  have qin (i : I) (t : Bool) : Two g (v i) (q (i,t)) := by
    cases t
    · exact (One.refl _ _).two
    · exact (hw i).1
  have qout (i : I) (t : Bool) : Path g (q (i,t)) (v i) := by
    cases t
    · exact .refl
    · exact (hw i).2.2
  refine ⟨q, ?_, ?_⟩
  · rintro ⟨i,t⟩ ⟨j,r⟩
    exact ((qout i t).trans (conn i j)).trans (qin j r).path
  · rintro ⟨i,t⟩ ⟨j,r⟩ a c
    have he : i = j := common _ _ _ ⟨_,qin i t,a⟩ (qin j r).three
    subst j
    cases t <;> cases r
    · rfl
    · exact ((hw i).2.1 a).elim
    · exact ((hw i).2.1 c).elim
    · rfl

end DFA

/-! Reading order, words built from an alphabet, and the insertion construction. -/
namespace DFA

abbrev Word := List Bool
abbrev Table (E : Type) := Bool → E → E
variable {E : Type}

def run (t : Table E) (x : E) : Word → E
  | [] => x
  | a :: w => run t (t a x) w

@[simp] lemma run_nil (t : Table E) (x : E) : run t x [] = x := rfl

@[simp] lemma run_cons (t : Table E) (x : E) (a : Bool) (w : Word) :
    run t x (a :: w) = run t (t a x) w := rfl

@[simp] lemma run_append (t : Table E) (x : E) (u w : Word) :
    run t x (u ++ w) = run t (run t x u) w := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (t a x)

def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => copies w n ++ w

lemma copies_add (w : Word) (m n : ℕ) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change copies w (m+n) ++ w = copies w m ++ (copies w n ++ w)
    rw [ih, List.append_assoc]

@[simp] lemma copies_length (w : Word) (n : ℕ) :
    (copies w n).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul]

@[simp] lemma run_copies (t : Table E) (x : E) (w : Word) (n : ℕ) :
    run t x (copies w n) = (fun z => run t z w)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, run_append, ih, Function.iterate_succ_apply']

def Moves (t : Table E) (A : Word → Prop) (x y : E) :=
  ∃ w, A w ∧ run t x w = y

inductive Built (A : Word → Prop) : Word → Prop
  | nil : Built A []
  | letter {u : Word} : A u → Built A u
  | cat {u v : Word} : Built A u → Built A v → Built A (u ++ v)

def Marks (A : Word → Prop) (R : Word) : Prop := A R ∧ ∀ b, A (b :: R)

variable {A B : Word → Prop} {u v : Word}

lemma Built.path (h : Built A u) (t : Table E) (x : E) :
    Path (Moves t A) x (run t x u) := by
  induction h generalizing x with
  | nil => exact .refl
  | letter h => exact .single ⟨_,h,rfl⟩
  | cat _ _ h₁ h₂ =>
    rw [run_append]
    exact (h₁ x).trans (h₂ _)

lemma Built.flatten {V : List Word} (h : ∀ w ∈ V, Built A w) :
    Built A V.flatten := by
  induction V with
  | nil => exact .nil
  | cons a V ih =>
    exact .cat (h a (.head _)) (ih fun w hw => h w (.tail _ hw))

lemma Built.repeat (h : Built A u) (k : ℕ) : Built A (copies u k) := by
  induction k with
  | zero => exact .nil
  | succ n ih => exact .cat ih h

lemma flatten_length_le {V : List Word} {L : ℕ} (h : ∀ w ∈ V, w.length ≤ L) :
    V.flatten.length ≤ V.length * L := by
  induction V with
  | nil => simp
  | cons a V ih =>
    have h₁ := h a (.head _)
    have h₂ := ih fun w hw => h w (.tail _ hw)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- A finite pigeonhole assumption, independent of the choice of action. -/
def Repeats (E : Type) (k : ℕ) :=
  ∀ f : ℕ → E, ∃ i j, i < j ∧ j ≤ k ∧ f i = f j

/-- Any point reached after k repetitions has a return in the next k
    positive exponents. The exponent is written b+1 for the final copy
    of the original product split at the insertion point. -/
lemma Repeats.return {k : ℕ} (h : Repeats E k) (f : E → E) (x : E) :
    ∃ b, k ≤ b ∧ b < 2*k ∧ f^[b+1] (f^[k] x) = f^[k] x := by
  obtain ⟨i,j,ij,jk,eq⟩ := h (fun n => f^[n] x)
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have dk : d ≤ k := by dsimp [d]; omega
  have hi : f^[d] (f^[i] x) = f^[i] x := by
    rw [← Function.iterate_add_apply, show d+i=j by dsimp [d]; omega]
    exact eq.symm
  have hc : f^[d] (f^[k] x) = f^[k] x := by
    rw [← Function.iterate_add_apply,
        show d+k=(k-i)+(d+i) by omega, Function.iterate_add_apply, Function.iterate_add_apply,
        hi, ← Function.iterate_add_apply, show k-i+i=k by omega]
  have rem := Nat.mod_lt k hd
  have add := Nat.div_add_mod k d
  let b := d*(k/d+1)-1
  have hmul : d*(k/d+1)=d*(k/d)+d := Nat.mul_succ _ _
  refine ⟨b,by dsimp [b]; omega,by dsimp [b]; omega,?_⟩
  rw [show b+1=d*(k/d+1) by dsimp [b]; omega, Function.iterate_mul]
  exact Function.iterate_fixed hc _

/-- The algebraic requirements of the larger alphabet. The list V
    and all its insertion positions are independent of the input table. -/
structure Inserts (A B : Word → Prop) (V : List Word) (k : ℕ) : Prop where
  old : ∀ w ∈ V, Built A w
  expand : ∀ w, B w → Built A w
  tail : ∀ w, B w → ∃ z, w = z ++ copies V.flatten k
  variants : ∀ L R : List Word, V = L ++ R → ∀ v ∈ V, ∀ b, k ≤ b → b < 2*k →
    B (L.flatten ++ v ++ R.flatten ++ copies V.flatten b)

/-- The requirements produced by the geometric walk on one table. -/
structure LocalList (t : Table E) (A : Word → Prop) (V : List Word)
    (H : E → Prop) : Prop where
  enters : ∃ w ∈ V, ∀ x, H (run t x w)
  localMove : ∀ x y z, H x → H y → Three (Moves t A) x z → Three (Moves t A) y z →
    ∃ w ∈ V, run t x w = y

theorem insert_bridge {V : List Word} {k : ℕ} {H : E → Prop} {t : Table E}
    (ph : Repeats E k) (al : Inserts A B V k) (good : LocalList t A V H) :
    ∃ u, Bridge (Moves t A) (Moves t B) u := by
  obtain ⟨w,hw,hH⟩ := good.enters
  obtain ⟨l,r,e⟩ := List.append_of_mem hw
  let L := l ++ [w]
  have split : V = L ++ r := by simp [e,L]
  have prod : V.flatten = L.flatten ++ r.flatten := by rw [split,List.flatten_append]
  have hL := Built.flatten (A := A) (V := L) (fun z hz =>
    al.old z (by rw [split]; exact List.mem_append_left _ hz))
  have hr := Built.flatten (A := A) (V := r) (fun z hz =>
    al.old z (by rw [split]; exact List.mem_append_right _ hz))
  have hF := Built.flatten al.old
  let u := fun x => run t x L.flatten
  have enter (x : E) : H (u x) := by
    simp only [u,L,List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,run_append]
    exact hH _
  have ret (y : E) (hy : Incoming (Moves t B) y) :
      ∃ b, k ≤ b ∧ b < 2*k ∧ run t (run t (u y) r.flatten) (copies V.flatten b) = y := by
    obtain ⟨x,v,hv,rfl⟩ := hy
    obtain ⟨z,rfl⟩ := al.tail _ hv
    let f := fun a => run t a V.flatten
    obtain ⟨b,lo,hi,pr⟩ := ph.return f (run t x z)
    refine ⟨b, lo, hi, ?_⟩
    have step (q : E) : run t (u q) r.flatten = f q := by
      dsimp [u,f]
      rw [← run_append,← prod]
    rw [step,run_copies,run_append,run_copies]
    rw [Function.iterate_succ_apply] at pr
    exact pr
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨v,hv,rfl⟩
    exact (al.expand v hv).path t x
  · exact fun x => hL.path t x
  · intro x hx
    obtain ⟨b,_,_,eb⟩ := ret x hx
    exact ((hr.path t (u x)).trans ((hF.repeat b).path t _)).trans
      (by rw [eb])
  · intro x y z _ hy hxz hyz
    obtain ⟨v,hv,hxy⟩ := good.localMove _ _ _ (enter x) (enter y) hxz hyz
    obtain ⟨b,lo,hi,pr⟩ := ret y hy
    refine ⟨_, al.variants L r split v hv b lo hi, ?_⟩
    simp only [run_append]
    change run t (run t (run t (u x) v) r.flatten) (copies V.flatten b) = y
    rw [hxy]
    exact pr

end DFA

/-! Counting separated vertices and the exact cost of one substitution. -/
namespace DFA
open Finset
open scoped Finset
variable {E : Type} {g s : E → E → Prop} {k n : ℕ}

def Width (g : E → E → Prop) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → E), Separated g p → Fintype.card I ≤ n

def Complete (g : E → E → Prop) : Prop :=
  ∀ x y, Path g x y → Path g y x → One g x y

lemma repeats_of_card [Fintype E] (h : Fintype.card E ≤ k) : Repeats E k := by
  intro f
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k+1) => f i.val) (by simpa using Nat.lt_succ_of_le h)
  have diff : i.val ≠ j.val := fun he => ne (Fin.ext he)
  rcases lt_or_gt_of_ne diff with hi|hj
  · exact ⟨i.val,j.val,hi,Nat.le_of_lt_succ j.isLt,eq⟩
  · exact ⟨j.val,i.val,hj,Nat.le_of_lt_succ i.isLt,eq.symm⟩

lemma initial_width [Fintype E] (h : Fintype.card E ≤ k) (g : E → E → Prop) :
    Width g k := by
  intro I fI p hp
  exact (Fintype.card_le_of_injective _ hp.injective).trans h

lemma Width.half (h : Width g (2*n)) (hn : 0 < n) {u : E → E} (b : Bridge g s u) :
    Width s n := by
  intro I fI p hp
  by_contra bad
  have size : 1 < Fintype.card I := by omega
  have other : ∀ i : I, ∃ j, i ≠ j := by
    intro i
    by_contra hi
    have eq (a : I) : i = a := by
      by_contra ha
      exact hi ⟨a,ha⟩
    have h1 := Fintype.card_le_of_injective (fun _ : I => (0 : Fin 1))
      (fun j j' _ => (eq j).symm.trans (eq j'))
    simp at h1
    omega
  obtain ⟨q,hq⟩ := double_separated b hp other
  have big := h _ q hq
  rw [Fintype.card_prod,Fintype.card_bool] at big
  omega

lemma Width.complete (h : Width g 1) : Complete g := by
  intro x y hxy hyx
  by_contra bad
  let p := fun b : Bool => if b then y else x
  have hp : Separated g p := by
    constructor
    · intro i j
      cases i <;> cases j
      · exact .refl
      · exact hxy
      · exact hyx
      · exact .refl
    · intro i j a c
      cases i <;> cases j
      · rfl
      · exact (bad a).elim
      · exact (bad c).elim
      · rfl
  have bound := h _ p hp
  simp at bound

abbrev acts (A : Finset Word) : Word → Prop := fun w => w ∈ A
abbrev Graph (t : Table E) (A : Finset Word) := Moves t (acts A)

def Short (A : Finset Word) (L : ℕ) : Prop := ∀ w ∈ A, w.length ≤ L

def cut (V : List Word) (i : ℕ) (w : Word) (b : ℕ) : Word :=
  (V.take i).flatten ++ w ++ (V.drop i).flatten ++ copies V.flatten b

def extension (R : Word) (V : List Word) (k : ℕ) := R ++ copies V.flatten k

def marks (R : Word) : Finset Word := {R,false::R,true::R}

def replace (R : Word) (V : List Word) (k : ℕ) : Finset Word :=
  marks (extension R V k) ∪
   (((range (V.length+1) ×ˢ V.toFinset) ×ˢ range k).image
     fun z => cut V z.1.1 z.1.2 (k+z.2))

lemma mem_marks {R w : Word} :
    w ∈ marks R ↔ w=R ∨ ∃ b, w=b::R := by
  simp [marks,Bool.exists_bool]

lemma has_marks (R : Word) : Marks (acts (marks R)) R :=
  ⟨mem_marks.mpr (.inl rfl), fun b => mem_marks.mpr (.inr ⟨b,rfl⟩)⟩

lemma card_marks (R : Word) : (marks R).card ≤ 3 := by
  unfold marks
  apply le_trans (card_insert_le _ _)
  have h := card_insert_le (false::R) ({true::R} : Finset Word)
  rw [card_singleton] at h
  omega

lemma marks_replace (R : Word) (V : List Word) (k : ℕ) :
    Marks (acts (replace R V k)) (extension R V k) := by
  have h := has_marks (extension R V k)
  exact ⟨mem_union.mpr (.inl h.1),fun b => mem_union.mpr (.inl (h.2 b))⟩

lemma replace_card (R : Word) (V : List Word) (k : ℕ) :
    (replace R V k).card ≤ 3+(V.length+1)*V.length*k := by
  unfold replace
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add (card_marks _)
  apply le_trans card_image_le
  rw [card_product,card_product,card_range,card_range]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (List.toFinset_card_le _))

lemma split_cut (V : List Word) (i : ℕ) :
    (V.take i).flatten.length + (V.drop i).flatten.length = V.flatten.length := by
  rw [← List.length_append,← List.flatten_append,List.take_append_drop]

lemma marks_split {V : List Word} {R w : Word} (hm : w ∈ marks (extension R V k)) :
    ∃ z ∈ marks R, w=z++copies V.flatten k := by
  rcases mem_marks.mp hm with h|⟨b,h⟩
  · exact ⟨R,(has_marks R).1,h⟩
  · exact ⟨b::R,(has_marks R).2 b,h⟩

lemma replace_cases {V : List Word} {R w : Word} (h : w ∈ replace R V k) :
    (∃ z ∈ marks R, w=z++copies V.flatten k) ∨
    ∃ i v b, v ∈ V ∧ k ≤ b ∧ b < 2*k ∧ w = cut V i v b := by
  rcases mem_union.mp h with hm|hc
  · exact .inl (marks_split hm)
  obtain ⟨⟨⟨i,v⟩,j⟩,ht,rfl⟩ := mem_image.mp hc
  simp only [mem_product,mem_range,List.mem_toFinset] at ht
  exact .inr ⟨i,v,k+j,ht.1.2,by omega,by omega,rfl⟩

lemma Marks.contains {A : Finset Word} {R : Word} (ha : Marks (acts A) R) :
    marks R ⊆ A := by
  intro w hw
  rcases mem_marks.mp hw with rfl|⟨b,rfl⟩
  · exact ha.1
  · exact ha.2 b

lemma replace_short {A : Finset Word} {R : Word} {V : List Word} {L M : ℕ}
    (ha : Marks (acts A) R) (hL : Short A L) (hM : ∀ v ∈ V, v.length ≤ M) (k : ℕ) :
    Short (replace R V k) (L + (2*k+1)*(V.length*M) + M) := by
  have len := flatten_length_le hM
  intro w hw
  rcases replace_cases hw with ⟨z,hz,rfl⟩|⟨i,v,b,hv,_,hb,rfl⟩
  · rw [List.length_append,copies_length]
    have zlen := hL z (ha.contains hz)
    have h := Nat.mul_le_mul (show k ≤ 2*k+1 by omega) len
    omega
  · have vlen := hM v hv
    simp only [cut,List.length_append,copies_length]
    have e := split_cut V i
    have h := Nat.mul_le_mul (show b+1 ≤ 2*k+1 by omega) len
    rw [Nat.succ_mul] at h
    omega

lemma replace_inserts {A : Finset Word} {R : Word} {V : List Word}
    (ha : Marks (acts A) R) (hv : ∀ v ∈ V, Built (acts A) v) (k : ℕ) :
    Inserts (acts A) (acts (replace R V k)) V k := by
  have f := Built.flatten hv
  refine ⟨hv,?_,?_,?_⟩
  · intro w hw
    rcases replace_cases hw with ⟨z,hz,rfl⟩|⟨i,v,b,h,_,_,rfl⟩
    · exact .cat (.letter (ha.contains hz)) (f.repeat k)
    · exact .cat (.cat (.cat (.flatten (fun a h' => hv a (List.mem_of_mem_take h')))
          (hv v h)) (.flatten (fun a h' => hv a (List.mem_of_mem_drop h')))) (f.repeat b)
  · intro w hw
    rcases replace_cases hw with ⟨z,_,e⟩|⟨i,v,b,_,lo,_,rfl⟩
    · exact ⟨z,e⟩
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lo
      refine ⟨(V.take i).flatten ++ v ++ (V.drop i).flatten ++ copies V.flatten n, ?_⟩
      rw [cut,Nat.add_comm k n,copies_add]
      simp only [List.append_assoc]
  · intro l r split v h b lo hi
    apply mem_union.mpr
    right
    refine mem_image.mpr ⟨((l.length,v), b-k),?_,?_⟩
    · simp only [mem_product,mem_range,List.mem_toFinset]
      have sz : V.length = l.length+r.length := by rw [split, List.length_append]
      exact ⟨⟨by omega,h⟩,by omega⟩
    · simp only [cut,Nat.add_sub_of_le lo,split,List.take_left,List.drop_left]

end DFA
