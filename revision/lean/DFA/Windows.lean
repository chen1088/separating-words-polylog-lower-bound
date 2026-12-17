import DFA.Coordinates
import DFA.Phases

/-!
# Normalizing the window, reading inputs, and recovering conjugations
-/

/-! Embed calculations on a single model into the full product.
The auxiliary coordinate system is the label of the window seen
at the observer's current phase. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset Splitting Selector
variable {I X : Type} [Fintype X] {R m b c : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}

abbrev Signal (B : Book (Pulse X R) F m) (K : Kit (F i) b) (c : ℕ) :=
  Seat B K c → F i

namespace Seat
variable {B : Book (Pulse X R) F m} {K : Kit (F i) b}

def frame (p : Seat B K c) (t : ℕ) := B.label i (p.window t)
def recover (x : Signal B K c) : Signal B K c := fun p => (p.frame 0).symm (x p)
def exposed (p : Seat B K c) (t : ℕ) (x : X) := p.y.a (p.j.val+t) x
def named (z : F i) (t : ℕ) : Signal B K c := fun p => p.frame t z

end Seat

variable (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

def slice (i : I) : Signal B (L i) c →* Task (arena B L c) where
  toFun x t y j :=
    (MonoidHom.mulSingle (fun i => Signal B (L i) c) i x t.1) ⟨t.2,y,j⟩
  map_one' := by
    funext t y j
    rw [map_one]
    rfl
  map_mul' x z := by
    funext t y j
    rw [map_mul]
    rfl

variable {B L c}

lemma slice_here (x : Signal B (L i) c) (h : Phase R c) (y : Canon B (L i) h.val)
    (j : Fin h.val) : slice B L c i x (i,h) y j=x ⟨h,y,j⟩ := by
  change Pi.mulSingle (f:=fun i => Signal B (L i) c) i x i _=_
  rw [Pi.mulSingle_eq_same]

lemma slice_away {i' : I} (ne : i≠i') (x : Signal B (L i) c) (h : Phase R c) :
    slice B L c i x (i',h)=1 := by
  funext y j
  change Pi.mulSingle (f:=fun i => Signal B (L i) c) i x i' _=_
  rw [Pi.mulSingle_eq_of_ne ne.symm]
  rfl

lemma to_grid (h : Phase R c) (j : Fin h.val) (x : Signal B (L i) c)
    (z : Canon B (L i) h.val → F i) (eq : ∀ y, x ⟨h,y,j⟩=z y) :
    slice B L c i (granted (fun p => p.isAt h j) x) =
      Physical.insertAt (arena B L c) (i,h) j z := by
  funext t
  obtain ⟨i',h'⟩ := t
  by_cases mi : i=i'
  · subst i'
    by_cases ph : h=h'
    · subst h'
      funext y k
      rw [slice_here,at_grid]
      by_cases e : j=k
      · subst k
        rw [granted,if_pos (by exact ⟨rfl,rfl⟩),at_self,eq]
      rw [granted,if_neg (by rintro ⟨_,a⟩; exact e (Fin.ext a.symm)),at_other e]
    rw [off_grid (fun p => ph (congrArg Prod.snd p))]
    funext y k
    rw [slice_here,granted,if_neg (fun p => ph p.1.symm)]
    rfl
  rw [slice_away mi,off_grid (fun p => mi (congrArg Prod.fst p))]

variable (B L c)

def origin (i : I) : Signal B (L i) c →* Task (arena B L c) :=
  (slice B L c i).comp (MonoidHom.mk' (fun (x : Signal B (L i) c) (p : Seat B (L i) c) => p.frame 0 (x p))
    (by intro x y; funext p; exact map_mul _ _ _))

lemma observe_here (i : I) (x : Signal B (L i) c) :
    origin B L c i (Seat.recover x)=slice B L c i x := by
  change slice B L c i (fun p => p.frame 0 ((p.frame 0).symm (x p))) = _
  simp only [MulEquiv.apply_symm_apply]

end
end DFA.Stream

/-! Reuse the same signed naming words at all forward offsets.
There is no circuit simulating an enlarged dictionary. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset Splitting Selector Sampling Inverting NormalWords
variable {I X : Type} [Fintype X] {R m b c : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}
  {B : Book (Pulse X R) F m} {K : Kit (F i) b}

def viewSize (R : ℕ) := 3*R+1

lemma Seat.full (p : Seat B K c) (t : ℕ) : Full (p.window t) := p.y.strong _

variable (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (c : ℕ)

def shiftWindow (t : ℕ) (fit : t≤2*R) (z : Pulse X R) :=
  raw (arena B L c) (viewSize R) (⟨t+z.1.val,by unfold viewSize; omega⟩,z.2)

lemma window_value (t : ℕ) (fit : t≤2*R) (p : Seat B (L i) c)
    (w : Signed (Pulse X R)) :
    val (signs (shiftWindow B L c t fit)) w (i,p.h) p.y p.j = val (signs (p.window t)) w := by
  rw [evaluate_signs,evaluate_signs,evaluate_signs]
  apply congrArg (fun a : Pulse X R → F i => val (signs a) w)
  funext z
  unfold atInput shiftWindow
  rw [raw_at,Seat.window,see,Nat.add_assoc]

lemma read_window (t : ℕ) (fit : t≤2*R) (i : I) (z : F i) :
    Available (arena B L c) (viewSize R) m (slice B L c i (Seat.named z t)) := by
  obtain ⟨w,len,here,away⟩ := B.name i z
  have names : val (signs (shiftWindow B L c t fit)) w=slice B L c i (Seat.named z t) := by
    funext a
    obtain ⟨i',h⟩ := a
    by_cases mi : i=i'
    · subst i'
      funext y j
      let p : Seat B (L i) c := ⟨h,y,j⟩
      rw [window_value B L c t fit p,slice_here,here _ (p.full t)]
      rfl
    rw [slice_away mi]
    funext y j
    let p : Seat B (L i') c := ⟨h,y,j⟩
    rw [window_value B L c t fit p,away i' mi _ (p.full t)]
    rfl
  rw [← names]
  exact ((signed_cost w).weaken len).mono (by
    rintro _ ⟨x,rfl⟩
    exact Set.mem_range_self (f:=raw (arena B L c) (viewSize R)) _)

lemma initial_names (i : I) (z : F i) :
    Available (arena B L c) (viewSize R) m (origin B L c i (Control.fixed _ z)) :=
  read_window B L c 0 (Nat.zero_le _) i z

end
end DFA.Stream

/-! One dictionary works on all generating windows, including
windows at arbitrary times and in independently marked groups. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset

structure Dictionary (X : Type) [Fintype X] {I : Type} (G : I → Type) [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] (R b : ℕ) where
  small : Fintype.card X ≤ 2^b
  size : ∀ i, Fintype.card (G i)≤2^b
  nonab : ∀ i, Sampling.Nonabelian (G i)
  span : R≤2^b
  Y : Type
  [alpha : Fintype Y]
  width : Upper b 100 (Fintype.card Y)
  words : Y → List (Pulse X R)
  short : ∀ y, Upper b 100 (words y).length
  orig : ∀ p, ∃ y, words y=[p]
  cover : ∀ i (a : Pulse X R → G i), Full a → Function.Surjective (expand words a)

attribute [instance] Dictionary.alpha
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b : ℕ}

theorem dictionary [∀ i, IsSimpleGroup (G i)]
    (small : Fintype.card X≤2^b) (size : ∀ i, Fintype.card (G i)≤2^b)
    (nonab : ∀ i, Sampling.Nonabelian (G i)) (cap : R≤2^b) :
    Nonempty (Dictionary X G R b) := by
  let J := Σ i, {a : Pulse X R → G i // Full a}
  have sx : Upper b 2 (Fintype.card (Pulse X R)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Upper.initial cap).mul (Upper.initial small)
  obtain ⟨w,orig,len,ctx⟩ := open_dictionary (G:=fun j : J => G j.1)
    (fun j => j.2.val) (fun j => j.2.property) sx (fun j => size j.1) (fun j => nonab j.1)
  refine ⟨⟨small,size,nonab,cap,Expanded (Pulse X R) b 2,ctx.width.mono (by decide),w,fun y => (len y).mono (by decide),
    fun p => ⟨_,orig p⟩,?_⟩⟩
  intro i a full z
  exact ctx.all ⟨i,a,full⟩ (Set.mem_univ z)

end
end DFA.Uniform

/-! Choose the first pattern as the last phase without changing
the group labels. The return at the original start point may
conjugate every output, which preserves the identity test. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable {i : I} {a : Series X (G i)} {v : G i}

def key (a : Series X (G i)) (t : ℕ) := patternOf D.words (see a R t)

lemma key_mod (tr : Travels a h v) (t : ℕ) :
    D.key a t=D.key a (t%h) := by
  have eq : see a R t=MulAut.conj (v^(t/h)) ∘ see a R (t%h) := by
    funext p
    rw [see,Function.comp_apply,see,← tr.later,add_right_comm (t%h),Nat.mod_add_div]
  exact (congrArg (patternOf D.words) eq).trans (pattern_aut _ _ _)

lemma key_iff (pos : 0<h) (tr : Travels a h v)
    (full : Strong a R) (diff : Distinct a R h) (s t : ℕ) :
    D.key a s=D.key a t ↔ s%h=t%h := by
  rw [D.key_mod tr s,D.key_mod tr t]
  constructor
  · intro eq
    obtain ⟨φ,e⟩ := pattern_eq D.orig (D.cover i _ (full _)) (D.cover i _ (full _)) eq
    exact diff _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) φ e
  exact fun e => congrArg (D.key a) e

structure Normalized (h : ℕ) (m : Guess b) where
  i : I
  leastPower : Least (G i) m
  a : Series X (G i)
  v : G i
  tr : Travels a h v
  strong : Strong a R
  exactly : ∀ s t, D.key a s=D.key a t ↔ s%h=t%h
  least : ∀ t, ¬Prior (D.key a t) (D.key a (h-1))

theorem normalize (pos : 0<h) (tr : Travels a h v)
    (full : Strong a R) (diff : Distinct a R h) :
    ∃ (m : Guess b) (y : D.Normalized h m) (j : Fin h),
      ∀ w : Tape X, observed y.a j.val w=1 → observed a 0 w=1 := by
  obtain ⟨m,hm⟩ := exists_least (D.size i)
  obtain ⟨k,hk,best⟩ := champion (D.key a) (range h) (nonempty_range_iff.mpr pos.ne')
  let s := k+1
  have le : s≤h := mem_range.mp hk
  let u := change a s (1 : MulAut (G i))
  have ks (t) : D.key u t=D.key a (s+t) :=
    (congrArg (patternOf D.words) (see_change a s 1 R t)).trans (pattern_aut _ _ _)
  have eq (s t) := D.key_iff pos tr full diff s t
  have unique (t l) : D.key u t=D.key u l ↔ t%h=l%h := by
    rw [ks,ks,eq]
    exact ⟨fun e => Nat.ModEq.add_left_cancel' s e,
      fun e => Nat.ModEq.add_left s (show t ≡ l [MOD h] from e)⟩
  have first (t) : ¬Prior (D.key u t) (D.key u (h-1)) := by
    have e : D.key a (s+(h-1))=D.key a k := by
      rw [eq,show s+(h-1)=k+h by unfold s; omega,Nat.add_mod_right]
    rw [ks,ks,e,D.key_mod tr (s+t)]
    exact best _ (mem_range.mpr (Nat.mod_lt _ pos))
  have gen (t) : Full (see u R t) := by
    rw [show u=change a s 1 from rfl,see_change]
    exact full_image (full _) _
  let y : D.Normalized h m := ⟨i,hm,u,v,tr.follow 1 s,gen,unique,first⟩
  refine ⟨m,y,⟨h-s,by unfold s; omega⟩,fun w z => ?_⟩
  change observed (change a s 1) (h-s) w = 1 at z
  have follow : change a h (1 : MulAut (G i))=change a 0 (MulAut.conj v) := by
    funext t x
    rw [change,MulAut.one_apply,Nat.add_comm,tr,change,Nat.zero_add]
  have id := congrArg (fun u => observed u 0 w) follow
  simp only [changed,Nat.add_zero,MulAut.one_apply] at id
  rw [changed,Nat.add_sub_of_le le,MulAut.one_apply,id] at z
  exact (map_eq_one_iff _ (MulAut.conj v).injective).mp z

end
end DFA.Uniform.Dictionary

/-! Recover the conjugating element from a complete dictionary
and its simultaneous conjugate. This works without a model group. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

def readFee (a b c : ℕ) := firstFee (a+3) b c (0+b)

theorem Context.read [Fact Linear.TwoClasses] (ctx : Context A r c) (s : Upper r b (Fintype.card Y))
    {y : Y → ∀ i, G i} (all : Enough (fun _ => Set.univ) y)
    (l : ∀ j, Cheap A r a (y j)) (m : ∀ j, Cheap A r a (z*y j*z⁻¹)) :
    Cheap A r (readFee a b c) z := by
  let T (j : Y) (i : I) := ∀ k, (y j*y k*(y j)⁻¹) i=(z*y k*z⁻¹) i
  have p (j : Y) : Shallow A r (a+3) (0+b) (T j) := by
    apply Shallow.every s
    intro k
    exact (((l j).conj (l k)).eqTest (m k)).mono (by omega) le_rfl
  have yes (i : I) : ∃ j, T j i := by
    obtain ⟨j,e⟩ := all i (Set.mem_univ (z i))
    change y j i = z i at e
    exact ⟨j,fun k => by simp [e]⟩
  apply ctx.first s y T p (fun j => (l j).mono (by omega)) yes
  intro j i ok
  apply Phases.faithful_conjugation (ctx.nonab i)
  ext g
  obtain ⟨k,rfl⟩ := all i (Set.mem_univ g)
  exact ok k

end
end DFA.Uniform
