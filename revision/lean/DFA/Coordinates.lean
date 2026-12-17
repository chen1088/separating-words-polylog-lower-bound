import DFA.OpenDictionary
import DFA.Signatures

/-!
# Detecting a period and choosing its origin
-/

/-! A multiplication diagram of an exhaustive word list
distinguishes marked alphabets modulo automorphisms. Entries
of the list may repeat. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical
variable {G X Y : Type} [Group G] {u v : Y → G} {D : Y → List X}

abbrev Triple (Y : Type) := Y × Y × Y
def diagram (u : Y → G) (e : Triple Y) := u e.1*u e.2.1=u e.2.2

lemma diagram_eq (hu : Function.Surjective u) (eq : diagram u=diagram v)
    {j k : Y} (same : u j=u k) : v j=v k := by
  obtain ⟨x,hx⟩ := hu 1
  have a : diagram u (x,j,j) := by simp [diagram,hx]
  have b : diagram u (x,k,j) := by simp [diagram,hx,same]
  rw [eq] at a b
  exact mul_left_cancel (a.trans b.symm)

theorem diagram_iso (hu : Function.Surjective u) (hv : Function.Surjective v)
    (eq : diagram u=diagram v) : ∃ φ : MulAut G, φ ∘ u=v := by
  have all := hu
  choose p h using all
  let f := fun g => v (p g)
  have e (i : Y) : f (u i) = v i := diagram_eq hu eq (h (u i))
  have inj : Function.Injective f := by
    intro g l same
    exact (h g).symm.trans ((diagram_eq hv eq.symm same).trans (h l))
  have sur : Function.Surjective f := by
    intro g
    obtain ⟨j,rfl⟩ := hv g
    exact ⟨u j,e j⟩
  have mul (x y) : f (x*y)=f x*f y := by
    have d : diagram u (p x,p y,p (x*y)) := by simp [diagram,h]
    rw [eq] at d
    exact d.symm
  exact ⟨⟨Equiv.ofBijective f ⟨inj,sur⟩,mul⟩,funext e⟩

def expand (D : Y → List X) (a : X → G) (y : Y) := val a (D y)

theorem expand_aut (D : Y → List X) (a : X → G) (φ : MulAut G) :
    expand D (φ ∘ a)=φ ∘ expand D a := by
  funext y
  exact (transport φ.toMonoidHom a (D y)).symm

def patternOf (D : Y → List X) (a : X → G) := diagram (expand D a)

lemma pattern_aut (D : Y → List X) (a : X → G) (φ : MulAut G) :
    patternOf D (φ ∘ a)=patternOf D a := by
  unfold patternOf
  rw [expand_aut]
  funext e
  simp only [diagram,Function.comp_apply,← map_mul,φ.injective.eq_iff]

lemma pattern_eq {a z : X → G} (orig : ∀ x, ∃ y, D y=[x])
    (ha : Function.Surjective (expand D a)) (hz : Function.Surjective (expand D z))
    (eq : patternOf D a=patternOf D z) : ∃ φ : MulAut G, φ ∘ a=z := by
  obtain ⟨φ,p⟩ := diagram_iso ha hz eq
  refine ⟨φ,?_⟩
  funext x
  obtain ⟨y,e⟩ := orig x
  simpa [expand,e] using congrFun p y

end
end DFA.Uniform

/-! Returning an arbitrary short value computed at the first
passing index. The predicate is evaluated simultaneously. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

lemma Context.fire [Fact Linear.TwoClasses] (ctx : Context A r c) (h : Cheap A r a u) (g : Shallow A r a d P) :
    Cheap A r (a+charge c d) (granted P u) :=
  ctx.gate (fee r a) le_rfl h.cost g

lemma Context.branch [Fact Linear.TwoClasses] (ctx : Context A r c) (s : Upper r b (Fintype.card Y))
    (pick : I → Y) (f : Y → ∀ i, G i)
    (p : ∀ y, Shallow A r a d (fun i => pick i=y)) (l : ∀ y, Cheap A r a (f y))
    (ok : ∀ i, f (pick i) i=z i) :
    Cheap A r (b+(a+charge c d)) z := by
  have m (y : Y) : Cheap A r (a+charge c d) (granted (fun i => pick i=y) z) := by
    have e : granted (fun i => pick i=y) z = granted (fun i => pick i=y) (f y) := by
      funext i
      by_cases eq : pick i=y
      · subst y
        simp [granted, ok i]
      simp [granted,eq]
    rw [e]
    exact ctx.fire (l y) (p y)
  exact Cheap.of_cost (unique_branch pick z fun y => (m y).cost)
    ((raise s).mul (fee r (a+charge c d)))

omit [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] in
lemma shallow_pick {f : Y → I → Prop} (s : Upper r b (Fintype.card Y))
    (p : ∀ y, Shallow A r a d (f y)) (cover : ∀ i, ∃ y, f y i) :
    ∃ pick : I → Y, (∀ i, f (pick i) i) ∧
      ∀ y, Shallow A r a (d+b+2) (fun i => pick i=y) := by
  obtain ⟨pick,h,e⟩ := choose_first s.out f p cover
  exact ⟨pick,h,fun y => (e y).weaken (by simp only [Nat.add_mul]; omega)⟩

def firstFee (a b c d : ℕ) := b+(a+charge c (d+b+2))

theorem Context.first [Fact Linear.TwoClasses] (ctx : Context A r c) (s : Upper r b (Fintype.card Y))
    (f : Y → ∀ i, G i) (test : Y → I → Prop)
    (p : ∀ y, Shallow A r a d (test y)) (l : ∀ y, Cheap A r a (f y))
    (cover : ∀ i, ∃ y, test y i) (ok : ∀ y i, test y i → f y i=z i) :
    Cheap A r (firstFee a b c d) z := by
  obtain ⟨pick,h,e⟩ := shallow_pick s p cover
  exact ctx.branch s pick f e l (fun i => ok _ i (h i))

end
end DFA.Uniform

/-! Choose an exponent for each input using a simultaneous
first-match test. The least exponent is not needed. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

abbrev Guess (r : ℕ) := Fin (2^r)

def multiple {r : ℕ} (j : Guess r) := j.val+1

def Kills (H : Type) [Group H] (m : ℕ) := ∀ g : H, g^m=1

lemma guess_count (r : ℕ) : Upper r 1 (Fintype.card (Guess r)) :=
  Upper.initial (Fintype.card_fin _).le

lemma multiple_small (j : Guess r) : Upper r 1 (multiple j) := Upper.initial j.isLt

lemma Context.exponent (ctx : Context A r c) :
    ∃ m : I → Guess r, (∀ i, Kills (G i) (multiple (m i))) ∧
      ∀ j, Shallow A r 2 (c+3) (fun i => m i=j) := by
  let test (j : Guess r) (i : I) := ∀ x, (A x^multiple j) i=(1 : ∀ i, G i) i
  have good (j : Guess r) (i : I) : test j i ↔ Kills (G i) (multiple j) := by
    constructor
    · intro h g
      obtain ⟨x,rfl⟩ := ctx.all i (Set.mem_univ g)
      exact h x
    · exact fun h x => h (A x i)
  have cover (i : I) : ∃ j, test j i := by
    have pos : 0<Fintype.card (G i) := Fintype.card_pos
    let j : Guess r := ⟨Fintype.card (G i)-1, by have := ctx.size i; omega⟩
    refine ⟨j,(good j i).mpr ?_⟩
    rw [show multiple j = Fintype.card (G i) by unfold multiple j; simp [Nat.sub_add_cancel pos]]
    intro g
    rw [pow_card_eq_one]
  have shallow (j : Guess r) : Shallow A r 2 (0+c) (test j) := by
    apply Shallow.every ctx.width
    intro x
    exact ((Cheap.letter (A:=A) x).pow (multiple_small j)).eqTest (Cheap.one (a:=0))
  obtain ⟨m,h,p⟩ := shallow_pick (guess_count r) shallow cover
  exact ⟨m,fun i => (good _ _).mp (h i),fun j => (p j).mono le_rfl (by omega)⟩

end
end DFA.Uniform

/-! The same exponent must be used at every phase of a stream.
Select the least passing guess, with a test that depends only on
the exhaustive list, independently of the marking. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector Finset
variable {I X H : Type} [Group H] [Fintype H] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [Fintype X] {A : X → ∀ i, G i} {r c : ℕ}

def Least (H : Type) [Group H] (j : Guess r) :=
  Kills H (multiple j) ∧ ∀ k : Guess r, k < j → ¬Kills H (multiple k)

lemma exists_least (size : Fintype.card H≤2^r) : ∃ j : Guess r, Least H j := by
  have pos : 0<Fintype.card H := Fintype.card_pos
  let S := univ.filter (fun j : Guess r => Kills H (multiple j))
  have ne : S.Nonempty := by
    let j : Guess r := ⟨Fintype.card H-1,by omega⟩
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [show multiple j=Fintype.card H by unfold multiple j; simp [Nat.sub_add_cancel pos]]
    exact fun _ => pow_card_eq_one
  exact ⟨S.min' ne,(mem_filter.mp (S.min'_mem ne)).2,
    fun k h e => not_le_of_gt h (S.min'_le k (mem_filter.mpr ⟨mem_univ _,e⟩))⟩

omit [Fintype H] in
lemma Least.unique {j k : Guess r} (a : Least H j) (b : Least H k) : j=k :=
  le_antisymm (le_of_not_gt fun h => a.2 _ h b.1) (le_of_not_gt fun h => b.2 _ h a.1)

lemma Context.least (ctx : Context A r c) (j : Guess r) :
    Shallow A r 2 (c+3) (fun i => Least (G i) j) := by
  have h (k : Guess r) : Shallow A r 2 (0+c) (fun i => Kills (G i) (multiple k)) := by
    let f (x : X) (i : I) := (A x^multiple k) i=(1 : ∀ i, G i) i
    have p (x) : Shallow A r 2 0 (f x) :=
      ((Cheap.letter (A:=A) x).pow (multiple_small k)).eqTest (Cheap.one (a:=0))
    apply (Shallow.every ctx.width p).iff_at
    intro i
    refine ⟨fun e x => e (A x i),fun e g => ?_⟩
    obtain ⟨x,rfl⟩ := ctx.all i (Set.mem_univ g)
    exact e x
  let low := univ.filter (fun k => k<j)
  unfold Shallow at *
  have neg := Depth.all_on low ((card_le_univ low).trans (guess_count r).out)
    (f:=fun k i => ¬ Kills (G i) (multiple k)) (fun k _ => (h k).neg)
  have both := ((h j).weaken (by omega)).both neg
  apply (both.weaken (by simp only [Nat.add_mul]; omega)).iff_at
  intro i
  simp only [Least,low,mem_filter,mem_univ,true_and]

end
end DFA.Uniform

/-! One nonempty mask that vanishes on every marked grid.
Its literal first symbol can be prescribed in advance. -/
namespace DFA.Physical
noncomputable section
open Classical Sampling Control Rows Schedule Splitting
variable {X T : Type} [Fintype T] {D : T → Grid X} {r b f g B R u m a : ℕ}

def markPrice (r b f g : ℕ) := 3000000*(r+1)*(b+1)+2*f+2*g

lemma mark_bound (r b f g : ℕ) :
    schedulePrice r b (signalBits r b f) g+1 ≤ markPrice r b f g := by
  unfold schedulePrice signalBits markPrice
  nlinarith only [Nat.zero_le r,Nat.zero_le b,Nat.zero_le (r*b),Nat.zero_le (r^2),
    Nat.zero_le (r^2*b)]

theorem first_mask (size : Size D r b) (pos : 0<R) (scale : R≤2^r)
    (cut : 64*(r+1)≤B) (valid : ∀ t, (D t).h∈candidates R B)
    (windows : u≤3*R+1) (inv : Universal D u a) (gen : Generates D u)
    (s : ∀ t, Straight (D t)) (ok : ∀ t, Efficient (D t) (powerLimit b))
    (h : LocalInputs D u m) (count : Fintype.card T≤2^b)
    (inputs : m≤2^f) (inverse : a≤2^g) (x : X) :
    ∃ w : Tape X, w.length+1≤2^markPrice r b f g ∧
      ∀ t, (D t).output (some x::w) = 1 := by
  have names := propagate (d:=3) (depth:=8*(r+1)) s ok h size.small (opposite_form s x)
  obtain ⟨w,len,out⟩ := schedule size pos scale cut valid windows inv gen names
    (signal_price count inputs) inverse
  refine ⟨w,?_,first_mark out⟩
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (mark_bound r b f g))
  rw [pow_succ,mul_two]
  exact Nat.add_le_add len Nat.one_le_two_pow

end
end DFA.Physical

/-! The grids for the whole comparison, with one for each
(model, candidate period). -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset Splitting Control
variable {I X : Type} [Fintype X] {h R m b u r : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}

def panel (B : Book (Pulse X R) F m) (K : Kit (F i) b) (pos : 0<h) : Grid X where
  G := F i
  Y := Canon B K h
  h := h
  pos := pos
  n := K.n
  d := K.d
  e := K.e
  model := K.model
  spell := K.spell
  spells := K.good
  s y := rotate pos y.v
  v y := fixed (Fin h) y.v
  shift y := rotate_shift pos y.v
  period y := rotate_period pos y.v
  a y := start y.a h

abbrev Index (I : Type) (R cutoff : ℕ) := I × ↥(candidates R cutoff)

def arena (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (cutoff : ℕ)
    (t : Index I R cutoff) := panel B (L t.1) (candidate.mp t.2.property).1

variable (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b) (cutoff : ℕ)

lemma arena_straight (t : Index I R cutoff) : Straight (arena B L cutoff t) := by
  intro y n q j
  exact congrFun (rotate_pow (candidate.mp t.2.property).1 y.v n q) j

lemma arena_size (scale : R≤2^r) (le : r≤b) : Size (arena B L cutoff) r b :=
  ⟨le,fun t => (candidate.mp t.2.property).2.1.trans scale,fun t => (L t.1).prime,
    fun t => (L t.1).len,fun t => (L t.1).pieces,fun t => (L t.1).read⟩

lemma arena_efficient (scale : R≤2^r) (le : r≤b) (t : Index I R cutoff) :
    Efficient (arena B L cutoff t) (powerLimit b) := by
  refine ⟨limit_two _,((arena_size B L cutoff scale le).small t).trans (limit_le le),?_,?_⟩
  · intro Y A m x
    exact (L t.1).pow
  intro Y A m x
  exact (L t.1).slots

lemma raw_at (z : Pulse X u) (t : Index I R cutoff)
    (y : Canon B (L t.1) t.2.val) (j : Fin t.2.val) :
    raw (arena B L cutoff) u z t y j=y.a (j.val+z.1.val) z.2 :=
  pulse_at (candidate.mp t.2.property).1 y.tr _ _ _

lemma arena_full (big : R≤u) : Generates (arena B L cutoff) u := by
  intro t y j
  apply top_unique
  have h := y.strong j.val
  unfold Full at h
  rw [← h]
  apply Subgroup.closure_mono
  rintro _ ⟨⟨k,x⟩,rfl⟩
  exact ⟨(⟨k.val,k.isLt.trans_le big⟩,x),raw_at B L cutoff _ t y j⟩

lemma index_card [Fintype I] {l : ℕ} (count : Fintype.card I≤2^l) (scale : R≤2^r)
    (le : l+r≤b) : Fintype.card (Index I R cutoff)≤2^b := by
  have inc : candidates R cutoff ⊆ (range (R+1)).erase 0 := by
    intro h hh
    exact mem_erase.mpr ⟨(candidate.mp hh).1.ne',mem_range.mpr
      (Nat.lt_succ_of_le (candidate.mp hh).2.1)⟩
  have t := card_le_card inc
  rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos R)),card_range] at t
  rw [Fintype.card_prod,Fintype.card_coe]
  apply (Nat.mul_le_mul count (t.trans scale)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) le

theorem transfer_grid [IsSimpleGroup (F i)] {a : Series X (F i)} {v : F i} {w : Tape X}
    (out : ∀ t, (arena B L cutoff t).output w=1)
    (period : h∈candidates R cutoff) (tr : Travels a h v) (full : Strong a R)
    (diff : Distinct a R h) : observed a 0 w=1 := by
  have pos := (candidate.mp period).1
  obtain ⟨y,j,φ,eq⟩ := canonical B (L i) pos tr full diff
  have q := congrFun (congrFun (out (i,⟨h,period⟩)) y) j
  change run (rotate pos y.v) (start y.a h) w j=1 at q
  rw [read_at pos y.tr,eq,φ.map_eq_one_iff] at q
  exact q

end
end DFA.Stream

/-! Detect a given period and coordinate using windows through
that period. The decisive signature occurs once in each cycle. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset Splitting
variable {I X : Type} [Fintype X] {R m b c : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}

abbrev Phase (R c : ℕ) := ↥(candidates R c)

structure Seat (B : Book (Pulse X R) F m) (K : Kit (F i) b) (c : ℕ) where
  h : Phase R c
  y : Canon B K h.val
  j : Fin h.val

variable {B : Book (Pulse X R) F m} {K : Kit (F i) b}

namespace Seat
variable (p : Seat B K c)

def window (k : ℕ) := see p.y.a R (p.j.val+k)
def atKey (k : ℕ) := key B K p.y.a (p.j.val+k)

lemma pos : 0<p.h.val := (candidate.mp p.h.property).1
lemma small : p.h.val≤R := (candidate.mp p.h.property).2.1

lemma atKey_eq (k : ℕ) : p.atKey 0 = p.atKey k ↔ p.h.val ∣ k := by
  rw [atKey,atKey,p.y.exactly,eq_comm,← Nat.modEq_zero_iff_dvd]
  exact ⟨Nat.ModEq.add_left_cancel' _,Nat.ModEq.add_left _⟩

def periodTest (h : Phase R c) :=
  p.atKey 0=p.atKey h.val ∧ ∀ t : Fin (h.val-1), p.atKey 0≠p.atKey (t.val+1)

def wins (h : Phase R c) (j : Fin h.val) :=
  ∀ t : Fin h.val, ¬Prior (p.atKey t.val) (p.atKey (h.val-1-j.val))

def isAt (h : Phase R c) (j : Fin h.val) := p.h=h ∧ p.j.val=j.val

lemma period_iff (h : Phase R c) : p.periodTest h ↔ p.h=h := by
  have hp := p.pos
  have hp' := (candidate.mp h.property).1
  constructor
  · rintro ⟨ok,no⟩
    have le := Nat.le_of_dvd hp' ((p.atKey_eq _).mp ok)
    apply Subtype.ext
    apply le_antisymm le
    by_contra! lt
    apply no ⟨p.h.val-1,by omega⟩
    rw [atKey_eq]
    exact (by simp only [Nat.sub_add_cancel hp,dvd_refl])
  rintro rfl
  refine ⟨(p.atKey_eq _).mpr dvd_rfl,fun t e => ?_⟩
  have l := Nat.le_of_dvd (Nat.succ_pos _) ((p.atKey_eq _).mp e)
  omega

lemma wins_iff (j : Fin p.h.val) : p.wins p.h j ↔ p.j.val=j.val := by
  let k := p.h.val-1-p.j.val
  have endK : p.j.val+k=p.h.val-1 := by unfold k; omega
  have win(t) : ¬ Prior (p.atKey t) (p.atKey k) := by
    rw [atKey,atKey,endK]
    exact p.y.least _
  constructor
  · intro w
    let l := p.h.val-1-j.val
    have eq : p.atKey l=p.atKey k := agree (win l) (w ⟨k,by unfold k; omega⟩)
    rw [atKey,atKey,p.y.exactly] at eq
    have same := (Nat.ModEq.add_left_cancel' p.j.val eq).eq_of_lt_of_lt
      (by unfold l; omega : l<p.h.val) (by unfold k; omega : k<p.h.val)
    unfold k l at same
    omega
  intro e
  have eq : p.j=j := Fin.ext e
  subst j
  exact fun t => win t.val

lemma located (h : Phase R c) (j : Fin h.val) :
    p.isAt h j ↔ p.periodTest h ∧ p.wins h j := by
  rw [period_iff,isAt]
  constructor
  · rintro ⟨rfl,u⟩
    exact ⟨rfl,(p.wins_iff j).mpr u⟩
  rintro ⟨rfl,u⟩
  exact ⟨rfl,(p.wins_iff j).mp u⟩

end Seat
end
end DFA.Stream

/-! The depth of selecting a phase is logarithmic in the number
of tests and in the maximum period. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Finset Splitting Selector
variable {I X : Type} [Fintype X] {R m b c l : ℕ}
  {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] {i : I}
  {B : Book (Pulse X R) F m} {K : Kit (F i) b}

def BitsReady (B : Book (Pulse X R) F m) (K : Kit (F i) b) (c : ℕ)
    (input : (Seat B K c → Prop) → Prop) :=
  ∀ t≤R, ∀ j, input (fun p => p.atKey t j)

variable {input : (Seat B K c → Prop) → Prop}

def testDepth (l : ℕ) := 3*l+9

lemma compare_zero (ok : BitsReady B K c input)
    (size : Fintype.card (Bits (Pulse X R) K)≤2^l) {t : ℕ} (le : t≤R) :
    Depth input (4+l) (fun p => p.atKey 0=p.atKey t) := by
  have k := Depth.every size (d:=4) (f:=fun j (p : Seat B K c) => p.atKey 0 j ↔ p.atKey t j)
    (fun j => iff_depth (.atom (ok 0 (Nat.zero_le _) j)) (.atom (ok t le j)))
  exact k.iff_at fun p => ⟨fun e j => Iff.of_eq (congrFun e j),fun e => funext fun j => propext (e j)⟩

lemma find_period (ok : BitsReady B K c input) (size : Fintype.card (Bits (Pulse X R) K)≤2^l)
    (few : R≤2^l) (h : Phase R c) :
    Depth input (4+l+1+l+1) (fun p => p.periodTest h) := by
  have fit := (candidate.mp h.property).2.1
  have sm : Fintype.card (Fin (h.val-1))≤2^l := by rw [Fintype.card_fin]; omega
  have no := Depth.every sm (d:=4+l+1)
    (f:=fun t (p : Seat B K c) => p.atKey 0≠p.atKey (t.val+1))
    (fun t => (compare_zero ok size (t:=t.val+1) (by omega)).neg)
  exact ((compare_zero ok size fit).weaken (by omega)).both no

theorem locate (ok : BitsReady B K c input) (size : Fintype.card (Bits (Pulse X R) K)≤2^l)
    (few : R≤2^l) (h : Phase R c) (j : Fin h.val) :
    Depth input (testDepth l) (fun p => p.isAt h j) := by
  have fit := (candidate.mp h.property).2.1
  have sm : Fintype.card (Fin h.val)≤2^l := by rw [Fintype.card_fin]; omega
  have win : Depth input (0+4+l+1+l+2+1+l) (fun p => p.wins h j) :=
    Depth.every sm (f:=fun t (p : Seat B K c) =>
      ¬Prior (p.atKey t.val) (p.atKey (h.val-1-j.val)))
      (fun t => (prior_depth size (a:=fun p : Seat B K c => p.atKey t.val)
        (b:=fun p : Seat B K c => p.atKey (h.val-1-j.val))
        (fun _ => .atom (ok _ (t.isLt.le.trans fit) _))
        (fun _ => .atom (ok (h.val-1-j.val) (by omega) _))).neg)
  have q := ((find_period ok size few h).weaken (by omega)).both win
  exact (q.weaken (by unfold testDepth; omega)).iff_at (fun p => p.located h j)

end
end DFA.Stream
