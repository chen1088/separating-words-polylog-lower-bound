import DFA.Recognition
import DFA.Isolation
import DFA.CommonNames
import DFA.Columns

/-!
# Depth of point tests, labels, and cycle selection
-/

/-! Recognition by bounded-depth tests of signed equalities. The
dictionary entries may represent different permutations on each input. -/
namespace DFA.Recognition
noncomputable section
open Classical Sampling Selector Ranking Alt
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  {B : Set (∀ i, G i)} {u v e L : ℕ} {s t : ∀ i, G i}

lemma trivial_depth (h : Cost B u t) (le : u≤e) :
    Depth (Atom B e) 0 (fun i => t i=1) :=
  .atom ⟨t,h.weaken le,rfl⟩

lemma pow_depth (h : Cost B u t) (n : ℕ) (le : u*n≤e) :
    Depth (Atom B e) 0 (fun i => (t i)^n=1) :=
  (trivial_depth (h.pow n) le).iff_at (by simp)

lemma short_depth (h : Cost B 4 t) (le : 20≤e) :
    Depth (Atom B e) 6 (fun i => Short (t i)) :=
  ((pow_depth h 2 (by omega : 4*2≤e)).weaken (by decide : 0≤3)).either
    ((pow_depth h 3 (by omega)).either (pow_depth h 5 (by omega)))

lemma apart_depth (hs : Cost B u s) (ht : Cost B v t) (le : 2*(u+v)≤e) :
    Depth (Atom B e) 3 (fun i => Apart (s i) (t i)) := by
  have ab := atom_eq (hs.mul ht) (ht.mul hs) (by omega : u+v+(v+u)≤e)
  have ne := (atom_eq hs ht (by omega : u+v≤e)).neg
  have rev := (atom_eq hs ht.inv (by omega : u+v≤e)).neg
  exact ((ab.later.later).both (ne.both rev)).iff_at (by simp [Apart])

variable {n : I → ℕ} {a : X → ∀ i, A (n i)}

/-- All tests are on the same alphabet. -/
abbrev See (a : X → ∀ i, A (n i)) (e : ℕ) := Depth (Atom (Set.range a) e)

lemma symbol (x : X) : Cost (Set.range a) 1 (a x) := Cost.letter ⟨x,rfl⟩

lemma test_depth [Fintype X] (size : Fintype.card X≤2^L) (le : 20≤e) (x : X) :
    See a e (L+8) (fun i => Test (atInput a i) (a x i)) := by
  have first := (trivial_depth (symbol (a:=a) x) (by omega : 1≤e)).neg
  have second := pow_depth (symbol (a:=a) x) 3 (by omega : 1*3≤e)
  have last (y : X) : See a e 6 (fun i => Short (probe (a x i) (a y i))) := by
    have b := (symbol (a:=a) x).mul ((symbol y).conjugate (symbol x))
    exact (short_depth b le).iff_at (by intro i; rfl)
  have tests := Depth.every size last
  exact (first.weaken (by omega : 1≤6+L+1)).both ((second.weaken (Nat.zero_le _)).both tests)
    |>.weaken (by omega)

lemma triple_depth [Fintype X] (lo : ∀ i, 9≤n i)
    (has : Enough (fun i => cycles (Fin (n i))) a)
    (size : Fintype.card X≤2^L) (le : 20≤e) (x : X) :
    See a e (L+8) (fun i => a x i∈cycles (Fin (n i))) :=
  (test_depth (a:=a) size le x).iff_at (fun i =>
    recognize (by rw [Fintype.card_fin]; have := lo i; omega) (has i))

end
end DFA.Recognition

/-! The point tests are logarithmic depth. They quantify over
positions, without inspecting any external point set. -/
namespace DFA.Recognition
noncomputable section
open Classical Sampling Selector Ranking Alt
variable {I X : Type} [Fintype X] {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {L e u : ℕ}

structure Ready (a : X → ∀ i, A (n i)) (L e : ℕ) : Prop where
  lo : ∀ i, 9≤n i
  has : Enough (fun i => cycles (Fin (n i))) a
  size : Fintype.card X≤2^L
  le : 20≤e

namespace Ready
variable (ok : Ready a L e)
include ok

lemma wide (p : X × X) : See a e (L+9) (fun i => Wide (atInput a i) p) :=
  (triple_depth ok.lo ok.has ok.size ok.le p.1).both
    (triple_depth ok.lo ok.has ok.size ok.le p.2)

lemma touch (p : X × X) (x : X) :
    See a e (L+9) (fun i => Touch (atInput a i) p x) := by
  have first := triple_depth ok.lo ok.has ok.size ok.le x
  have le : 2*(1+1)≤e := (by decide : 2*(1+1)≤20).trans ok.le
  have second := apart_depth (symbol (a:=a) x) (symbol p.2) le
  have last := apart_depth (symbol (a:=a) x) (symbol p.1) le
  exact first.both ((second.later.both last.neg).weaken (by omega))

theorem acts {g : ∀ i, A (n i)} (cost : Cost (Set.range a) u g)
    (le : 2*(2*u+1+1)≤e) (p q : X × X) :
    See a e (3*L+12) (fun i => Acts (atInput a i) (g i) p q) := by
  have h (x y : X) : See a e (L+12)
      (fun i => Touch (atInput a i) p x → Touch (atInput a i) q y →
        ¬Apart (g i*a x i*(g i)⁻¹) (a y i)) := by
    have ab := (ok.touch p x).both (ok.touch q y)
    have apart := apart_depth (cost.conjugate (symbol x)) (symbol y) le
    apply (ab.both (apart.weaken (by omega))).neg.iff_at
    intro i
    simp only [Pi.mul_apply,Pi.inv_apply]
    tauto
  exact (Depth.every ok.size (fun x => Depth.every ok.size (h x))).weaken (by omega)

lemma equal (p q : X × X) :
    See a e (3*L+12) (fun i => Acts (atInput a i) 1 p q) :=
  ok.acts (Cost.one _ 0) ((by decide : 2*(2*0+1+1)≤20).trans ok.le) p q

theorem valid (p : X × X) : See a e (3*L+14) (fun i => Valid (atInput a i) p) := by
  have left := ok.wide p
  have active := Depth.some_of ok.size (ok.touch p)
  have right := (active.weaken (by omega : L+9+L+2 ≤ 3*L+12)).both (ok.equal p p)
  exact (left.weaken (by omega)).both right

end Ready
end
end DFA.Recognition

/-! Binary-tree counting at depth O(log² n). Only equality to
each prescribed count is needed, so gates for all possible partial
counts can be placed in parallel. -/
namespace DFA.Selector.Depth
noncomputable section
open Classical Sampling Finset
variable {I X : Type} {input : (I → Prop) → Prop} {d n : ℕ}

lemma constant (P : Prop) : Depth input 1 (fun _ => P) := by
  by_cases h : P
  · exact truth.later.iff_at (by simp [h])
  exact truth.neg.iff_at (by simp [h])

def amount (s : Finset X) (f : X → I → Prop) (i : I) :=
  (s.filter (fun x => f x i)).card

lemma count_split {s r : Finset X} (le : r⊆s) (f : X → I → Prop) (i : I) :
    amount s f i=amount r f i + amount (s\r) f i := by
  have u : r.filter (fun x => f x i) ∪ (s\r).filter (fun x => f x i)=
      s.filter (fun x => f x i) := by rw [← filter_union,union_sdiff_of_subset le]
  have sep : Disjoint (r.filter (fun x => f x i)) ((s\r).filter (fun x => f x i)) := by
    exact disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (mem_filter.mp k).1).2
      (mem_filter.mp h).1)
  unfold amount
  rw [← u,card_union_of_disjoint sep]

def countDepth (d n : ℕ) := d+1+n*(n+5)

lemma small_count (s : Finset X) (le : s.card≤1) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) (k : ℕ) :
    Depth input (d+1) (fun i => amount s f i=k) := by
  by_cases yes : s.Nonempty
  · obtain ⟨x,hx⟩ := yes
    have e : s={x} := eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => card_le_one_iff.mp le hy hx⟩
    have t := h x hx
    subst s
    by_cases z : k=0
    · subst k
      apply t.neg.iff_at
      intro i
      by_cases hi : f x i <;> simp [amount,filter_singleton,hi]
    by_cases o : k=1
    · subst k
      apply t.later.iff_at
      intro i
      by_cases hi : f x i <;> simp [amount,filter_singleton,hi]
    apply ((constant False).weaken (by omega : 1≤d+1)).iff_at
    intro i
    by_cases hi : f x i <;> simp [amount,filter_singleton,hi,Ne.symm o,Ne.symm z]
  rw [not_nonempty_iff_eq_empty.mp yes]
  exact ((constant (0=k)).weaken (by omega : 1≤d+1)).iff_at (by simp [amount])

theorem count (s : Finset X) (small : s.card≤2^n) {f : X → I → Prop}
    (h : ∀ x∈s, Depth input d (f x)) (k : ℕ) :
    Depth input (countDepth d n) (fun i => amount s f i=k) := by
  induction n generalizing s k with
  | zero => simpa [countDepth] using small_count s small h k
  | succ n ih =>
    obtain ⟨r,le,left,right⟩ := halve s small
    let choices := (range (2^n+1)).filter (·≤k)
    have c : choices.card ≤ 2^(n+1) := by
      apply (card_filter_le _ _).trans
      rw [card_range,pow_succ]
      have p := Nat.one_le_two_pow (n:=n)
      omega
    have gates (a : ℕ) (_ : a∈choices) :=
      (ih r left (fun x hx => h x (le hx)) a).both
        (ih _ right (fun x hx => h x (sdiff_subset hx)) (k-a))
    apply ((any_on choices c gates).weaken (by unfold countDepth; nlinarith :
      countDepth d n+1+(n+1)+2 ≤ countDepth d (n+1))).iff_at
    intro i
    rw [count_split le]
    constructor
    · intro eq
      have bd : amount r f i ≤ 2^n := (card_filter_le _ _).trans left
      exact ⟨amount r f i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bd),by omega⟩,
        rfl,by omega⟩
    · rintro ⟨j,hj,l,r'⟩
      have a : j≤k := (mem_filter.mp hj).2
      omega

end
end DFA.Selector.Depth

/-! Keep the earliest valid name for every point. All decisions use
only relative order of dictionary indices and group predicates. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt
variable {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
  {a : X → alternatingGroup E} {p q : X × X} {x y : E}

def seqno (p : X × X) := (Fintype.equivFin (X × X)) p

def before (p : X × X) := univ.filter (fun q => seqno q<seqno p)

lemma order_iff : q∈before p ↔ seqno q<seqno p := by simp [before]

def First (a : X → alternatingGroup E) (p : X × X) :=
  Valid a p ∧ ∀ q∈before p, ¬(Valid a q ∧ Acts a 1 q p)

omit [Fintype X] in
lemma Names.unique (h : Names a p x) (k : Names a p y) : x=y :=
  singleton_inj.mp (h.2.symm.trans k.2)

lemma first_iff (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a)
    (hp : Names a p x) : First a p ↔ ∀ q, Names a q x → seqno p≤seqno q := by
  constructor
  · intro f q hq
    exact le_of_not_gt (fun lt => f.2 q (order_iff.mpr lt)
      ⟨(valid_iff large all).mpr ⟨x,hq⟩,(action large all hq hp).mpr rfl⟩)
  · intro minimal
    refine ⟨(valid_iff large all).mpr ⟨x,hp⟩,?_⟩
    rintro q early ⟨good,act⟩
    obtain ⟨y,hy⟩ := (valid_iff large all).mp good
    have e : y=x := (action large all hy hp).mp act
    exact (not_lt_of_ge (minimal q (e ▸ hy))) (order_iff.mp early)

theorem representatives (large : 9≤Fintype.card E) (all : cycles E ⊆ Set.range a) :
    ∃ v : E → X × X, Function.Injective v ∧ (∀ x, Names a (v x) x) ∧
      ∀ p, First a p ↔ ∃ x, v x=p := by
  let S (x : E) := univ.filter (fun p => Names a p x)
  have pos (x : E) : (S x).Nonempty := by
    obtain ⟨p,hp⟩ := any_point large all x
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  choose v hv le using fun x => exists_min_image (S x) seqno (pos x)
  have good (x) : Names a (v x) x := (mem_filter.mp (hv x)).2
  have min (x p) (hp : Names a p x) : seqno (v x)≤seqno p :=
    le x p (mem_filter.mpr ⟨mem_univ _,hp⟩)
  refine ⟨v,?_,good,?_⟩
  · intro x y eq
    exact (show Names a (v y) x from eq ▸ good x).unique (good y)
  intro p
  constructor
  · intro f
    obtain ⟨x,hp⟩ := (valid_iff large all).mp f.1
    refine ⟨x,(Fintype.equivFin _).injective ?_⟩
    exact le_antisymm (min x p hp) ((first_iff large all hp).mp f _ (good x))
  · rintro ⟨x,rfl⟩
    exact (first_iff large all (good x)).mpr (min x)

end
end DFA.Recognition

/-! The number of representatives is the degree. The rank among
them is a bijective labeling by the points of the indicated model. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt Ranking
variable {X : Type} [Fintype X] {n : ℕ} {a : X → A n}
  {p q : X × X}

def kept (a : X → A n) := univ.filter (First a)
def previous (a : X → A n) (p : X × X) := (before p).filter (First a)
def index (a : X → A n) (p : X × X) := (previous a p).card

lemma kept_mem : p∈kept a ↔ First a p := by simp [kept]
lemma previous_mem : p∈previous a q ↔ seqno p<seqno q ∧ First a p := by
  rw [previous,mem_filter,order_iff]

lemma index_lt (h : First a p) : index a p < (kept a).card := by
  apply card_lt_card
  refine ⟨fun _ hx => kept_mem.mpr (previous_mem.mp hx).2,?_⟩
  intro rev
  exact (lt_irrefl _) (previous_mem.mp (rev (kept_mem.mpr h))).1

lemma index_mono (h : First a p) (lt : seqno p < seqno q) : index a p < index a q := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨l,ok⟩ := previous_mem.mp hz
    exact previous_mem.mpr ⟨l.trans lt,ok⟩
  intro rev
  exact (lt_irrefl _) (previous_mem.mp (rev (previous_mem.mpr ⟨lt,h⟩))).1

lemma index_unique (hp : First a p) (hq : First a q) (eq : index a p=index a q) : p=q := by
  apply (Fintype.equivFin _).injective
  exact le_antisymm (le_of_not_gt (fun h => (index_mono hq h).ne eq.symm))
    (le_of_not_gt (fun h => (index_mono hp h).ne eq))

structure Labeling (a : X → A n) (v : Fin n → X × X) (β : Perm (Fin n)) : Prop where
  degree : (kept a).card=n
  names : ∀ x, Names a (v x) x
  first : ∀ p, First a p ↔ ∃ x, v x=p
  order : ∀ x, index a (v x)=(β x).val

theorem read_labels (large : 9≤n) (all : cycles (Fin n) ⊆ Set.range a) :
    ∃ v β, Labeling a v β := by
  obtain ⟨v,inj,h,ok⟩ := representatives (by simpa using large) all
  have f (x) := (ok _).mpr ⟨x,rfl⟩
  have eq : kept a=univ.image v := by
    ext p
    simp only [kept_mem,ok,mem_image,mem_univ,true_and]
  have card : (kept a).card=n := by rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let b (x) : Fin n := ⟨index a (v x),(index_lt (f x)).trans_eq card⟩
  have one : Function.Injective b :=
    fun x y e => inj (index_unique (f x) (f y) (congrArg Fin.val e))
  exact ⟨v,Equiv.ofBijective b (Finite.injective_iff_bijective.mp one),card,h,ok,fun _ => rfl⟩

def Edge (a : X → A n) (g : A n) (j l : ℕ) :=
  ∃ p q, (First a p ∧ index a p=j) ∧ (First a q ∧ index a q=l) ∧ Acts a g p q

theorem Labeling.edge {v : Fin n → X × X} {β : Perm (Fin n)} (label : Labeling a v β)
    (large : 9≤n) (all : cycles (Fin n) ⊆ Set.range a) (g : A n) (j l : ℕ) :
    Edge a g j l ↔ ∃ x, (β x).val=j ∧ (β (g.val x)).val=l := by
  constructor
  · rintro ⟨p,q,⟨fp,jp⟩,⟨fq,jq⟩,act⟩
    obtain ⟨x,rfl⟩ := (label.first _).mp fp
    obtain ⟨y,rfl⟩ := (label.first _).mp fq
    have e := (action (by simpa using large) all (label.names x) (label.names y)).mp act
    rw [label.order] at jp jq
    exact ⟨x,jp,by rw [e]; exact jq⟩
  · rintro ⟨x,hx,hy⟩
    refine ⟨v x,v (g.val x),⟨(label.first _).mpr ⟨_,rfl⟩,(label.order _).trans hx⟩,
      ⟨(label.first _).mpr ⟨_,rfl⟩,(label.order _).trans hy⟩,?_⟩
    exact (action (by simpa using large) all (label.names _) (label.names _)).mpr rfl

end
end DFA.Recognition

/-! A Boolean circuit for the type, the ranks and each entry of a
permutation table in the recovered labeling. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt Ranking Selector Sampling
variable {I X : Type} [Fintype X] {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {L e u : ℕ}

def firstDepth (L : ℕ) := 5*L+17
def rankDepth (L : ℕ) := Depth.countDepth (firstDepth L) (2*L)
def edgeDepth (L : ℕ) := rankDepth L+4*L+7

namespace Ready
variable (ok : Ready a L e)
include ok

lemma codes : Fintype.card (X × X)≤2^(2*L) := by
  rw [Fintype.card_prod,two_mul,pow_add]
  exact Nat.mul_le_mul ok.size ok.size

theorem first (p : X × X) :
    See a e (firstDepth L) (fun i => First (atInput a i) p) := by
  have each (q : X × X) (_ : q∈before p) :=
    ((ok.valid q).both ((ok.equal q p).weaken (by omega))).neg
  have avoid := Depth.all_on (before p) ((card_le_univ _).trans ok.codes) each
  unfold firstDepth
  exact (((ok.valid p).weaken (by omega)).both avoid).weaken (by omega)

lemma at_size (k : ℕ) :
    See a e (rankDepth L) (fun i => (kept (atInput a i)).card=k) :=
  Depth.count univ (card_univ.trans_le ok.codes) (fun p _ => ok.first p) k

lemma type_is (k : ℕ) : See a e (rankDepth L) (fun i => n i=k) := by
  apply (ok.at_size k).iff_at
  intro i
  obtain ⟨_,_,b⟩ := read_labels (ok.lo i) (ok.has i)
  rw [b.degree]

lemma at_index (p : X × X) (k : ℕ) :
    See a e (rankDepth L) (fun i => index (atInput a i) p=k) :=
  Depth.count (before p) ((card_le_univ _).trans ok.codes) (fun q _ => ok.first q) k

lemma at_name (p : X × X) (k : ℕ) :
    See a e (rankDepth L+1) (fun i => First (atInput a i) p ∧ index (atInput a i) p=k) := by
  have le : firstDepth L ≤ rankDepth L := by unfold rankDepth Depth.countDepth; omega
  exact ((ok.first p).weaken le).both (ok.at_index p k)

theorem edge {g : ∀ i, A (n i)} (cost : Cost (Set.range a) u g) (le : 2*(2*u+1+1)≤e)
    (j l : ℕ) : See a e (edgeDepth L) (fun i => Edge (atInput a i) (g i) j l) := by
  have dep : 3*L+12 ≤ rankDepth L+1 := by unfold rankDepth Depth.countDepth firstDepth; omega
  have each (p q : X × X) :=
    ((ok.at_name p j).later).both ((ok.at_name q l).both ((ok.acts cost le p q).weaken dep))
  unfold edgeDepth
  exact (Depth.some_of ok.codes (fun p => Depth.some_of ok.codes (each p))).weaken (by omega)

end Ready
end
end DFA.Recognition

/-! Test equality with a prescribed model element in one labeling
shared by all requests. No table of the input permutations is supplied
to the word. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Finset Alt Ranking Selector Sampling
variable {I X : Type} [Fintype X] {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {L e u d : ℕ}

/-- β maps actual points to their numerical labels. -/
def back (β : Perm (Fin d)) : MulAut (A d) :=
  (alternatingGroup (Fin d)).normalizerMonoidHom
    ⟨β⁻¹,by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _⟩

lemma back_val (β : Perm (Fin d)) (z : A d) : (back β z).val=β⁻¹*z.val*β := by
  change β⁻¹*z.val*(β⁻¹)⁻¹=_
  rw [inv_inv]

lemma back_cycle (β : Perm (Fin d)) (z : A d) (hz : z∈cycles (Fin d)) :
    back β z ∈ cycles (Fin d) := by
  change (back β z).val.IsThreeCycle
  rw [back_val,← card_support_eq_three_iff]
  simpa only [inv_inv] using (card_support_conj (σ:=β⁻¹) (τ:=z.val) |>.trans
    (show z.val.IsThreeCycle from hz).card_support)

lemma compare_edges {b : X → A d} {v β} (label : Labeling b v β)
    (large : 9≤d) (all : cycles (Fin d) ⊆ Set.range b) (g z : A d) :
    (∀ j : Fin d, Edge b g j.val (z.val j).val) ↔ g=back β z := by
  simp only [label.edge large all]
  constructor
  · intro h
    apply Subtype.ext
    rw [back_val]
    apply Perm.ext
    intro y
    obtain ⟨x,hx,he⟩ := h (β y)
    have xy := β.injective (Fin.ext hx)
    subst x
    rw [mul_apply,mul_apply,eq_comm,Perm.inv_eq_iff_eq,eq_comm]
    exact Fin.ext he
  · rintro rfl j
    refine ⟨β⁻¹ j,by simp,?_⟩
    rw [back_val,mul_apply,mul_apply,apply_inv_self,apply_inv_self]

def compareDepth (L : ℕ) := edgeDepth L+2*L+4

theorem Ready.labels (ok : Ready a L e) (cap : ∀ i, n i≤2^L) :
    ∃ β : ∀ i, Perm (Fin (n i)), ∀ (g : ∀ i, A (n i)) (u : ℕ),
      Cost (Set.range a) u g → 2*(2*u+1+1)≤e →
      ∀ z : ∀ d, A d,
      See a e (compareDepth L) (fun i => g i=back (β i) (z (n i))) := by
  choose v β good using fun i => read_labels (ok.lo i) (ok.has i)
  refine ⟨β,?_⟩
  intro g costN cost le z
  let test (d : ℕ) (i : I) :=
    n i=d ∧ ∀ x : Fin d, Edge (atInput a i) (g i) x.val ((z d).val x).val
  let U := range (2^L+1)
  have size : U.card≤2^(L+1) := by
    rw [show U=range (2^L+1) from rfl,card_range,pow_succ]
    have := Nat.one_le_two_pow (n:=L)
    omega
  have shallow (d : ℕ) (hd : d∈U) : See a e (edgeDepth L+L+1) (test d) := by
    have fit : Fintype.card (Fin d)≤2^L := by
      rw [Fintype.card_fin]
      exact Nat.le_of_lt_succ (mem_range.mp hd)
    have index := Depth.every fit (fun j => ok.edge cost le j.val ((z d).val j).val)
    have bd : rankDepth L ≤ edgeDepth L+L := by unfold edgeDepth; omega
    exact ((ok.type_is d).weaken bd).both index
  have t := Depth.any_on U size shallow
  apply (t.weaken (by unfold compareDepth; omega)).iff_at
  intro i
  rw [← compare_edges (good i) (ok.lo i) (ok.has i)]
  constructor
  · intro h
    exact ⟨n i,mem_range.mpr (Nat.lt_succ_of_le (cap i)),rfl,h⟩
  · rintro ⟨d,_,hd,h⟩
    subst d
    exact h

end
end DFA.Recognition

/-! A fixed triple in A₅ can be sent to any given oriented triple.
All 60 model elements have signed names of length at most five.
The trivial map supplies the requested identity. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Perm Alt Ranking Selector Sampling
variable {n : ℕ}

def base : five :=
  ⟨tri 0 1 2,(tri_cycle (by decide : (0:Fin 5)≠1) (by decide) (by decide)).mem_alternatingGroup⟩

lemma base_triple : base∈cycles (Fin 5) := tri_cycle (by decide) (by decide) (by decide)

def embed (u : Fin 5 ↪ Fin n) : five →* A n :=
  let e := Equiv.ofInjective u u.injective
  ((extendDomainHom e).comp (alternatingGroup (Fin 5)).subtype).codRestrict
    (alternatingGroup (Fin n)) fun z =>
      mem_alternatingGroup.mpr ((sign_extendDomain z.val e).trans
        (mem_alternatingGroup.mp z.property))

lemma embed_cycle (u : Fin 5 ↪ Fin n) {x : five} (h : x∈cycles (Fin 5)) :
    embed u x∈cycles (Fin n) := by
  apply card_support_eq_three_iff.mp
  exact (card_support_extend_domain (g:=x.val) (Equiv.ofInjective u u.injective)).trans
    (show x.val.IsThreeCycle from h).card_support

theorem onto_triple (large : 5≤n) {z : A n} (hz : z∈cycles (Fin n)) :
    ∃ π : five →* A n, π base=z ∧ ∀ f, Cost (cycles (Fin n)) 5 (π f) := by
  let b := Fin.castLEEmb large
  obtain ⟨g,_,eq⟩ := reach_cycle (by simpa using large) (embed_cycle b base_triple) hz
  let π := (MulAut.conj g).toMonoidHom.comp (embed b)
  refine ⟨π,eq,?_⟩
  intro f
  have l : Cost (cycles (Fin 5)) 5 f := by simpa only [Fintype.card_fin] using cycle_diameter f
  apply (l.project π).mono
  rintro _ ⟨x,hx,rfl⟩
  exact cycle_conj (embed_cycle _ hx) _

theorem realize {X : Type} {a : X → A n} (large : 5≤n)
    (all : cycles (Fin n) ⊆ Set.range a) {z : A n} (hz : z=1 ∨ z∈cycles (Fin n)) :
    ∃ π : five →* A n, π base=z ∧ ∀ f, Cost (Set.range a) 5 (π f) := by
  rcases hz with rfl|h
  · exact ⟨1,rfl,fun _ => Cost.one _ _⟩
  obtain ⟨π,e,c⟩ := onto_triple large h
  exact ⟨π,e,fun f => (c f).mono all⟩

end
end DFA.Recognition

/-! Simultaneous candidates for all possible triples, in all degrees.
Allow all short signed names, including the empty names. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Alt Ranking Selector Sampling Inverting NormalWords
variable {I X : Type} {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {d L : ℕ}

abbrev Guess (X : Type) := five → Script X 5

def entry (a : X → ∀ i, A (n i)) (r : Guess X) (z : five) :=
  val (signs a) (script (r z))

lemma entry_cost (r : Guess X) (z : five) : Cost (Set.range a) 5 (entry a r z) :=
  (signed_cost _).weaken (script_length _)

lemma five_card : Fintype.card five=60 := by
  have card := two_mul_card_alternatingGroup (α:=Fin 5)
  rw [Fintype.card_perm,Fintype.card_fin,show Nat.factorial 5=120 by decide] at card
  change 2*Fintype.card five=120 at card
  omega

lemma guess_card [Fintype X] :
    Fintype.card (Guess X)=(Fintype.card X*2+1)^300 := by
  rw [Fintype.card_fun,script_card,five_card,← pow_mul]

def guessBits (L : ℕ) := (L+2)*300

set_option exponentiation.threshold 512 in
lemma guess_bound [Fintype X] (size : Fintype.card X≤2^L) :
    Fintype.card (Guess X) ≤ 2^guessBits L := by
  rw [guess_card,guessBits,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ,pow_succ]
  have := Nat.one_le_two_pow (n:=L)
  omega

def Match (a : X → ∀ i, A (n i)) (target : ∀ i, A (n i)) (r : Guess X) (i : I) :=
  clean (table (entry a r) 1) i ∧ entry a r base i=target i

theorem cover_target (large : ∀ i, 5≤n i) (has : Enough (fun i => cycles (Fin (n i))) a)
    {w : ∀ i, A (n i)} (targets : ∀ i, w i=1 ∨ w i∈cycles (Fin (n i))) (i : I) :
    ∃ r, Match a w r i := by
  obtain ⟨π,hp,cost⟩ := realize (large i) (has i) (targets i)
  choose v l e using fun f => spell (cost f)
  choose r ok using fun f => script_all _ (l f)
  have eval (f) : entry a r f i=π f := by rw [entry,evaluate_signs,ok,e]
  exact ⟨r,table_clean.mpr ⟨rfl,π,eval⟩,(eval base).trans hp⟩

theorem match_table (r : Guess X) :
    Depth (Atom (Set.range a) 24) 12 (clean (table (entry a r) 1)) := by
  have count : Fintype.card (Option (five × five))≤2^12 := by
    rw [Fintype.card_option,Fintype.card_prod,five_card]
    decide
  have h (x : Option (five × five)) : Depth (Atom (Set.range a) 24) 0
      (fun i => table (entry a r) 1 x i=1) :=
    trivial_depth (table_price (entry_cost r) (Cost.one _ 1) x) (by decide)
  exact Depth.every count h

end
end DFA.Recognition

/-! A single pass over all short A₅ tables gives a uniform signed
name. The winning table may collapse when the output is identity. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Alt Ranking Selector Sampling Inverting NormalWords
variable {I X : Type} {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {k q L D : ℕ} {w : ∀ i, A (n i)}

def selectionDepth (L D : ℕ) := D+12+1+guessBits L+2

lemma select_cycle [Fintype X] (ok : Ready a L 24)
    (targets : ∀ i, w i=1 ∨ w i∈cycles (Fin (n i)))
    (test : ∀ r, See a 24 D (fun i => entry a r base i=w i)) :
    ∃ pick : I → Guess X, (∀ i, Match a w (pick i) i) ∧
      ∀ r, See a 24 (selectionDepth L D) (fun i => pick i=r) := by
  have pass (r) : See a 24 (D+12+1) (Match a w r) :=
    ((match_table r).weaken (by omega : 12≤D+12)).both ((test r).weaken (by omega))
  exact choose_first (guess_bound ok.size) _ pass
    (cover_target (fun i => le_trans (by decide : 5≤9) (ok.lo i)) ok.has targets)

lemma send_cycle {P : I → Prop} (r : Guess X) (i : I) (yes : P i → Match a w r i) :
    (if faithful (entry a r) i ∧ P i then entry a r base i else 1)=granted P w i := by
  by_cases hit : P i
  · have eq := congrFun (clean_wire (T:=entry a r) 1 base) i
    rw [granted,if_pos (yes hit).1,wire,granted] at eq
    simp only [Pi.one_apply,hit,and_true,granted,↓reduceIte] at eq ⊢
    exact eq.symm.trans (yes hit).2
  simp only [hit,and_false,granted,↓reduceIte]

def cycleBit (x k q : ℕ) :=
  bitPrice x 60 (k+1) 1 24 5 q (k*k) (k*4) (120*k^4) (6*k+1)

def cyclePrice (x k q L D : ℕ) :=
  (x*2+1)^300 * (5*(4^selectionDepth L D*cycleBit x k q))

variable [Fintype X] [Fintype I]

theorem resolve (count : Fintype.card I≤2^q) (large : 10≤k)
    (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k) (ok : Ready a L 24)
    (targets : ∀ i, w i=1 ∨ w i∈cycles (Fin (n i)))
    (test : ∀ r, See a 24 D (fun i => entry a r base i=w i)) :
    Cost (Set.range a) (cyclePrice (Fintype.card X) k q L D) w := by
  obtain ⟨pick,yes,depth⟩ := select_cycle ok targets test
  rw [cyclePrice,← guess_card]
  apply unique_branch pick
  intro r
  obtain ⟨v,le,e⟩ := natural_gate a (entry a r) count large lo hi ok.has (entry_cost r)
    (depth r) base
  rw [five_card] at le
  exact literal_cost le fun i => (e i).trans (send_cycle (P:=fun j => pick j=r) r i (fun h => h ▸ yes i))

end
end DFA.Recognition

/-! All the constants in the recovered model have uniform signed
names. The relabeling is fixed before the request. -/
namespace DFA.Recognition
noncomputable section
open Classical Equiv Alt Ranking Selector Sampling Schedule Rows
variable {I X : Type} {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {k q L d : ℕ}

lemma enabled_cycle {z : A d} (h : z∈enabled (cycles (Fin d))) :
    z=1 ∨ z∈cycles (Fin d) := by
  rcases h with e|e|e
  · exact .inl e
  · exact .inr e
  exact .inr (by simpa only [inv_inv] using
    (show (z.val⁻¹).IsThreeCycle from e).inv)

lemma slots (z : ∀ d, A d) (k : ℕ) :
    ∃ f : ℕ → ∀ d, A d, (∀ j<k, ∀ d, f j d=1 ∨ f j d∈cycles (Fin d)) ∧
      ∀ d≤k, product (fun j => f j d) k=z d := by
  let w (d) := if d≤k then z d else 1
  have cost (d) : Cost (cycles (Fin d)) k (w d) := by
    unfold w
    split
    · rename_i h
      exact Cost.weaken (cycle_diameter (z d)) (by simpa only [Fintype.card_fin] using h)
    · exact Cost.one _ _
  choose p hp using fun d => spells_of_cost (cost d)
  refine ⟨fun j d => p d j,fun j hj d => enabled_cycle ((hp d).1 j hj),fun d hd => ?_⟩
  exact (hp d).2.trans (if_pos hd)

lemma back_product (β : ∀ i, Perm (Fin (n i))) (f : ℕ → ∀ d, A d) (j : ℕ) (i : I) :
    product (fun r u => back (β u) (f r (n u))) j i =
      back (β i) (product (fun r => f r (n i)) j) := by
  induction j with
  | zero => exact (map_one _).symm
  | succ j ih => rw [product_next,product_next,Pi.mul_apply,ih,map_mul]

def naturalLabel (x k q L : ℕ) := k * cyclePrice x k q L (compareDepth L)

theorem natural_labels [Fintype X] [Fintype I]
    (count : Fintype.card I≤2^q) (large : 10≤k) (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k)
    (has : Enough (fun i => cycles (Fin (n i))) a) (size : Fintype.card X≤2^L) (cap : k≤2^L) :
    ∃ β : ∀ i, Perm (Fin (n i)), ∀ z : ∀ d, A d,
      Cost (Set.range a) (naturalLabel (Fintype.card X) k q L)
        (fun i => back (β i) (z (n i))) := by
  have ok : Ready a L 24 :=
    ⟨fun i => (by decide : 9≤10).trans (lo i),has,size,by decide⟩
  obtain ⟨β,test⟩ := ok.labels (fun i => (hi i).trans cap)
  refine ⟨β,?_⟩
  intro z
  obtain ⟨f,each,all⟩ := slots z k
  let v (j i) := back (β i) (f j (n i))
  have at_slot (j) (hj : j<k) :
      Cost (Set.range a) (cyclePrice (Fintype.card X) k q L (compareDepth L)) (v j) := by
    apply resolve count large lo hi ok
    · intro i
      rcases each j hj (n i) with e|c
      · exact .inl (by simp only [v,e,map_one])
      exact .inr (back_cycle _ _ c)
    intro r
    exact test _ _ (entry_cost r base) (by decide) (f j)
  have eq : product v k = (fun i => back (β i) (z (n i))) := by
    funext i
    rw [show v=fun j i => back (β i) (f j (n i)) from rfl,back_product,all _ (hi i)]
  rw [← eq]
  exact cost_prod at_slot

end
end DFA.Recognition
