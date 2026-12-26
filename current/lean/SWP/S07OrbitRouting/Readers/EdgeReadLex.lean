import SWP.S07OrbitRouting.Readers.LevelNames
import SWP.S07OrbitRouting.Readers.OrbitCodes

/-! # Lexicographic comparison and ranks of the canonical point signatures -/

namespace SWP.EdgeRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Wires (Wire Env)
open SWP.Signature (Vec)
open SWP.OrbitCodes (EqBits)
open SWP.Support (Action Injective)
open SWP.OrbitAction (Coordinates Realizes Wreath)
open SWP.CosetWords (Whole)
variable {a b c d e f h i j k l m n q r t u v w Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {H : Fin n → Prop} {π : Fin d → Fin n → Fin m} {Ω : Type} {E : Ω → Env l}

section
variable {x y z : Vec u}

def Lex (x y : Vec u) :=
  ∃ i, (∀ j, j.val < i.val → x j = y j) ∧ x i = false ∧ y i = true

instance lexDec (x y : Vec u) : Decidable (Lex x y) :=
  existsDec (fun i : Fin u => (∀ j : Fin u, j.val < i.val → x j = y j) ∧ x i = false ∧ y i = true)

theorem Lex.ne (lt : Lex x y) (eq : EqBits x y) : False := by
  obtain ⟨i,_,e,f⟩ := lt
  exact Bool.noConfusion (e.symm.trans ((eq i).trans f))

theorem Lex.trans (p : Lex x y) (q : Lex y z) : Lex x z := by
  obtain ⟨i,u,hx,hy⟩ := p
  obtain ⟨j,v,gy,gz⟩ := q
  rcases Nat.lt_or_ge i.val j.val with lt | le
  · exact ⟨i,fun k h => (u k h).trans (v k (Nat.lt_trans h lt)),hx,(v i lt).symm.trans hy⟩
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · have e := Fin.ext eq
    subst j
    exact Bool.noConfusion (gy.symm.trans hy)
  exact ⟨j,fun k h => (u k (Nat.lt_trans h lt)).trans (v k h),(u j lt).trans gy,gz⟩

theorem compare (x y : Vec u) : EqBits x y ∨ Lex x y ∨ Lex y x := by
  rcases casesOf (fun i => x i ≠ y i) with ⟨j,ne⟩ | same
  · let P (v) := ∃ i : Fin u, i.val = v ∧ x i ≠ y i
    let _ : DecidablePred P := fun v => existsDec (fun i => i.val = v ∧ x i ≠ y i)
    obtain ⟨_,⟨i,rfl,diff⟩,least⟩ := Affine.least P (i:=j.val) ⟨j,rfl,ne⟩
    have earlier (k : Fin u) (h : k.val < i.val) : x k = y k := by
      by_cases e : x k = y k
      · exact e
      exact (Nat.not_lt_of_le (least k.val ⟨k,rfl,e⟩) h).elim
    apply Or.inr
    cases a : x i <;> cases b : y i
    · exact (diff (a.trans b.symm)).elim
    · exact Or.inl ⟨i,earlier,a,b⟩
    · exact Or.inr ⟨i,fun k l => (earlier k l).symm,b,a⟩
    exact (diff (a.trans b.symm)).elim
  left
  intro i
  by_cases h : x i = y i
  · exact h
  exact (same i h).elim

end

section
variable {x y : Vec u} {σ : Fin d → Vec u} {ι : Fin q → Fin d}

/-! ## A canonical numbering independent of the transport list -/

def Exact (σ : Fin d → Vec u) := ∀ i j, EqBits (σ i) (σ j) → i = j

def rank (σ : Fin d → Vec u) (i : Fin d) := coreCard (fun j => Lex (σ j) (σ i))

theorem rank_lt (σ : Fin d → Vec u) (i : Fin d) : rank σ i < d := by
  have e := card_lt (Q:=Whole) (P:=fun j => Lex (σ j) (σ i)) (i:=i)
    (fun _ _ => trivial) trivial (fun lt => lt.ne (fun _ => rfl))
  rw [card_full (P:=Whole) (fun _ => trivial)] at e
  exact e

def number (σ : Fin d → Vec u) (i : Fin d) : Fin d := ⟨rank σ i,rank_lt σ i⟩

theorem rank_strict {i j} (lt : Lex (σ i) (σ j)) : rank σ i < rank σ j :=
  card_lt (P:=fun k => Lex (σ k) (σ i)) (Q:=fun k => Lex (σ k) (σ j))
    (fun _ p => p.trans lt) lt (fun h => h.ne (fun _ => rfl))

theorem Exact.inj (ex : Exact σ) (i j) (eq : rank σ i = rank σ j) : i = j := by
  rcases compare (σ i) (σ j) with e | lt | gt
  · exact ex i j e
  · exact (Nat.ne_of_lt (rank_strict lt) eq).elim
  exact (Nat.ne_of_lt (rank_strict gt) eq.symm).elim

theorem Exact.onto (ex : Exact σ) (i : Fin d) : ∃ j, rank σ j = i.val := by
  obtain ⟨j,h⟩ := Natural.onto_of_inj (f:=number σ)
    (fun p q e => ex.inj _ _ (congrArg Fin.val e)) i
  exact ⟨j,congrArg Fin.val h⟩

def Keep (ι : Fin q → Fin d) (i) :=
  ∀ j : Fin q, j.val < i.val → ι j ≠ ι i

instance keepDec (ι : Fin q → Fin d) : DecidablePred (Keep ι) :=
  fun i => inferInstanceAs (Decidable (∀ j : Fin q, j.val < i.val → ι j ≠ ι i))

theorem Keep.unique {i j : Fin q} (p : Keep ι i) (h : Keep ι j) (eq : ι i = ι j) : i = j :=
  Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (fun lt => p j lt eq.symm))
    (Nat.le_of_not_gt (fun lt => h i lt eq)))

theorem representatives (onto : ∀ i, ∃ j, ι j = i) :
    ∃ f : Fin d → Fin q, ∀ i, ι (f i) = i ∧ Keep ι (f i) := by
  apply CosetWords.finite_selection (fun i j => ι j = i ∧ Keep ι j)
  intro i
  obtain ⟨j,hj⟩ := onto i
  let P (v) := ∃ j : Fin q, j.val = v ∧ ι j = i
  let _ : DecidablePred P := fun v => existsDec (fun j : Fin q => j.val = v ∧ ι j = i)
  obtain ⟨_,⟨a,rfl,eq⟩,min⟩ := Affine.least P (i:=j.val) ⟨j,rfl,hj⟩
  exact ⟨a,eq,fun l lt same =>
    Nat.not_lt_of_ge (min l.val ⟨l,rfl,same.trans eq⟩) lt⟩

def Before (σ : Fin d → Vec u) (ι : Fin q → Fin d) (i : Fin d) (j : Fin q) :=
  Keep ι j ∧ Lex (σ (ι j)) (σ i)

instance beforeDec (σ : Fin d → Vec u) (ι : Fin q → Fin d) (i) :
    DecidablePred (Before σ ι i) := fun j =>
  inferInstanceAs (Decidable (Keep ι j ∧ Lex (σ (ι j)) (σ i)))

theorem count_before (onto : ∀ i, ∃ j, ι j = i) (σ : Fin d → Vec u) (i : Fin d) :
    coreCard (Before σ ι i) = rank σ i := by
  obtain ⟨f,ok⟩ := representatives onto
  refine Nat.le_antisymm (card_inj ι (fun _ h => h.2)
    (fun j k p q e => Keep.unique p.1 q.1 e)) ?_
  refine card_inj f (fun j h => ⟨(ok j).2,?_⟩) ?_
  · rw [(ok j).1]
    exact h
  intro j k _ _ eq
  exact (ok j).1.symm.trans ((congrArg ι eq).trans (ok k).1)

end

section

/-! ## Bounded fan-in tests for lexicographic comparisons -/

def Bits (E : Ω → Env l) (t h : Nat) (X : Ω → Vec u) :=
  ∀ i, Wire E t h (fun z => X z i = true)

variable {X Y : Ω → Vec u}

theorem Bits.bump (p : Bits E t h X) (j : Nat) : Bits E t (h+j) X :=
  fun i => (p i).bump _

theorem Bits.congr (p : Bits E t h X) (eq : ∀ x, EqBits (X x) (Y x)) : Bits E t h Y :=
  fun i => (p i).congr (fun x => by rw [eq x i])

theorem bool_iff {x y : Bool} : ((x = true → y = true) ∧ (y = true → x = true)) ↔ x = y := by
  constructor
  · intro p
    cases x <;> cases y
    · rfl
    · exact p.2 rfl
    · exact (p.1 rfl).symm
    rfl
  rintro rfl
  exact ⟨id,id⟩

theorem Bits.equal (p : Bits E t h X) (q : Bits E t h Y) (i) :
    Wire E t (h+4) (fun x => X x i = Y x i) :=
  (((p i).imp (q i)).both ((q i).imp (p i))).congr (fun _ => bool_iff)

theorem Bits.same (p : Bits E t h X) (q : Bits E t h Y) (fit : u ≤ 2^k) :
    Wire E t (h+4+k) (fun x => EqBits (X x) (Y x)) :=
  Wires.all fit (fun i => p.equal q i)

theorem Bits.off (p : Bits E t h X) (i) :
    Wire E t (h+1) (fun x => X x i = false) := by
  apply (p i).neg.congr
  intro x
  cases X x i
  · exact ⟨fun _ => rfl,fun _ e => Bool.noConfusion e⟩
  exact ⟨fun n => (n rfl).elim,fun e => Bool.noConfusion e⟩

def cmp (h k : Nat) := h+7+k+4+k+2

theorem Bits.lex (p : Bits E t h X) (q : Bits E t h Y) (fit : u ≤ 2^k) :
    Wire E t (cmp h k) (fun x => Lex (X x) (Y x)) := by
  have init (i : Fin u) (j : Fin u) :=
    (Wires.fixed E t (h+3) (j.val < i.val)).imp (p.equal q j)
  have tests (i : Fin u) := ((Wires.all fit (init i)).and3
    (((p.off i).bump 6).bump k) (((q i).bump 7).bump k)).bump 2
  exact Wires.any fit tests

theorem Bits.keep {D : Ω → Nat} {ι : ∀ x, Fin q → Fin (D x)} {σ : ∀ x, Fin (D x) → Vec u}
    (fit : u ≤ 2^k) (few : q ≤ 2^k) (unique : ∀ x, Exact (σ x))
    (bits : ∀ i, Bits E t h (fun x => σ x (ι x i))) (i : Fin q) :
    Wire E t (cmp h k) (fun x => Keep (ι x) i) := by
  have cmp_eq (j : Fin q) : Wire E t (h+7+k) (fun x => ι x j = ι x i) := by
    apply (((bits j).bump 3).same ((bits i).bump 3) fit).congr
    intro x
    constructor
    · exact unique x _ _
    intro e z
    rw [e]
  apply ((Readout.first_test few cmp_eq i).bump 1).congr
  exact fun _ => ⟨fun p => p.2,fun p => ⟨rfl,p⟩⟩

end

section

/-! ## Reading canonical point and probe tables from simultaneous bit tests -/

set_option genInjectivity false in
structure Scene (q u a : Nat) where
  d : Nat
  key : Fin d → Vec u
  exact : Exact key
  point : Fin q → Fin d
  cover : ∀ i, ∃ j, point j = i
  target : Fin d → Fin d
  probe : Fin d → Fin a → Fin a

def Scene.edge (X : Scene q u a) (i j : Nat) :=
  ∃ z, rank X.key z = i ∧ rank X.key (X.target z) = j

def Scene.moves (X : Scene q u a) (i : Nat) (y z : Fin a) :=
  ∃ x, rank X.key x = i ∧ X.probe x y = z

def countDepth (h k : Nat) := cmp h k+1+42*k+13
def depth (h k : Nat) := countDepth h k+1+k+2

theorem below (h k) : h ≤ countDepth h k := by
  unfold countDepth cmp
  repeat' first | exact Nat.le_refl _ | apply Nat.le_trans _ (Nat.le_add_right _ _)

structure Input (E : Ω → Env l) (t h : Nat) (X : Ω → Scene q u a) : Prop where
  start : ∀ i, Bits E t h (fun x => (X x).key ((X x).point i))
  next : ∀ i, Bits E t h (fun x => (X x).key ((X x).target ((X x).point i)))
  probe : ∀ i y z, Wire E t h (fun x => (X x).probe ((X x).point i) y = z)

structure Output (E : Ω → Env l) (t h : Nat) (X : Ω → Scene q u a) : Prop where
  index : ∀ i j, Wire E t h (fun x => rank (X x).key ((X x).point i) = j)
  edge : ∀ i j, Wire E t h (fun x => (X x).edge i j)
  moves : ∀ i y z, Wire E t h (fun x => (X x).moves i y z)

variable {X : Ω → Scene q u a}

theorem Input.rank_at (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k)
    (dest : ∀ x, Fin (X x).d) (bits : Bits E t h (fun x => (X x).key (dest x))) (j : Nat) :
    Wire E t (countDepth h k) (fun x => rank (X x).key (dest x) = j) := by
  have before (i : Fin q) : Wire E t (cmp h k+1)
      (fun x => Before (X x).key (X x).point (dest x) i) :=
    (Bits.keep (ι:=fun x => (X x).point) fit few (fun x => (X x).exact) p.start i).both
      ((p.start i).lex bits fit)
  apply (Wires.exact_count few before (fun x => beforeDec _ _ _) j).congr
  intro x
  have eq := count_before (X x).cover (X x).key (dest x)
  exact ⟨fun e => eq.symm.trans e,fun e => eq.trans e⟩

theorem Input.read (p : Input E t h X) (fit : u ≤ 2^k) (few : q ≤ 2^k) :
    Output E t (depth h k) X := by
  have src (i j) := p.rank_at fit few (fun x => (X x).point i) (p.start i) j
  have dst (i j) := p.rank_at fit few (fun x => (X x).target ((X x).point i)) (p.next i) j
  refine ⟨fun i j => (((src i j).bump 1).bump k).bump 2,?_,?_⟩
  · intro i j
    apply (Wires.any few (fun z => (src z i).both (dst z j))).congr
    intro x
    constructor
    · exact fun ⟨z,e⟩ => ⟨_,e⟩
    rintro ⟨z,e⟩
    obtain ⟨r,rfl⟩ := (X x).cover z
    exact ⟨r,e⟩
  intro i y z
  apply (Wires.any few (fun r => (src r i).both ((p.probe r y z).mono (below h k)))).congr
  intro x
  constructor
  · exact fun ⟨r,e⟩ => ⟨_,e⟩
  rintro ⟨v,e⟩
  obtain ⟨r,rfl⟩ := (X x).cover v
  exact ⟨r,e⟩

end

section
variable {A : Action G d} {σ : Fin n → Fin d → Fin m → Fin m} {P : Fin a → Fin m} {g : Fin n}

/-! ## The right action on coordinates and the induced permutations of probes -/

def target (A : Action G d) (g : Fin n) (i : Fin d) := A.act (G.inv g) i

theorem target_cancel (A : Action G d) (g i) : A.act g (target A g i) = i := by
  rw [target,← A.mul,G.mul_inv,A.one]

theorem target_mul (A : Action G d) (g h i) :
    target A (G.mul g h) i = target A h (target A g i) := by
  rw [target,inv_mul_rev,A.mul]
  rfl

theorem target_one (A : Action G d) (i) : target A G.one i = i := by
  have e := target_cancel A G.one i
  rwa [A.one] at e

theorem target_perm (A : Action G d) (g) : Injective (target A g) := A.inj _

def frame (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m) (g i) :=
  σ g (target A g i)

theorem frame_auto (p : Wreath G T A σ) (g i) : Outer.Auto T (frame A σ g i) :=
  p.auto _ _

theorem frame_eq (law : Realizes G H T π A σ) (g i x) (hx : H x) :
    π i (conjugate G g x) = frame A σ g i (π (target A g i) x) := by
  have e := law g (target A g i) x hx
  rw [target_cancel] at e
  exact e.symm

theorem frame_mul (p : Wreath G T A σ) (g h i z) :
    frame A σ (G.mul g h) i z = frame A σ g i (frame A σ h (target A g i) z) := by
  unfold frame
  rw [target_mul,p.mul,target_cancel]

structure Response (A : Action G d) (σ : Fin n → Fin d → Fin m → Fin m) (P : Fin a → Fin m)
    (g : Fin n) (ρ : Fin d → Fin a → Fin a) : Prop where
  value : ∀ i y, P (ρ i y) = frame A σ g i (P y)
  inj : ∀ i, Injective (ρ i)
  onto : ∀ i y, ∃ z, ρ i z = y

theorem response (p : Wreath G T A σ) (hp : ∀ i j, P i = P j → i = j)
    (inv : ClassicalData.Invariant T P) (g) : ∃ ρ, Response A σ P g ρ := by
  obtain ⟨ρ,eq⟩ := CosetWords.finite_selection (fun i (u : Fin a → Fin a) =>
    ∀ y, P (u y) = frame A σ g i (P y))
    (fun i => CosetWords.finite_selection _ (inv _ (frame_auto p g i)))
  have inj (i) : Injective (ρ i) := by
    intro y z e
    apply hp
    apply (frame_auto p g i).inj
    rw [← eq,← eq,e]
  exact ⟨ρ,eq,inj,fun i => Natural.onto_of_inj (inj i)⟩

end

section
open LevelNames (conjugator conjugator_eval reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}

/-! ## Words at the source and the destination, with probe names in the source frame -/

theorem carry (norm : NormalIn G Whole H) {z : SignedWord b}
    (hz : Inside G S H z) (v : SignedWord b) : Inside G S H (conjugator v z) := by
  rw [Inside,conjugator_eval]
  exact norm.stable _ trivial _ hz

theorem cost (v z : SignedWord b) : (conjugator v z).length = v.length+z.length+v.length := by
  rw [conjugator,List.length_append,List.length_append,CosetWords.inverse_length]

theorem carry_short (norm : NormalIn G Whole H) {z v : SignedWord b}
    (hz : Short G S H t z) (hv : v.length ≤ u) :
    Short G S H (u+t+u) (conjugator v z) := by
  refine ⟨carry norm hz.1 _,?_⟩
  rw [cost]
  exact Nat.add_le_add (Nat.add_le_add hv hz.2) hv

set_option genInjectivity false in
structure View (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop) (T : FinGroup m)
    (W : Fin q → SignedWord b) (V : SignedWord b) (D : Fin a → SignedWord b)
    (P : Fin a → Fin m) where
  d : Nat
  label : Fin d → Fin n → Fin m
  coords : Coordinates G H T label
  A : Action G d
  σ : Fin n → Fin d → Fin m → Fin m
  wreath : Wreath G T A σ
  law : Realizes G H T label A σ
  origin : Fin d
  reach : ∀ i, ∃ j, target A (evalWord G S (W j)) origin = i
  fixed : ∀ i y, label i (evalWord G S (D y)) = P y
  probe : Fin d → Fin a → Fin a
  resp : Response A σ P (evalWord G S V) probe

variable (x : View G S H T W V D P)

def View.src (v) := target x.A (evalWord G S v) x.origin
def View.dst := target x.A (evalWord G S V)
def View.twist (v) := frame x.A x.σ (evalWord G S v) x.origin
def View.read (v z) := x.label x.origin (evalWord G S (conjugator v z))
def View.list (Z : Fin r → SignedWord b) (v) := reading G S (x.label (x.src v)) Z
def View.env (U : Fin l → SignedWord b) : Env l :=
  ⟨m,T,reading G S (x.label x.origin) U⟩

theorem View.src_id : x.src [] = x.origin := target_one _ _

theorem View.append (w) : x.src (w ++ V) = x.dst (x.src w) := by
  rw [View.src,CosetWords.eval_append,target_mul]
  rfl

theorem View.auto (v) : Outer.Auto T (x.twist v) := frame_auto x.wreath _ _

theorem View.at_source (v) {z} (hz : Inside G S H z) :
    x.read v z = x.twist v (x.label (x.src v) (evalWord G S z)) := by
  rw [View.read,conjugator_eval]
  exact frame_eq x.law _ _ _ hz

theorem View.value (i y) (hy : Inside G S H (D y)) :
    x.label i (evalWord G S (conjugator V (D y))) = P (x.probe i y) := by
  rw [conjugator_eval,frame_eq x.law _ _ _ hy,x.fixed,x.resp.value]

theorem View.probe_read (v y) (hy : Inside G S H (D y)) :
    x.read (v ++ V) (D y) = x.twist v (P (x.probe (x.src v) y)) := by
  rw [View.read,conjugator_eval,CosetWords.eval_append,SWP.conjugate_mul,
    ← conjugator_eval,frame_eq x.law _ _ _ (carry x.coords.normal hy V),x.value _ _ hy]
  rfl

end

end SWP.EdgeRead
