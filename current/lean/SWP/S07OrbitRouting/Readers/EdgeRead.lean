import SWP.S07OrbitRouting.Readers.EdgeReadWords

/-! # Applying the universal walks of 6.21 in the right action -/

namespace SWP.EdgeRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Signature (Vec)
open SWP.Support (Action)
open SWP.CosetWords (Whole)
variable {a b c d e f h i j k l m n q r s t u v w C L Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {H : Fin n → Prop} {Ω : Type}
open LevelNames (reading Inside Short)
variable {W : Fin q → SignedWord b} {Z : Fin r → SignedWord b} {Y : Fin c → SignedWord b}
  {V : SignedWord b} {D : Fin a → SignedWord b} {P : Fin a → Fin m} {U : Fin l → SignedWord b}
  {code : Fin m → Vec w}

section
open Transport (Reach trials horizon)

def arrows (A : Action G d) (S : Fin b → Fin n) : Transport.Table b d :=
  fun i => target A (S i)

theorem reach_word (A : Action G d) (S : Fin b → Fin n) (w : SignedWord b)
    (i j) (p : Reach (arrows A S) i j) : Reach (arrows A S) i (target A (evalWord G S w) j) := by
  induction w generalizing j with
  | nil =>
    rw [evalWord,target_one]
    exact p
  | cons z w ih =>
    obtain ⟨x,e⟩ := z
    rw [evalWord_cons,target_mul]
    apply ih
    cases e
    · apply Reach.back x
      change Reach _ _ (A.act (G.inv (S x)) (A.act (G.inv (G.inv (S x))) j))
      rw [inv_inv,← A.mul,G.inv_mul,A.one]
      exact p
    exact Reach.step x p

def forward (w : PositiveWord b) : SignedWord b := w.map (fun i => (i,true))

theorem run_eq (A : Action G d) (S : Fin b → Fin n) (w : PositiveWord b) (i) :
    target A (evalWord G S (forward w)) i = Transport.run (arrows A S) i w := by
  induction w generalizing i with
  | nil => exact target_one _ _
  | cons x w ih =>
    change target A (G.mul (S x) (evalWord G S (forward w))) i = _
    rw [target_mul,ih]
    rfl

def Generated (G : FinGroup n) (S : Fin b → Fin n) :=
  ∀ g, ∃ w, evalWord G S w = g

def Visits (b L : Nat) (W : Fin q → SignedWord b) :=
  ∀ {n d} {G : FinGroup n} (A : Action G d) {S : Fin b → Fin n}, d ≤ L →
    Generated G S → Blocks.Transitive A → ∀ i j, ∃ r, target A (evalWord G S (W r)) i = j

theorem walks (b : Nat) (pos : 0 < L) :
    ∃ W : Fin (trials b L+1) → SignedWord b, Visits b L W ∧ (∃ i, W i = []) ∧
      ∀ i, (W i).length ≤ horizon b L := by
  obtain ⟨ws,len,short,visits⟩ := Transport.transports b pos
  obtain ⟨R,mem,all⟩ := AltInvert.index ws len
  let W := Coord.extend (fun i => forward (R i)) []
  refine ⟨W,?_,⟨_,Coord.extend_last _ _⟩,?_⟩
  · intro n d G A S le gen tr i j
    obtain ⟨g,e⟩ := tr j i
    obtain ⟨v,rfl⟩ := gen g
    have eq : target A (evalWord G S v) i = j := by
      rw [← e,target,← A.mul,G.inv_mul,A.one]
    have p := reach_word A S v i i .start
    rw [eq] at p
    obtain ⟨w,h,f⟩ := visits d (arrows A S) le (fun i => target_perm A _) i j p
    obtain ⟨r,rfl⟩ := all w h
    refine ⟨r.castSucc,?_⟩
    rw [show W r.castSucc = forward (R r) from Coord.extend_old _ _ _,run_eq,f]
  intro i
  rcases Coord.split i with e | ⟨r,e⟩
  · rw [e,show W (Fin.last _) = [] from Coord.extend_last _ _]
    exact Nat.zero_le _
  rw [e,show W r.castSucc = forward (R r) from Coord.extend_old _ _ _,forward,
    List.length_map]
  exact Nat.le_of_lt (short _ (mem r))

end

section
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}
open CosetReader (Separates)

/-! ## Uniform readings over every coordinate and every modelled orbit of the chosen type -/

def Joint (x : View G S H T W V D P) (Y : Fin c → SignedWord b) :=
  ∀ i j z, H z → ∃ p, x.label i (evalWord G S (CosetWords.lift Y p)) = x.label i z ∧
    x.label j (evalWord G S (CosetWords.lift Y p)) = x.label j z

theorem View.from_pair (x : View G S H T W V D P) (valid : ∀ i, Inside G S H (Y i))
    (pair : Joint x Y) : x.distinguishes Y := by
  intro i j h
  apply x.coords.distinct
  intro z hz
  obtain ⟨p,pi,pj⟩ := pair i j z hz
  have eval (r) := (LevelNames.project x.coords.normal.group (x.coords.onto r).mul valid p).2
  rw [← pi,← pj,eval i,eval j,Enlarge.same T h]

structure Lists (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (W : Fin q → SignedWord b) (V : SignedWord b) (Z : Fin r → SignedWord b)
    (Y : Fin c → SignedWord b) (D : Fin a → SignedWord b) (P : Fin a → Fin m)
    (u e t : Nat) : Prop where
  normal : NormalIn G Whole H
  walk : ∀ i, (W i).length ≤ u
  step : V.length ≤ e
  list : ∀ i, Short G S H t (Z i)
  sig : ∀ i, Short G S H t (Y i)
  names : ∀ i, Short G S H t (D i)
  probes : ∀ i j, P i = P j → i = j

theorem Lists.unique (p : Lists G S H W V Z Y D P u e t)
    (X : Ω → View G S H T W V D P) (gen : ∀ x, Joint (X x) Y) : ∀ x, (X x).distinguishes Y :=
  fun x => (X x).from_pair (fun j => (p.sig j).1) (gen x)

def Fits (q w c k : Nat) := q ≤ 2^k ∧ w ≤ 2^k ∧ w*c ≤ 2^k

theorem family (p : Lists G S H W V Z Y D P u e t) (gen : ∀ x, Joint (X x) Y)
    (sep : Separates code)
    (fit : Fits q w c k) (decode : ∀ {l} (U : Fin l → SignedWord b), Decode X U Z code s h) :
    Readable X (s*price u e t) (readDepth h k) (tables X sep (p.unique X gen)) := by
  obtain ⟨l,U,all⟩ := supply W V Z Y D
  exact signed p.normal.group (all.short p.normal p.walk p.step p.list p.sig p.names)
    (table_read all (decode U) (fun i => (p.list i).1) (fun i => (p.sig i).1)
      (fun i => (p.names i).1) sep p.probes fit.2.1 fit.2.2 fit.1 (p.unique X gen))

variable {ord : Fin f → Nat} {M₀ : ∀ i, FinGroup (ord i)} {o : Fin f}

end

section
variable {X : Ω → View G S H T W V D P} {v z : SignedWord b}
open CosetReader (Separates)
variable {ord : Fin f → Nat} {M₀ : ∀ i, FinGroup (ord i)} {o : Fin f}

/-! ## Lemma 7.20. Canonically indexed edges and probe actions read from one coordinate -/

def digit (bits : Fin Q → Vec j) (le : m ≤ Q) (z : Fin m) := bits (OrbitCodes.lift le z)

theorem digit_exact {bits : Fin Q → Vec j} (p : Separates bits) (le : m ≤ Q) :
    Separates (digit bits le) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val Q) (p _ _ h))

/-- First choose the reader and a common binary alphabet. The same code
is then used in every orbit of a model and for every action word. -/
theorem order_family (models : Readout.Models M₀ Q) (size : Q ≤ 2^j) (fit : r ≤ 2^j) :
    ∃ C : Readout.Circuit r f Q, ∃ bits : Fin Q → Vec j, ∃ sep : Separates bits,
      C.Small (9*j+17) ∧ C.Reads M₀ ∧ C.Canonical M₀ ∧
      ∀ {n b c a q u e t k} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
        {W : Fin q → SignedWord b} {V : SignedWord b} {D : Fin a → SignedWord b}
        {Y : Fin c → SignedWord b} {Z : Fin r → SignedWord b} {Ω : Type}
        (o : Fin f) (T : FinGroup (ord o)) (P : Fin a → Fin (ord o))
        (X : Ω → View G S H T W V D P)
        (p : Lists G S H W V Z Y D P u e t) (gen : ∀ x, Joint (X x) Y) (le : ord o ≤ Q),
        (∀ x i, C.Labels M₀ T (reading G S ((X x).label i) Z) o id) →
        Fits q j c k →
        Readable X ((Q+Q)*price u e t) (readDepth (9*j+17+1+1+j+2) k)
          (tables X (digit_exact sep le) (p.unique X gen)) := by
  obtain ⟨C,small,reads,can⟩ := Readout.order models size fit
  obtain ⟨bits,sep⟩ := CosetReader.digits size
  refine ⟨C,bits,sep,small,reads,can,?_⟩
  intro n b c a q u e t k G S H W V D Y Z Ω o T P X p gen le labels widths
  apply family p gen _ widths
  intro l U v
  exact order_reads small (fun x => labels x ((X x).src v)) le (digit bits le) size

end

end SWP.EdgeRead
