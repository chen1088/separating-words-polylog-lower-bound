import SWP.S07OrbitRouting.Routing.LastTree

/-! # Positive blocks with a distinguished first variant -/

namespace SWP.Prepare
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Variant Balanced diff)
open SWP.LastTree (Top Response Solution)
open SWP.Affine (gp)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Interval (move)
open SWP.ReadingShift (Reading Automorphism singleton Vector)
open SWP.ReadingInterval (Spells product)
open SWP.WordMerge (copies count)
variable {a b c d e f h k l m n p q r s t u v w K H N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {Z : Keys O q} {x y : Fin r}
  {A sel : Fin q → Prop} {U : Dictionary 2 b} {P V W P₀ P₁ V₀ V₁ : PositiveWord b} {g z : Fin n}
  {i j : Int} {req : Fin N → ∀ x, Fin (O x).m}

theorem expand_add (U : Dictionary a b) (P V) :
    expand U (P++V) = expand U P ++ expand U V := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    change U i ++ expand U (p++V) = (U i ++ expand U p) ++ expand U V
    rw [ih,Transport.assoc]

theorem join (a : ExtraCalls.Balanced P₀ V₀) (b : ExtraCalls.Balanced P₁ V₁) :
    ExtraCalls.Balanced (P₀++P₁) (V₀++V₁) := by
  intro i
  unfold count
  rw [WordMerge.weight_append,WordMerge.weight_append]
  change count i P₀ + count i P₁ = count i V₀ + count i V₁
  rw [a,b]

theorem prefix_eq (P V : PositiveWord b) (len : P.length = V.length)
    {W Y : PositiveWord b} (e : P++W = V++Y) : P = V := by
  induction P generalizing V with
  | nil =>
    cases V with
    | nil => rfl
    | cons _ _ => exact (Nat.noConfusion len)
  | cons i p ih =>
    cases V with
    | nil => exact (Nat.noConfusion len)
    | cons j v =>
      have h := List.cons.inj e
      rw [h.1,ih v (Nat.succ.inj len) h.2]

theorem distinct (a : Variant U P₀ V₀) (b : ExtraCalls.Balanced P₁ V₁) :
    Variant U (P₀++P₁) (V₀++V₁) := by
  refine ⟨join a.1 b,?_⟩
  intro e
  rw [expand_add,expand_add] at e
  exact a.2 (prefix_eq _ _ (a.1.width _) e)

theorem block (V : PositiveWord b) (l m) :
    copies V (l+m) = copies V l ++ copies V m := by
  induction m with
  | zero => exact (Transport.tail _).symm
  | succ m ih =>
    change copies V (l+m) ++ V = copies V l ++ (copies V m ++ V)
    rw [ih,Transport.assoc]

theorem value (G : FinGroup n) (S : Fin b → Fin n) (V m) :
    evalPositive G S (copies V m) = gp G (evalPositive G S V) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies,word_eval_append,ih,gp]

theorem difference (G : FinGroup n) (S : Fin b → Fin n) (P₀ V₀ P₁ V₁) :
    diff G S (P₀++P₁) (V₀++V₁) =
    G.mul (diff G S P₀ V₀) (conjugate G (evalPositive G S V₀) (diff G S P₁ V₁)) := by
  unfold diff conjugate
  rw [word_eval_append,word_eval_append,inv_mul_rev,G.mul_assoc (evalPositive G S P₀)
    (G.inv _),← G.mul_assoc (G.inv _),← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul]
  rw [G.mul_assoc,G.mul_assoc]

section
open SWP.Interval (power power_add)
open Mixed (power_move power_neg neg)

/-! ## Signed virtual times and both endpoint conventions -/

def atTime (G : FinGroup n) (g : Fin n) (i : Int) (x : Fin n) :=
  conjugate G (power G g i) x

def changeAt (G : FinGroup n) (S : Fin b → Fin n) (V : PositiveWord b)
    (i : Int) (P : PositiveWord b) (l : Nat) :=
  atTime G (evalPositive G S V) i (diff G S P (copies V l))

theorem shifted (G : FinGroup n) (S : Fin b → Fin n) (V i P₀ P₁ l m) :
    changeAt G S V i (P₀++P₁) (l+m) =
      G.mul (changeAt G S V i P₀ l) (changeAt G S V (move i l) P₁ m) := by
  unfold changeAt atTime
  rw [block,difference,conjugate_product,power_move,conjugate_mul,value]

theorem image {π : Fin n → Fin m} (ep : SimpleQuotients.Epi G T π) (g i z) :
    π (atTime G g i z) = atTime T (π g) i (π z) := by
  unfold atTime
  rw [ep.conj]
  have h : π (power G g i) = power T (π g) i := by
    cases i with
    | ofNat k => exact Successive.epi_power ep g k
    | negSucc k => rw [power,power,ep.inv,Successive.epi_power ep]
  rw [h]

inductive End where
  | left
  | right

def beginAt : End → Nat → Int
  | .left,_ => 0
  | .right,l => neg l

def compareAt (G : FinGroup n) (S : Fin b → Fin n) (P V : PositiveWord b) : End → Fin n
  | .left => diff G S P V
  | .right => G.mul (G.inv (evalPositive G S V)) (evalPositive G S P)

theorem collect (G : FinGroup n) (S : Fin b → Fin n) (V P l) (side : End) :
    changeAt G S V (beginAt side l) P l = compareAt G S P (copies V l) side := by
  cases side with
  | left => exact conjugate_one G _
  | right =>
    unfold changeAt atTime
    rw [beginAt,power_neg,← value G S V,compareAt,diff,conjugate,inv_inv,
      G.mul_assoc,G.mul_assoc,G.inv_mul,G.mul_one]

end

section
variable {want want₀ want₁ : ∀ x, Fin (O x).m} {side : End}

/-! ## Composition and transport preserve every unselected test -/

def blank (O : Fin r → Orbit G steps) := fun x => (O x).A.one

def combine (O : Fin r → Orbit G steps) (a b : ∀ x, Fin (O x).m) :=
  fun x => (O x).A.mul (a x) (b x)

def virtual (O : Fin r → Orbit G steps) (g : Fin n) (i : Int)
    (z : ∀ x, Fin (O x).m) := fun x => atTime (O x).A ((O x).ψ g) i (z x)

theorem again (a : Response Z A sel want g) (equal : ∀ x, sel (Z.key x) → want x = want₁ x) :
    Response Z A sel want₁ g :=
  ⟨fun x m => (a.selected x m).trans (equal x m),a.rest,a.auxiliary⟩

theorem together (a : Response Z A sel want₀ g) (b : Response Z A sel want₁ z) :
    Response Z A sel (combine O want₀ want₁) (G.mul g z) := by
  constructor
  · intro x h
    rw [(O x).node.action.map_mul,a.selected _ h,b.selected _ h]; rfl
  · intro x h no
    rw [(O x).node.action.map_mul,a.rest _ h no,b.rest _ h no,(O x).A.one_mul]
  intro x j ok c
  have norm := (OrbitTests.test_normal (O x).node.action steps j).2.2.2.1
  exact norm.group.2.1 _ _ (a.auxiliary _ _ ok c) (b.auxiliary _ _ ok c)

theorem shifted_response (a : Response Z A sel want z) (g i) :
    Response Z A sel (virtual O g i want) (atTime G g i z) := by
  constructor
  · intro x h
    rw [image (O x).node.action,a.selected _ h]; rfl
  · intro x h no
    rw [image (O x).node.action,a.rest _ h no,atTime,conjugate_identity]
  intro x j ok c
  have norm := (OrbitTests.test_normal (O x).node.action steps j).2.2.2.1
  exact norm.stable _ trivial _ (a.auxiliary _ _ ok c)

structure Block (Z : Keys O q) (A : Fin q → Prop) (S : Fin b → Fin n)
    (V : PositiveWord b) (i : Int) (l : Nat) (P : PositiveWord b)
    (want : ∀ x, Fin (O x).m) : Prop where
  balance : ExtraCalls.Balanced P (copies V l)
  reads : Response Z A (Top Z A) want (changeAt G S V i P l)

theorem Block.map (a : Block Z A S V i l P want)
    (h : ∀ x, Top Z A (Z.key x) → want x = want₁ x) :
    Block Z A S V i l P want₁ := ⟨a.balance,again a.reads h⟩

theorem Block.seq (p : Block Z A S V i l P₀ want₀)
    (q : Block Z A S V (move i l) m P₁ want₁) :
    Block Z A S V i (l+m) (P₀++P₁) (combine O want₀ want₁) := by
  constructor
  · rw [block]; exact join p.balance q.balance
  rw [shifted]
  exact together p.reads q.reads

theorem idle (Z : Keys O q) (A) (S : Fin b → Fin n) (V i l) :
    Block Z A S V i l (copies V l) (blank O) := by
  refine ⟨fun _ => rfl,?_⟩
  unfold changeAt diff atTime
  rw [G.mul_inv,conjugate_identity]
  exact ⟨fun x _ => (O x).node.action.one,fun x _ _ => (O x).node.action.one,
    fun x j _ _ => (OrbitTests.test_normal (O x).node.action steps j).2.2.2.1.group.1⟩

theorem request (sol : Solution S U Z A req V) (i : Int) (u : Fin N) :
    ∃ P, Variant U P V ∧ Block Z A S V i 1 P (virtual O (evalPositive G S V) i (req u)) := by
  obtain ⟨P,v,a⟩ := sol u
  exact ⟨P,v,v.1,shifted_response a _ _⟩

end

section
open SWP.Interval (power power_add)
open Mixed (power_move power_neg neg)

/-! ## Uniform moving-singleton input, including the disabled case -/

/- A labelled product inside one constituent. Only a homomorphism is needed,
so a missing point, wrong model or disabled record can use the trivial map. -/
set_option genInjectivity false in
structure View (G : FinGroup n) (T : FinGroup m) (K : Nat) where
  d : Nat
  bound : d ≤ K
  u : Fin d
  put : Vector m d → Fin n
  same : ∀ x y, (∀ j, x j = y j) → put x = put y
  one : put (fun _ => T.one) = G.one
  mul : ∀ x y, put (fun j => T.mul (x j) (y j)) = G.mul (put x) (put y)
  act : Fin n → Vector m d → Vector m d
  auto : ∀ g, Automorphism T (act g)
  comp : ∀ g h x i, act (G.mul g h) x i = act g (act h x) i
  equiv : ∀ g x, put (act g x) = conjugate G g (put x)

namespace View
variable (X : View G T K)

def disabled (G : FinGroup n) (T : FinGroup m) (pos : 0 < K) : View G T K where
  d := 1
  bound := pos
  u := ⟨0,by decide⟩
  put _ := G.one
  same _ _ _ := rfl
  one := rfl
  mul _ _ := (G.one_mul _).symm
  act _ x := x
  auto _ := ⟨fun _ _ _ => rfl,fun _ _ h => h,id,fun _ _ => rfl,fun _ _ => rfl⟩
  comp _ _ _ _ := rfl
  equiv g _ := (conjugate_identity G g).symm

def entry (z) := X.put (singleton T X.u z)

theorem unit : X.entry T.one = G.one := by
  apply Eq.trans _ X.one
  apply X.same
  intro j
  unfold ReadingShift.singleton
  by_cases h : j = X.u
  · rw [ite_eq_left h]
  rw [ite_eq_right h]

theorem times (a b) : X.entry (T.mul a b) = G.mul (X.entry a) (X.entry b) := by
  unfold entry
  rw [← X.mul]
  apply X.same
  intro j
  unfold ReadingShift.singleton
  by_cases h : j = X.u
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,T.one_mul]

theorem inverse (a) : X.entry (T.inv a) = G.inv (X.entry a) := by
  have h := X.times (T.inv a) a
  rw [T.inv_mul,X.unit] at h
  rw [← G.one_mul (G.inv _),h,G.mul_assoc,G.mul_inv,G.mul_one]

def row (g : Fin n) (i : Int) (z : Fin m) := X.act (power G g i) (singleton T X.u z)

theorem reading (g) (j : Fin X.d) :
    Reading T id K (fun i z => X.row g i z j) := by
  refine ⟨X.d,X.bound,X.u,j,X.act g,X.auto _,fun i => X.act (power G g i),
    fun _ => X.auto _,?_,fun _ _ => rfl⟩
  intro i x j
  change X.act (power G g (i+1)) x j = _
  rw [power_add,X.comp]

theorem put_row (g i z) : X.put (X.row g i z) = atTime G g i (X.entry z) :=
  X.equiv _ _

end View

end

section
variable {D : Fin m → Prop} {f₀ : Fin m → Fin n} {X : View G T K}

/-! ## The 6.20 interval acts on all outputs with the same choices -/

def run (G : FinGroup n) (g : Fin n) (f : Fin m → Fin n) (i : Int) (l : Nat)
    (w : Fin l → Fin m) :=
  product G i (fun t z => atTime G g t (f z)) l w

def Coordinates (X : View G T K) (f : Fin m → Fin n) (D : Fin m → Prop) :=
  ∀ z, D z → f z = X.entry z

def reads (X : View G T K) (g : Fin n) (i : Int) (l : Nat) (w : Fin l → Fin m) :=
  fun j => product T i (fun t z => X.row g t z j) l w

theorem assemble (p : Coordinates X f₀ D) {w : Fin l → Fin m} (live : ∀ j, D (w j))
    (g : Fin n) (i) : run G g f₀ i l w = X.put (reads X g i l w) := by
  induction l with
  | zero => exact X.one.symm
  | succ l ih =>
    let v : Fin l → Fin m := fun j => w j.castSucc
    change G.mul (run G g f₀ i l v) (atTime G g (move i l) (f₀ (w (Fin.last l)))) =
      X.put (fun j => T.mul (reads X g i l v j) (X.row g (move i l) (w (Fin.last l)) j))
    rw [ih (w:=v) (fun j => live j.castSucc),X.mul,X.put_row,p _ (live _)]

/-- The choices are made once before the constituent, output coordinate,
reference, missing point and record bit are known. -/
theorem common (spell : Spells T D K H) (fit : H ≤ l) (i j : Int) (a : Fin m) (h : D a) :
    ∃ w : Fin l → Fin m, (∀ t, D (w t)) ∧ ∀ {n : Nat} {G : FinGroup n}
      (X : View G T K) (f : Fin m → Fin n), Coordinates X f D → ∀ g,
        run G g f i l w = atTime G g j (X.entry a) := by
  obtain ⟨w,live,answer⟩ := spell _ fit i j _ h
  refine ⟨w,live,?_⟩
  intro n G X f p g
  rw [assemble p live,← X.put_row]
  exact X.same _ _ (fun v => answer _ (X.reading _ v))

end

section
variable {want want₀ want₁ : ∀ x, Fin (O x).m} {side : End}

/-! ## One positive block for either sign of a virtual reading -/

def asked (O : Fin r → Orbit G steps) (req : Fin N → ∀ x, Fin (O x).m)
    (p : Fin m → Fin N) (g : Fin n) (i : Int) (l : Nat) (w : Fin l → Fin m) :=
  fun x => run (O x).A ((O x).ψ g) (fun z => req (p z) x) i l w

theorem sequence (sol : Solution S U Z A req V) (i : Int) (p : Fin m → Fin N)
    (w : Fin l → Fin m) :
    ∃ P, Block Z A S V i l P (asked O req p (evalPositive G S V) i l w) := by
  induction l with
  | zero => exact ⟨_,idle Z A S V i 0⟩
  | succ l ih =>
    obtain ⟨P,h⟩ := ih (fun j => w j.castSucc)
    obtain ⟨Q,_,e⟩ := request sol (move i l) (p (w (Fin.last l)))
    exact ⟨_,h.seq e⟩

def Mobile (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (H : Nat) (u : Fin N) :=
  ∃ m, ∃ T : FinGroup m, ∃ D : Fin m → Prop, ∃ K, ∃ p : Fin m → Fin N, ∃ z,
    FiniteSubgroup T D ∧ D z ∧ p z = u ∧ Spells T D K H ∧
      ∀ x, Top Z A (Z.key x) → ∃ X : View (O x).A T K, Coordinates X (fun y => req (p y) x) D

def sign (G : FinGroup n) (positive : Bool) (g : Fin n) := if positive then g else G.inv g

theorem sign_mem {D : Fin n → Prop} (grp : FiniteSubgroup G D) (hz : D z)
    (s : Bool) : D (sign G s z) := by
  cases s with
  | false => exact grp.2.2 _ hz
  | true => exact hz

theorem signed_entry (X : View G T K) (s : Bool) (z : Fin m) :
    X.entry (sign T s z) = sign G s (X.entry z) := by
  cases s with
  | false => exact X.inverse _
  | true => rfl

theorem at_sign (G : FinGroup n) (s : Bool) (g i z) :
    atTime G g i (sign G s z) = sign G s (atTime G g i z) := by
  cases s with
  | false => exact conjugate_inverse G _ _
  | true => rfl

theorem Mobile.emit {u : Fin N} (h : Mobile Z A req H u)
    (sol : Solution S U Z A req V) (long : H ≤ l) (i j : Int) (s : Bool) :
    ∃ P, Block Z A S V i l P
      (fun x => sign (O x).A s (virtual O (evalPositive G S V) j (req u) x)) := by
  obtain ⟨m,T,D,K,p,z,grp,hz,rfl,spell,views⟩ := h
  obtain ⟨w,_,answer⟩ := common spell long i j _ (sign_mem grp hz s)
  obtain ⟨P,b⟩ := sequence sol i p w
  refine ⟨P,b.map ?_⟩
  intro x a
  obtain ⟨X,rep⟩ := views _ a
  unfold asked virtual
  rw [answer X _ rep,signed_entry,at_sign,← rep z hz]

end

end SWP.Prepare
