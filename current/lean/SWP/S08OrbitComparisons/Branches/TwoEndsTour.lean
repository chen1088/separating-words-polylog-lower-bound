import SWP.S08OrbitComparisons.Branches.Boundary

/-! # Transitivity after inserting the empty spacer -/

namespace SWP.TwoEnds
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target target_mul target_one arrows Generated)
open SWP.Boundary (Book Network Stops Known)
open SWP.Support (Action)
open SWP.Transport (Reach)
variable {a b c d e f h k l m n p q r s t u v B K H M N : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {D : Fin c → Fin n} {A : Action G d} {σ : Fin n → Fin d → Fin m → Fin m}
  {Y : Fin a → Fin m} {g z : Fin n} {ι Ω : Type} {I : Ω → ι → Bool} {i j : Fin d} {x y : Fin a}
  {W : Fin c → PositiveWord b} {P V Z : PositiveWord b} {w w₁ : PositiveWord c} {side : Bool}

def orient (G : FinGroup n) (side : Bool) (g : Fin n) :=
  if side then g else G.inv g

def letters (G : FinGroup n) (g : Fin n) (D : Fin c → Fin n) (side : Bool) (i : Fin c) :=
  G.mul (orient G side g) (orient G side (D i))

theorem divide {i' : Fin c} (h : D i' = G.one) (g) (side) (l) :
    G.mul (G.inv (letters G g D side i')) (letters G g D side l) = orient G side (D l) := by
  have one : letters G g D side i' = orient G side g := by
    rw [letters,h]
    cases side
    · change G.mul _ (G.inv G.one) = _
      rw [inv_one,G.mul_one]
    exact G.mul_one _
  rw [one,letters,← G.mul_assoc,G.inv_mul,G.one_mul]

def Can (A : Action G d) (D : Fin c → Fin n) (g : Fin n) :=
  ∀ i j, Reach (arrows A D) i j → Reach (arrows A D) i (target A g j)

theorem step (A : Action G d) (D : Fin c → Fin n) (i) : Can A D (D i) :=
  fun _ _ p => Reach.step _ p

theorem back (A : Action G d) (D : Fin c → Fin n) (x) : Can A D (G.inv (D x)) := by
  intro i j p
  apply Reach.back x
  change Reach _ _ (target A (D x) (target A (G.inv (D x)) j))
  rw [← target_mul,G.inv_mul,target_one]
  exact p

theorem Can.mul (p : Can A D g) (q : Can A D z) : Can A D (G.mul g z) := by
  intro i j h
  rw [target_mul]
  exact q _ _ (p _ _ h)

theorem from_empty {o : Fin c} (empty : D o = G.one) (A : Action G d)
    (g : Fin n) (side : Bool) (l) :
    Can A (letters G g D side) (D l) ∧ Can A (letters G g D side) (G.inv (D l)) := by
  let E := letters G g D side
  have f := (back A E o).mul (step A E l)
  have r := (back A E l).mul (step A E o)
  have e : G.mul (G.inv (E o)) (E l) = orient G side (D l) := divide empty g side l
  have v := congrArg G.inv e
  rw [inv_mul_rev,inv_inv] at v
  rw [e] at f
  rw [v] at r
  cases side
  · change Can A _ (G.inv (G.inv (D l))) at r
    rw [inv_inv] at r
    exact ⟨r,f⟩
  exact ⟨f,r⟩

theorem travels {o : Fin c} (empty : D o = G.one)
    (gen : Generated G S) (inc : ∀ i, ∃ l, D l = S i)
    (tr : Blocks.Transitive A) (g : Fin n) (side : Bool) (i j) :
    Reach (arrows A (letters G g D side)) i j := by
  have can (w : SignedWord b) : Can A (letters G g D side) (evalWord G S w) := by
    induction w with
    | nil =>
      intro i j p
      rw [evalWord,target_one]
      exact p
    | cons z v ih =>
      obtain ⟨x,t⟩ := z
      obtain ⟨l,e⟩ := inc x
      have h := from_empty empty A g side l
      rw [e] at h
      rw [evalWord_cons]
      apply Can.mul _ ih
      cases t
      · exact h.2
      exact h.1
  obtain ⟨x,e⟩ := tr j i
  obtain ⟨v,rfl⟩ := gen x
  have a := can v i i .start
  have eq : target A (evalWord G S v) i = j := by
    rw [← e,target,← A.mul,G.inv_mul,A.one]
  rw [eq] at a
  exact a

/-! ## One positive block, visited in opposite directions -/

def first (W : Fin c → PositiveWord b) (V : PositiveWord b) : PositiveWord c → PositiveWord b
  | [] => []
  | i::w => (V ++ W i) ++ first W V w

def last (W : Fin c → PositiveWord b) (V : PositiveWord b) : PositiveWord c → PositiveWord b
  | [] => []
  | i::w => last W V w ++ (W i ++ V)

def block (W : Fin c → PositiveWord b) (V : PositiveWord b) (w : PositiveWord c) :=
  first W V w ++ (V ++ last W V w)

theorem first_add (W : Fin c → PositiveWord b) (V w u) :
    first W V (w++u) = first W V w ++ first W V u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change first W V (i::(w++u)) = _
    rw [first,ih,first,Transport.assoc (V ++ W i)]

theorem last_add (W : Fin c → PositiveWord b) (V w u) :
    last W V (w++u) = last W V u ++ last W V w := by
  induction w with
  | nil => exact (Transport.tail _).symm
  | cons i w ih =>
    change last W V (i::(w++u)) = _
    rw [last,ih,last,Transport.assoc]

def Prefix (u w : PositiveWord c) := ∃ v, w = u++v

theorem at_left (W : Fin c → PositiveWord b) (P V) (e : Prefix w₁ w) :
    ∃ z, block W (P++V) w = first W (P++V) w₁ ++ (P++z) := by
  obtain ⟨u,rfl⟩ := e
  unfold block
  rw [first_add,Transport.assoc]
  cases u with
  | nil => exact ⟨_,congrArg (fun z => first W (P++V) w₁ ++ z) (Transport.assoc P V _)⟩
  | cons i u =>
    rw [first,Transport.assoc (P++V),Transport.assoc P,Transport.assoc P]
    exact ⟨_,rfl⟩

theorem at_right (W : Fin c → PositiveWord b) (P V) (e : Prefix w₁ w) :
    ∃ z, block W (P++V) w = (z++V) ++ last W (P++V) w₁ := by
  obtain ⟨u,rfl⟩ := e
  unfold block
  rw [last_add,← Transport.assoc (P++V),← Transport.assoc]
  cases u with
  | nil =>
    rw [last,Transport.tail (P++V),← Transport.assoc _ P V]
    exact ⟨_,rfl⟩
  | cons i u =>
    rw [last,← Transport.assoc _ P V,← Transport.assoc _ _ V,← Transport.assoc _ _ V,
      ← Transport.assoc _ _ V]
    exact ⟨_,rfl⟩

theorem stops (s : Stops w) (i) : Prefix (s.left i) w ∧ Prefix (s.left i ++ [s.label i]) w := by
  obtain ⟨z,h⟩ := s.actual i
  exact ⟨⟨_,h⟩,⟨z,by rw [Transport.assoc]; exact h⟩⟩

def values (G : FinGroup n) (S : Fin b → Fin n) (W : Fin c → PositiveWord b) :=
  fun i => evalPositive G S (W i)

theorem left_value (G : FinGroup n) (S : Fin b → Fin n) (W : Fin c → PositiveWord b) (V w) :
    evalPositive G S (first W V w) =
      evalPositive G (letters G (evalPositive G S V) (values G S W) true) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [first,word_eval_append,word_eval_append,ih]
    rfl

theorem right_value (G : FinGroup n) (S : Fin b → Fin n) (W : Fin c → PositiveWord b) (V w) :
    G.inv (evalPositive G S (last W V w)) =
      evalPositive G (letters G (evalPositive G S V) (values G S W) false) w := by
  induction w with
  | nil => exact inv_one G
  | cons i w ih =>
    rw [last,word_eval_append,word_eval_append,inv_mul_rev,inv_mul_rev,ih]
    rfl

section

/-! ## The actual moving frame at each reserved slot -/

set_option genInjectivity false in
structure Scene (W : Fin c → PositiveWord b) (d : Nat) (T : FinGroup m) (Y : Fin a → Fin m) where
  n : Nat
  G : FinGroup n
  act : Action G d
  σ : Fin n → Fin d → Fin m → Fin m
  book : Book act σ T Y
  origin : Fin d
  S : Fin b → Fin n
  tr : Blocks.Transitive act
  gen : Generated G (values G S W)

variable {o : Fin c}

namespace Scene
variable (X : Scene W d T Y)

def val (P) := evalPositive X.G X.S P

def view (side : Bool) (P) := X.book.view (orient X.G side (X.val P)) X.origin

def table (i) := X.book.table (X.val (W i))

def back (i) := X.book.table (X.G.inv (X.val (W i)))

def network (empty : W o = []) (V : PositiveWord b) (side : Bool) : Network c d T Y where
  n := X.n
  G := X.G
  act := X.act
  σ := X.σ
  book := X.book
  S := letters X.G (X.val V) (values X.G X.S W) side
  origin := X.origin
  reaches := travels (o:=o) (by rw [values,empty]; rfl) X.gen
    (fun i => ⟨i,rfl⟩) X.tr _ _ X.origin

theorem forward (empty : W o = []) (V w) :
    (X.network empty V true).view w = X.view true (first W V w) := by
  change X.book.view _ X.origin = X.book.view (evalPositive X.G X.S (first W V w)) X.origin
  rw [left_value]; rfl

theorem backward (empty : W o = []) (V w) :
    (X.network empty V false).view w = X.view false (last W V w) := by
  change X.book.view _ X.origin =
    X.book.view (X.G.inv (evalPositive X.G X.S (last W V w))) X.origin
  rw [right_value]; rfl

end Scene

variable {X : Ω → Scene W d T Y}

end

section
variable {o : Fin c} {X : Ω → Scene W d T Y}

/-! ## Divide out the empty spacer and restore the original direction -/

def strip (h k : Nat) := h+1+k+1+k+1+k

theorem recover (empty : W o = []) (V : PositiveWord b) (side : Bool)
    (all : ∀ i, Known I h (fun ω => ((X ω).network empty V side).table i) ∧
      Known I h (fun ω => ((X ω).network empty V side).back i))
    (size : d ≤ 2^k) (few : a ≤ 2^k) (l) :
    Known I (strip h k) (fun ω => (X ω).table l) ∧
    Known I (strip h k) (fun ω => (X ω).back l) := by
  let data := fun ω => (X ω).network empty V side
  let f := fun ω => (data ω).G.inv ((data ω).S o)
  let g := fun ω => (data ω).S l
  have p := Known.multiply data f g (all o).2 (all l).1 size few
  have e (ω) : (data ω).G.mul (f ω) (g ω) = orient (X ω).G side ((X ω).val (W l)) :=
    divide (D:=values (X ω).G (X ω).S W) (i':=o) (by rw [values,empty]; rfl)
      ((X ω).val V) side l
  have v : Known I (h+1+k+1+k) (fun ω =>
      (X ω).book.table (orient (X ω).G side ((X ω).val (W l)))) := by
    apply p.same
    · intro ω i
      rw [e]; rfl
    intro ω i x
    rw [e]; rfl
  have le : h+1+k+1+k ≤ strip h k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  have inv (ω) : Boundary.Inverse ((X ω).table l) ((X ω).back l) :=
    (X ω).book.inverse _
  cases side
  · exact ⟨v.inverse (fun ω => ⟨(inv ω).2,(inv ω).1⟩) size,v.mono le⟩
  exact ⟨v.mono le,v.inverse inv size⟩

def cost (h k : Nat) := strip (Boundary.depth h k) k

theorem cost_eq (h k) : cost h k = h+8*(k+1) := by
  rw [cost,strip,Boundary.depth_eq]
  rw [Nat.succ_mul 7,Nat.succ_mul 6,Nat.succ_mul 5]
  have step (x) : x+1+k = x+(k+1) := by rw [Nat.add_right_comm,Nat.add_assoc]
  rw [step,step,step]
  repeat rw [Nat.add_assoc]

end

section
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Variant diff)
open SWP.LastTree (Top Response Solution)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (End View Identity Mobile compareAt virtual)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {key : Keys O q}
  {sel sub : Fin q → Prop} {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}

/-! ## Changing one slot preserves all counts and transports its reading -/

def endOf (s : Bool) : End := if s then .left else .right

def offset (G : FinGroup n) (S : Fin b → Fin n) (side : Bool) (J Z : PositiveWord b) :=
  if side then evalPositive G S Z
    else G.mul (evalPositive G S J) (G.inv (evalPositive G S Z))

def Slot (side : Bool) (J P Z : PositiveWord b) :=
  if side then ∃ z, J = Z ++ (P ++ z) else ∃ z, J = (z ++ P) ++ Z

theorem cancel (P V Z : PositiveWord b) (e : P++V = P++Z) : V = Z := by
  induction P with
  | nil => exact e
  | cons i P ih => exact ih (List.cons.inj e).2

theorem prepend (Z : PositiveWord b) (v : Variant U V P) : Variant U (Z++V) (Z++P) := by
  refine ⟨Prepare.join (fun _ => rfl) v.1,?_⟩
  intro e
  rw [Prepare.expand_add,Prepare.expand_add] at e
  exact v.2 (cancel _ _ _ e)

theorem tail (G : FinGroup n) (S : Fin b → Fin n) (P V Z) :
    diff G S (P++Z) (V++Z) = diff G S P V := by
  rw [Prepare.difference,show diff G S Z Z = G.one from G.mul_inv _,
    conjugate_identity,G.mul_one]

theorem front (G : FinGroup n) (S : Fin b → Fin n) (Z P V) :
    diff G S (Z++P) (Z++V) = conjugate G (evalPositive G S Z) (diff G S P V) := by
  rw [Prepare.difference,show diff G S Z Z = G.one from G.mul_inv _,G.one_mul]

theorem reverse_change (G : FinGroup n) (S : Fin b → Fin n) (P V) :
    diff G S P V = conjugate G (evalPositive G S V) (compareAt G S P V .right) := by
  rw [compareAt,conjugate,← G.mul_assoc,G.mul_inv,G.one_mul]
  rfl

theorem insert (G : FinGroup n) (S : Fin b → Fin n) (slot : Slot side J P Z)
    (v : Variant U V P) :
    ∃ D, Variant U D J ∧ diff G S D J =
      conjugate G (offset G S side J Z) (compareAt G S V P (endOf side)) := by
  cases side
  · change ∃ z, J = (z ++ P) ++ Z at slot
    obtain ⟨z,rfl⟩ := slot
    refine ⟨(z++V)++Z,Prepare.distinct (prepend z v) (fun _ => rfl),?_⟩
    change _ = conjugate G (G.mul (evalPositive G S ((z++P)++Z))
      (G.inv (evalPositive G S Z))) (compareAt G S V P .right)
    rw [tail,front,word_eval_append G S (z++P),G.mul_assoc,G.mul_inv,G.mul_one,
      word_eval_append,conjugate_mul,reverse_change]
  change ∃ z, J = Z ++ (P ++ z) at slot
  obtain ⟨z,rfl⟩ := slot
  refine ⟨Z++(V++z),prepend Z (Prepare.distinct v (fun _ => rfl)),?_⟩
  rw [front,tail]
  rfl

end

section
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Variant diff)
open SWP.LastTree (Top Response Solution)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (End View Identity Mobile compareAt virtual)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {key : Keys O q}
  {sel sub : Fin q → Prop} {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}
open Extract (pack)

/-! ## A finite address for every offered change at every boundary -/

def Served (S : Fin b → Fin n) (U : Dictionary 2 b) (key : Keys O q)
    (sel : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (P : PositiveWord b) (side : Bool) :=
  ∀ i, ∃ D, Variant U D P ∧ Response key sel (Top key sel) (req i)
    (compareAt G S D P (endOf side))

def moved (O : Fin r → Orbit G steps) (g : Fin n) (f : ∀ x, Fin (O x).m) :=
  fun x => conjugate (O x).A ((O x).ψ g) (f x)

theorem conjugated {f : ∀ x, Fin (O x).m} (p : Response key sel sub f g) (z) :
    Response key sel sub (moved O z f) (conjugate G z g) := by
  have h := Prepare.shifted_response p z 1
  have e (M) (T : FinGroup M) (y) : Interval.power T y 1 = y := Affine.gp_one _ _
  rw [Prepare.atTime,e] at h
  apply Prepare.again h
  intro x _
  rw [virtual,Prepare.atTime,e]
  rfl

variable {D₀ : Gain.Pair l N} {go : Fin l → Fin n}

def rows (O : Fin r → Orbit G steps) (req : Fin N → ∀ x, Fin (O x).m)
    (D₀ : Gain.Pair l N) (go : Fin l → Fin n) :=
  fun i => moved O (go (D₀.left i)) (req (D₀.right i))

theorem row (O : Fin r → Orbit G steps) (req : Fin N → ∀ x, Fin (O x).m)
    (D₀ : Gain.Pair l N) (go : Fin l → Fin n) (j i x) :
    rows O req D₀ go (pack j i) x = moved O (go j) (req i) x := by
  rw [rows,D₀.fst,D₀.snd]

theorem copy {st : Fin l → PositiveWord b} (D₀ : Gain.Pair l N)
    (run : Served S U key sel req P side) (pos : ∀ i, Slot side J P (st i)) :
    Solution S U key sel (rows O req D₀ (fun i => offset G S side J (st i))) J := by
  intro u
  obtain ⟨D,v,p⟩ := run (D₀.right u)
  obtain ⟨B,w,e⟩ := insert G S (pos (D₀.left u)) v
  refine ⟨B,w,?_⟩
  rw [e]
  exact conjugated p _

theorem identity (D₀ : Gain.Pair l N) (go : Fin l → Fin n)
    (unit : Identity key sel req) (j : Fin l) : Identity key sel (rows O req D₀ go) := by
  obtain ⟨i,e⟩ := unit
  refine ⟨pack j i,?_⟩
  intro x h
  rw [row,moved,e _ h,conjugate_identity]

def rotate (X : View G T K) (z : Fin n) : View G T K where
  d := X.d
  bound := X.bound
  u := X.u
  put u := conjugate G z (X.put u)
  same _ _ e := congrArg _ (X.same _ _ e)
  one := by rw [X.one,conjugate_identity]
  mul := by intro u v; rw [X.mul,conjugate_product]
  act g := X.act (conjugate G (G.inv z) g)
  auto g := X.auto _
  comp := by intro g h u i; rw [conjugate_product,X.comp]
  equiv := by
    intro g u
    rw [X.equiv,← conjugate_mul,← conjugate_mul]
    unfold conjugate
    rw [inv_inv,← G.mul_assoc z _ _,← G.mul_assoc z _ _,G.mul_inv,G.one_mul]

theorem mobile (D₀ : Gain.Pair l N) (go : Fin l → Fin n) {i : Fin N}
    (p : Mobile key sel req H i) (j : Fin l) :
    Mobile key sel (rows O req D₀ go) H (pack j i) := by
  obtain ⟨m,T,D,K,p,z,a,h,rfl,b,hx⟩ := p
  refine ⟨m,T,D,K,fun y => pack j (p y),z,a,h,rfl,b,?_⟩
  intro x hx'
  obtain ⟨X,e⟩ := hx x hx'
  refine ⟨rotate X ((O x).ψ (go j)),?_⟩
  intro y hy
  dsimp only
  have a : req (p y) x = X.entry y := e y hy
  rw [row,moved,a]
  rfl

end

end SWP.TwoEnds
