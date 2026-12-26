import SWP.S08OrbitComparisons.Assembly.Restore

/-! # Positive substitution preserves all multiplicities of the padding letters -/

namespace SWP.LeafWords
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.OrbitTests (Domain Auxiliary)
open SWP.WordMerge (weight copies count Succeeds)
open SWP.Probability (sumFin sumFin_congr sumFin_const sumFin_delta)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Variant diff AuxAt Parent)
open SWP.LastTree (Family Top Response Solution)
open SWP.ControlGate (Values)
variable {a b c d e f h i j k l m n p q r s t u v w K L M N : Nat} {G : FinGroup n}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {D : Dictionary b b} {P V W X Y : PositiveWord b} {F : Values O}
  {req : Fin N → Values O} {α β : Fin b} {U Z : SignedWord b} {u₀ : Fin r}

def pick (s : Bool) : SignedWord b → PositiveWord b
  | [] => []
  | (i,t)::xs => if s = t then i :: pick s xs else pick s xs

theorem pick_count (i : Fin b) (s : Bool) (u : SignedWord b) :
    count i (pick s u) = LevelNames.count i s u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    obtain ⟨j,t⟩ := l
    rw [pick,LevelNames.count]
    by_cases h : s = t
    · rw [ite_eq_left h,ite_eq_left h]
      change (if j = i then 1 else 0)+count i (pick s u) = _
      rw [ih]
      by_cases a : j = i
      · rw [a,ite_eq_left rfl]
      rw [ite_eq_right a,ite_eq_right (Ne.symm a)]
    rw [ite_eq_right h,ite_eq_right h,ih]
    by_cases a : i = j
    · rw [ite_eq_left a,Nat.zero_add]
    rw [ite_eq_right a,Nat.zero_add]

theorem pick_length (s) (u : SignedWord b) : (pick s u).length ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons l u ih =>
    obtain ⟨i,t⟩ := l
    rw [pick,List.length_cons]
    by_cases h : s = t
    · rw [ite_eq_left h,List.length_cons]; exact Nat.succ_le_succ ih
    rw [ite_eq_right h];exact Nat.le_succ_of_le ih

theorem equal (a : LevelNames.Balanced U) : ExtraCalls.Balanced (pick true U) (pick false U) :=
  fun i => (pick_count _ _ _).trans ((a i).trans (pick_count _ _ _).symm)

def pad (D : Dictionary b b) (i : Fin b) := i :: D i

theorem weights (D : Dictionary b b) (f : Fin b → Nat) (U) :
    weight f (WordMerge.expand D U) =
      weight f (pick true U) + weight (fun i => weight f (D i)) (pick false U) := by
  induction U with
  | nil => rfl
  | cons l u ih =>
    obtain ⟨i,t⟩ := l
    cases t with
    | true =>
      change f i + weight f (WordMerge.expand D u) = f i + weight f (pick true u) + _
      rw [ih,Nat.add_assoc];rfl
    | false =>
      change weight f (D i ++ WordMerge.expand D u) =
        weight f (pick true u) + (weight f (D i) + _)
      rw [WordMerge.weight_append,ih,Nat.add_left_comm]

theorem blocks (D : Dictionary b b) (f : Fin b → Nat) (P) :
    weight f (expand (pad D) P) =
      weight f P + weight (fun i => weight f (D i)) P := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    rw [expand,WordMerge.weight_append,ih,pad,weight,weight,weight]
    rw [Nat.add_assoc,Nat.add_left_comm (weight f (D i)),Nat.add_assoc]

theorem substitute (D : Dictionary b b) (a : LevelNames.Balanced U) :
    ExtraCalls.Balanced (WordMerge.expand D U) (expand (pad D) (pick true U)) := by
  intro i
  unfold count
  rw [weights,blocks,(equal a).weight (fun j => weight _ (D j))]

/-! ## Equalize the number of padding copies per symbol with a uniform bound -/

def sequence {a : Nat} : (k : Nat) → (Fin k → PositiveWord a) → PositiveWord a
  | 0,_ => []
  | k+1,f => sequence k (fun i => f i.castSucc) ++ f (Fin.last k)

theorem sequence_weight (f : Fin b → Nat) (k) (W : Fin k → PositiveWord b) :
    weight f (sequence k W) = sumFin k (fun i => weight f (W i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sequence,WordMerge.weight_append,ih,Probability.sumFin_succ]

theorem single_count (i j : Fin b) (k) :
    count i (copies [j] k) = if j = i then k else 0 := by
  induction k with
  | zero =>
    by_cases h : j = i
    · rw [ite_eq_left h];rfl
    rw [ite_eq_right h];rfl
  | succ k ih =>
    unfold count at *
    rw [copies,WordMerge.weight_append,ih,weight,weight,Nat.add_zero]
    by_cases h : j = i
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]

def realize (n : Fin b → Nat) := sequence b (fun i => copies [i] (n i))

theorem realized (n : Fin b → Nat) (i) : count i (realize n) = n i := by
  have e (j) : count i (copies [j] (n j)) = if i = j then n i else 0 := by
    rw [single_count]
    by_cases h : j = i
    · rw [h]
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  unfold realize count
  rw [sequence_weight]
  exact (sumFin_congr e).trans (sumFin_delta _ _)

theorem count_bound (i : Fin b) (P : PositiveWord b) : count i P ≤ P.length := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons j P ih =>
    change (if j = i then 1 else 0)+count i P ≤ _
    rw [List.length_cons,Nat.add_comm]
    exact Nat.add_le_add ih (by split;exact Nat.le_refl _;exact Nat.zero_le _)

def Uniform (P : PositiveWord b) (L : Nat) := ∀ i, count i P = L

theorem complete (h : P.length ≤ L) : ∃ W, Uniform (P++W) L := by
  obtain ⟨n,e⟩ := CosetWords.finite_selection (fun i j => count i P + j = L)
    (fun i => SWP.gap (Nat.le_trans (count_bound i _) h))
  refine ⟨realize n,?_⟩
  intro i
  unfold count
  rw [WordMerge.weight_append]
  exact (congrArg (fun k => count i P + k) (realized n i)).trans (e i)

theorem Uniform.length (a : Uniform P L) : P.length = b*L := by
  rw [← WordMerge.weight_one,ExtraCalls.weight_sum,
    sumFin_congr (fun i => (Nat.mul_one _).trans (a i)),sumFin_const]

/-! ## A positive word starts with one chosen letter and has a prescribed count vector -/

def packed (D : Dictionary b b) (i : Fin b) (U : SignedWord b) (W : PositiveWord b) :=
  pad D i ++ (WordMerge.expand D U ++ expand (pad D) W)

def Pack (D : Dictionary b b) (i : Fin b) (U : SignedWord b) (L : Nat) (P : PositiveWord b) :=
  ∃ W, P = packed D i U W ∧ Uniform ((i :: pick true U) ++ W) (L+1)

theorem pack (D : Dictionary b b) (i) (h : U.length ≤ L) :
    ∃ P, Pack D i U L P := by
  obtain ⟨W,a⟩ := complete (P:=i :: pick true U)
    (Nat.succ_le_succ (Nat.le_trans (pick_length _ _) h))
  exact ⟨_,W,rfl,a⟩

theorem Pack.form (p : Pack D α U L P) (h : LevelNames.Balanced U) :
    ∃ Y : PositiveWord b, Uniform Y (L+1) ∧ ExtraCalls.Balanced P (expand (pad D) Y) := by
  obtain ⟨W,rfl,a⟩ := p
  refine ⟨_,a,?_⟩
  rw [List.cons_append,expand,Prepare.expand_add,packed]
  exact Prepare.join (fun _ => rfl) (Prepare.join (substitute D h) (fun _ => rfl))

theorem Pack.length (p : Pack D α U L P) (h : LevelNames.Balanced U)
    (short : Successive.Short D u) : P.length ≤ b*(L+1)*2^u := by
  obtain ⟨Y,a,e⟩ := p.form h
  rw [e.length,← a.length]
  exact AltInvert.expand_length (U:=pad D) (fun i => short i) Y

theorem expand_weight (f : Fin a → Nat) (D : Dictionary a b) (P) :
    weight f (expand D P) = weight (fun i => weight f (D i)) P := by
  induction P with
  | nil => rfl
  | cons i P ih => rw [expand,WordMerge.weight_append,ih,weight]

theorem Pack.balance (p : Pack D α U L P) (u : LevelNames.Balanced U)
    (q : Pack D β Z L V) (z : LevelNames.Balanced Z) : ExtraCalls.Balanced P V := by
  obtain ⟨Y,y,e⟩ := p.form u
  obtain ⟨X,x,d⟩ := q.form z
  have mid : ExtraCalls.Balanced Y X := fun i => (y i).trans (x i).symm
  intro i
  refine (e i).trans (Eq.trans ?_ (d i).symm)
  unfold count
  rw [expand_weight,expand_weight,mid.weight]

def Apart (R : Dictionary 2 b) (α β : Fin b) :=
  ∃ x y X Y, R α = x::X ∧ R β = y::Y ∧ x ≠ y

theorem Pack.head (p : Pack D α U L P) {x Y} (h : R α = x::Y) :
    ∃ W, expand R P = x::W := by
  obtain ⟨W,rfl,_⟩ := p
  rw [packed,Prepare.expand_add,pad,expand,h,List.cons_append,List.cons_append]
  exact ⟨_,rfl⟩

theorem Pack.variant (p : Pack D α U L P) (u : LevelNames.Balanced U)
    (q : Pack D β Z L V) (z : LevelNames.Balanced Z) (apart : Apart R α β) :
    Variant R P V := by
  refine ⟨p.balance u q z,?_⟩
  obtain ⟨x,y,X,Y,h,k,ne⟩ := apart
  obtain ⟨_,e⟩ := p.head h
  obtain ⟨_,d⟩ := q.head k
  exact fun a => ne (List.cons.inj (e.symm.trans (a.trans d))).1

/-! ## Preserve the signed value on each required action, including auxiliary parents -/

theorem padding (h : Succeeds G S D) (W) :
    evalPositive G S (expand (pad D) W) = G.one := by
  induction W with
  | nil => rfl
  | cons j W ih =>
    rw [expand,word_eval_append,ih,G.mul_one]
    exact h j

theorem Pack.eval (p : Pack D α U L P) (h : Succeeds G S D) :
    evalPositive G S P = evalWord G S U := by
  obtain ⟨W,rfl,_⟩ := p
  rw [packed,word_eval_append,word_eval_append,padding h,G.mul_one,WordMerge.eval_expand _ _ _ h]
  have e : evalPositive G S (pad D α) = G.one := h _
  rw [e,G.one_mul]

theorem Pack.image (p : Pack D α U L P) (h : o.good S D) :
    o.ψ (evalPositive G S P) = o.ψ (evalWord G S U) := by
  rw [AltLoops.evaluate o.node.action]
  exact (p.eval h).trans (TempLabels.map_eval o.node.action S U)

theorem Pack.difference (p : Pack D α U L P) (q : Pack D β [] L V) (h : o.good S D) :
    o.ψ (diff G S P V) = o.ψ (evalWord G S U) := by
  rw [diff,o.node.action.map_mul,o.node.action.inv,p.image h,q.image h,evalWord,
    o.node.action.one,Restore.inv_unit,o.A.mul_one]

def Inverses (J : Keys O q) (A : Fin q → Prop) (S : Fin b → Fin n) (D : Dictionary b b) :=
  ∀ v, A v → ∀ x, Parent J v x → (O x).good S D

theorem Inverses.simple (p : Inverses J A S D) (h : A (J.key u₀)) :
    (O u₀).good S D := p _ h _ (.inl rfl)

theorem Inverses.parent (p : Inverses J A S D) (a : AuxAt O u₀ i) (h : A (J.aux u₀ i)) :
    (O u₀).good S D := p _ h _ (.inr ⟨i,a,rfl⟩)

theorem transport_aux (h : Auxiliary o.A o.ψ steps i x) (e : o.ψ y = o.ψ x) :
    Auxiliary o.A o.ψ steps i y := by
  unfold Auxiliary Domain
  rw [e]
  exact h

theorem answer (p : Pack D α U L P) (q : Pack D β [] L V) (inv : Inverses J A S D)
    (a : Response J A (Top J A) F (evalWord G S U)) :
    Response J A (Top J A) F (diff G S P V) := by
  refine ⟨fun x h => (p.difference q (inv.simple h.2.1)).trans (a.selected _ h),
    fun x h no => (p.difference q (inv.simple h)).trans (a.rest _ h no),?_⟩
  intro x i ok h
  exact transport_aux (a.auxiliary _ _ ok h) (p.difference q (inv.parent ok h))

/-! ## One common reference for the entire leaf using simultaneous positive inverses -/

def Signed (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (req : Fin N → Values O) (L : Nat) :=
  ∀ i, ∃ U : SignedWord b, U.length ≤ L ∧ LevelNames.Balanced U ∧
    Response J A (Top J A) (req i) (evalWord G S U)

theorem positive (p : Signed S J A req L) (inv : Inverses J A S D)
    (short : Successive.Short D u) (apart : Apart R α β) :
    ∃ V, V.length ≤ b*(L+1)*2^u ∧ Solution S R J A req V := by
  obtain ⟨V,r⟩ := pack D β (U:=[]) (Nat.zero_le L)
  refine ⟨V,r.length LevelNames.Balanced.nil short,?_⟩
  intro i
  obtain ⟨w,le,h,a⟩ := p i
  obtain ⟨P,m⟩ := pack D α le
  exact ⟨P,m.variant h r LevelNames.Balanced.nil apart,answer m r inv a⟩

theorem logarithmic (p : Signed S J A req L) (inv : Inverses J A S D)
    (short : Successive.Short D (v*k)) (apart : Apart R α β)
    (letters : b ≤ 2^(h*k)) (length : L+1 ≤ 2^(c*k)) :
    ∃ V, V.length ≤ 2^((h+c+v)*k) ∧ Solution S R J A req V := by
  obtain ⟨V,le,z⟩ := positive p inv short apart
  refine ⟨V,Nat.le_trans le ?_,z⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul letters length)

theorem actual {F : Fin r → Nat} {I : Dictionary b b}
    (data : LastTree.Result K h L d S J A F I D s M) : Inverses J A S D :=
  fun v a x e => (data.all v a x e).2.2

/-! ## Partial leaf solutions and the strict prerequisites of a new test -/

structure Through (J : Keys O q) (A : Fin q → Prop) (i : Nat) (F : Values O)
    (g : Fin n) : Prop where
  selected : ∀ x, (O x).level < i → Top J A (J.key x) → (O x).ψ g = F x
  rest : ∀ x, (O x).level < i → A (J.key x) → ¬Top J A (J.key x) →
    (O x).ψ g = (O x).A.one
  aux : ∀ x j, j < i → AuxAt O x j → A (J.aux x j) →
    Auxiliary (O x).A (O x).ψ steps j g

theorem zero (J : Keys O q) (A F g) : Through J A 0 F g :=
  ⟨fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim,
    fun _ _ l => (Nat.not_lt_zero _ l).elim⟩

theorem Through.finish (p : Through J A steps.length F g) (cat : Catalogue.Ready lab O) :
    Response J A (Top J A) F g :=
  ⟨fun x => p.selected _ (cat.level x),fun x => p.rest _ (cat.level x),
    fun x _ a => p.aux _ _ (Nat.lt_trans a.1 (cat.level x)) a⟩

theorem Through.passed (p : Through J A (O u₀).level F g) (fam : Family J A)
    (a : A (J.key u₀)) : ExtraCalls.Passed O u₀ g := by
  constructor
  · intro y h
    have l := ExtraCalls.simple J h
    exact p.rest _ h.lt (fam.closed a l) (Operands.retained fam a l).2
  exact fun j h => p.aux _ _ h.1 h (fam.closed a (ExtraCalls.auxiliary J h))

theorem Through.before (p : Through J A i F g) (cat : Earlier.Catalogue O)
    (fam : Family J A) (ok : AuxAt O u₀ i) (a : A (J.aux u₀ i)) :
    OrbitTests.Before G (O u₀).A (O u₀).ψ steps i g := by
  constructor
  · intro j l e
    exact p.aux _ _ l ⟨Nat.lt_trans l ok.1,e⟩ (fam.closed a (Operands.earlier_aux ok l e))
  intro j lt ms e M mem f onto y hy
  have on := (OrbitPull.maps (O u₀).node.action steps j).pull onto
  obtain ⟨v,lev,att⟩ := cat j M _ ⟨ms,e,mem⟩ on
  have pr : Prior O v u₀ := by
    unfold Prior
    rw [lev]
    exact ⟨M,_,.first (Nat.lt_trans lt ok.1) ⟨ms,e,mem⟩ ⟨f,onto,fun _ _ => rfl⟩,att⟩
  have l : (O v).level < i := by rw [lev];exact lt
  have edge := Operands.earlier_key (J:=J) ok l pr
  exact att.fixed (p.rest _ l (fam.closed a edge) (Operands.retained fam a edge).2) on y hy

theorem Through.domain (p : Through J A i F g) (cat : Earlier.Catalogue O)
    (fam : Family J A) (ok : AuxAt O u₀ i) (a : A (J.aux u₀ i)) :
    Domain (O u₀).A (O u₀).ψ steps i g :=
  OrbitTests.descent (O u₀).node.action (Nat.le_trans (Nat.le_of_lt ok.1) (O u₀).upto)
    (p.before cat fam ok a)

end SWP.LeafWords
