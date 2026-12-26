import SWP.S08OrbitComparisons.Assembly.Operands

/-! # The actual word before the common inverse suffix -/

namespace SWP.Restore
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitTests (Domain Auxiliary)
open SWP.Earlier (Orbit)

section
open SWP.Reduce (weave changes)
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (powG ones)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced Variant diff AuxAt)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine atTime)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Operands (Change Package Fixes On Kind wanted)
variable {a b d e h i j l m n p q r s t u w B H K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}

theorem same (G : FinGroup n) (S : Fin b → Fin n) (V) :
    diff G S V V = G.one := G.mul_inv _

theorem suffix (G : FinGroup n) (S : Fin b → Fin n) (P Q W) :
    diff G S (P++W) (Q++W) = diff G S P Q := by
  rw [Prepare.difference,same,conjugate_identity,G.mul_one]

/-- A slot has already been stretched to the right spacing. The first
pair uses the chosen head and Y. Every remaining pair has a blank second slot. -/
def front (V H X Y : PositiveWord b) (I : List Bool) :=
  (H++Y) ++ weave (X++V) (V++V) I

def moved (G : FinGroup n) (g x : Fin n) (I : List Bool) :=
  changes G (G.mul g g) x 1 I

theorem first_tail (G : FinGroup n) (S : Fin b → Fin n) (V H X Y I) :
    evalPositive G S (front V H X Y I) =
      G.mul (G.mul (G.mul (diff G S H V)
        (conjugate G (evalPositive G S V) (diff G S Y V)))
        (moved G (evalPositive G S V) (diff G S X V) I))
        (powG G (evalPositive G S (V++V)) (I.length+1)) := by
  have left := Prepare.difference G S H V Y V
  have a : evalPositive G S (H++Y) =
      G.mul (G.mul (diff G S H V) (conjugate G (evalPositive G S V) (diff G S Y V)))
        (evalPositive G S (V++V)) := by
    rw [← left,diff,G.mul_assoc,G.inv_mul,G.mul_one]
  rw [front,word_eval_append,a,Reduce.evaluation,suffix,Abelian.powG_succ,
    Abelian.powG_comm,← G.mul_assoc]
  unfold moved
  rw [Reduce.advance (i:=0),word_eval_append G S V V,G.mul_assoc,G.mul_assoc,
    G.mul_assoc _ (conjugate G (G.mul _ _) _),Reduce.travel]

theorem front_ratio (G : FinGroup n) (S : Fin b → Fin n) (V X Y)
    (l : I.length = I'.length) :
    diff G S (front V X X Y I) (front V V X Y I') =
    G.mul
      (G.mul (G.mul (diff G S X V) (conjugate G (evalPositive G S V) (diff G S Y V)))
        (moved G (evalPositive G S V) (diff G S X V) I))
      (G.inv (G.mul (conjugate G (evalPositive G S V) (diff G S Y V))
        (moved G (evalPositive G S V) (diff G S X V) I'))) := by
  unfold diff
  rw [first_tail,first_tail,l,Reduce.remove,same,G.one_mul]
  rfl

end

section
open SWP.Reduce (changes)
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (powG ones)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced Variant diff AuxAt)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine atTime)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Operands (Change Package Fixes On Kind wanted)
variable {a b d e h i j l m n p q r s t u w B H K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}

/-! ## The shared second slot cancels in the abelian image -/

theorem placed (G : FinGroup n) (g x) (b : Bool) (I) :
    AuxSums.placed G g x 0 1 (b::I) =
      G.mul (if b then x else G.one) (moved G g x I) := by
  have a : powG G g (2*1) = G.mul g g :=
    (Abelian.powG_succ G g 1).trans (congrArg (fun y => G.mul y g) (Abelian.powG_one G g))
  have h : Interval.B G 0 x g = x := conjugate_one _ _
  rw [AuxSums.placed,h,a]
  cases b
  · exact (G.one_mul _).symm
  rw [changes,Abelian.conjPow_zero];rfl

theorem insert {z w : Fin n}
    (hx : Domain o.A o.ψ steps i x) (hy : Domain o.A o.ψ steps i y)
    (hz : Domain o.A o.ψ steps i z) (hw : Domain o.A o.ψ steps i w)
    (a : Auxiliary o.A o.ψ steps i (G.mul (G.mul x z) (G.inv w))) :
    Auxiliary o.A o.ψ steps i (G.mul (G.mul (G.mul x y) z) (G.inv (G.mul y w))) := by
  obtain ⟨_,U,φ,test⟩ := AuxSums.abelian o.node.action steps i
  have mul := (OrbitTests.test_normal o.node.action steps i).2.2.1.group.2.1
  have e := (test.ratio o.node.action (mul _ _ hx hz) hw).mpr a
  apply (test.ratio o.node.action (mul _ _ (mul _ _ hx hy) hz) (mul _ _ hy hw)).mp
  rw [φ.map_mul _ _ (mul _ _ hx hy) hz,φ.map_mul _ _ hx hy,φ.map_mul _ _ hy hw,
    ← e,φ.map_mul _ _ hx hz]
  exact (congrArg (fun t => U.add t (φ.map z)) (U.add_comm _ _)).trans (U.add_assoc _ _ _)

theorem cancel (h : AuxSums.Masks K (true::I) (false::I'))
    (joint : Reduce.Separating G gen K) (valid : Catalogue.Valid lab o)
    (hx : Domain o.A o.ψ steps i x) (hy : Domain o.A o.ψ steps i y) (g) :
    Auxiliary o.A o.ψ steps i
      (G.mul (G.mul (G.mul x y) (moved G g x I)) (G.inv (G.mul y (moved G g x I')))) := by
  have a := h.ratio joint valid hx g 0 (Nat.le_refl 1)
  rw [placed,placed,ite_eq_left (rfl : true = true),
    ite_eq_right (by decide : ¬ false = true),G.one_mul] at a
  have norm := (OrbitTests.test_normal o.node.action steps i).2.2.1
  have t (I) : Domain o.A o.ψ steps i (moved G g x I) :=
    Reduce.subgroup_changes norm.group (fun _ => norm.stable _ trivial _) hx _ _
  exact insert hx hy (t _) (t _) a

theorem cancel_words (h : AuxSums.Masks K (true::I) (false::I'))
    (joint : Reduce.Separating G gen K) (valid : Catalogue.Valid lab o)
    (hx : Domain o.A o.ψ steps i (diff G S X V)) (hy : Domain o.A o.ψ steps i (diff G S Y V)) :
    Auxiliary o.A o.ψ steps i (diff G S (front V X X Y I) (front V V X Y I')) := by
  have norm := (OrbitTests.test_normal o.node.action steps i).2.2.1
  rw [front_ratio _ _ _ _ _ (Nat.succ.inj h.length)]
  exact cancel h joint valid hx (norm.stable _ trivial _ hy) _

end

section
open SWP.Reduce (weave changes)
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (powG ones)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced Variant diff AuxAt)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine atTime)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Operands (Change Package Fixes On Kind wanted)
variable {a b d e h i j l m n p q r s t u w B H K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}

/-! ## Concatenate retained-test responses valid at every aligned origin -/

/-- L slots relative to one stretched reference V. All aligned shifts
have the same selected image. Only the retained auxiliary tests are used here. -/
structure Fill (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (V : PositiveWord b) (L : Nat) (P : PositiveWord b) (F : Values O) : Prop where
  balance : ExtraCalls.Balanced P (copies V L)
  reads : ∀ j, Response J (Rest J A) (Top J A) F
    (conjugate G (gp G (evalPositive G S V) j) (diff G S P (copies V L)))

theorem realign (p : Response J A (Top J A) F x) (g : Fin n)
    (fixed : ∀ u, Top J A (J.key u) → conjugate (O u).A ((O u).ψ g) (F u) = F u) :
    Response J A (Top J A) F (conjugate G g x) := by
  have r := Prepare.shifted_response p g (.ofNat 1)
  have a {n : Nat} (G : FinGroup n) (g z) : atTime G g (.ofNat 1) z = conjugate G g z := by
    change conjugate G (gp G g 1) z = _
    rw [gp_one]
  rw [a] at r
  exact Prepare.again r (fun u h => (a (O u).A ((O u).ψ g) (F u)).trans (fixed u h))

theorem Fill.now (p : Fill S J A V L P F) :
    Response J (Rest J A) (Top J A) F (diff G S P (copies V L)) := by
  have a := p.reads 0
  rw [gp,conjugate_one] at a
  exact a

theorem Fill.map (p : Fill S J A V L P F) (h : ∀ u, Top J A (J.key u) → F u = F₁ u) :
    Fill S J A V L P F₁ := ⟨p.balance,fun j => Prepare.again (p.reads j) h⟩

theorem Fill.seq (p : Fill S J A V L P F₁) (w : Fill S J A V M W F₂) :
    Fill S J A V (L+M) (P++W) (combine O F₁ F₂) := by
  constructor
  · rw [Prepare.block];exact Prepare.join p.balance w.balance
  intro j
  rw [Prepare.block,Prepare.difference,Prepare.value,conjugate_product,
    ← conjugate_mul,← gp_add]
  exact Prepare.together (p.reads j) (w.reads (j+L))

theorem unit (S : Fin b → Fin n) (J : Keys O q) (A V L) :
    Fill S J A V L (copies V L) (blank O) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i
  rw [same,conjugate_identity]
  exact ⟨fun x _ => (O x).node.action.one,fun x _ _ => (O x).node.action.one,
    fun x j _ _ => (OrbitTests.test_normal (O x).node.action steps j).2.2.2.1.group.1⟩

theorem atom (p : ExtraCalls.Balanced P V) (r : Response J (Rest J A) (Top J A) F (diff G S P V))
    (h : ∀ u j, Fixes (O u).A ((O u).ψ (evalPositive G S V)) (F u) j) :
    Fill S J A V 1 P F := by
  refine ⟨p,?_⟩
  intro j
  exact Prepare.again (Prepare.shifted_response r (evalPositive G S V) (.ofNat j))
    (fun u _ => h u j)

def many (O : Fin r → Orbit G steps) (F : Values O) (l : Nat) : Values O :=
  fun u => gp (O u).A (F u) l

theorem Fill.repeat (p : Fill S J A V 1 P F) (l) :
    Fill S J A V l (copies P l) (many O F l) := by
  induction l with
  | zero => exact unit _ _ _ _ _
  | succ l ih => exact ih.seq p

theorem first (G : FinGroup n) (x : Fin n) (i) :
    G.mul x (gp G x i) = gp G x (i+1) := by
  rw [Nat.add_comm i 1,gp_add,gp_one]

theorem Fill.weave (p : Fill S J A V 2 P F) (I : List Bool) :
    Fill S J A V (2*I.length) (Reduce.weave P (V++V) I) (many O F (ones I)) := by
  induction I with
  | nil => exact unit _ _ _ _ _
  | cons b I ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 2]
    cases b with
    | false =>
      exact ((unit S J A V 2).seq ih).map (fun u _ => (O u).A.one_mul _)
    | true =>
      exact (p.seq ih).map (fun u _ => first (O u).A _ _)

theorem Fill.pair (p : Fill S J A V 1 P F) :
    Fill S J A V 2 (P++V) F :=
  (p.seq (unit _ _ _ _ 1)).map (fun u _ => (O u).A.mul_one _)

theorem Fill.front (a : Fill S J A V 1 U F) (p : Fill S J A V 1 X F₁)
    (w : Fill S J A V 1 Y F₂) (I) :
    Fill S J A V (2+2*I.length) (Restore.front V U X Y I)
      (combine O (combine O F F₂) (many O F₁ (ones I))) :=
  (a.seq w).seq (p.pair.weave I)

/-! ## The reference is trivial and the variant is the specified commutator -/

theorem drop (G : FinGroup n) (x) (i) :
    G.mul (gp G x i) (gp G (G.inv x) i) = G.one := by
  induction i with
  | zero => exact G.one_mul _
  | succ i ih =>
    rw [gp,← first G (G.inv x),G.mul_assoc,← G.mul_assoc x,G.mul_inv,G.one_mul,ih]

theorem reference_value (G : FinGroup n) (x y) (i) :
    G.mul (G.mul (G.mul (G.mul G.one y) (gp G x i))
      (gp G (G.inv x) i)) (G.inv y) = G.one := by
  rw [G.one_mul,G.mul_assoc _ (gp G x i),drop,G.mul_one,G.mul_inv]

theorem variant_value (G : FinGroup n) (x y) (i) :
    G.mul (G.mul (G.mul (G.mul x y) (gp G x i))
      (gp G (G.inv x) (i+1))) (G.inv y) = comm G x y := by
  rw [gp,G.mul_assoc _ (gp G x i),← G.mul_assoc (gp G x i),drop,G.one_mul];rfl

def interval (V H X Y Z U : PositiveWord b) (I : List Bool) (i : Nat) :=
  front V H X Y I ++ (copies Z i ++ U)

def span (I : List Bool) (i : Nat) := 2+2*I.length+(i+1)

def bracket (O : Fin r → Orbit G steps) (F₁ F₂ : Values O) : Values O :=
  fun u => comm (O u).A (F₁ u) (F₂ u)

structure Quad (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (V X Y Z U : PositiveWord b) (F₁ F₂ : Values O) : Prop where
  left : Fill S J A V 1 X F₁
  right : Fill S J A V 1 Y F₂
  leftInv : Fill S J A V 1 Z (inverted O F₁)
  rightInv : Fill S J A V 1 U (inverted O F₂)

theorem Quad.variant (p : Quad S J A V X Y Z U F₁ F₂) (I) :
    Fill S J A V (span I (ones I+1)) (interval V X X Y Z U I (ones I+1))
      (bracket O F₁ F₂) := by
  have t := (p.leftInv.repeat (ones I+1)).seq p.rightInv
  apply ((p.left.front p.left p.right I).seq t).map
  intro u _
  unfold combine many inverted bracket
  rw [← (O u).A.mul_assoc _ (gp _ _ _)]
  exact variant_value _ _ _ _

theorem Quad.reference (p : Quad S J A V X Y Z U F₁ F₂) (I) :
    Fill S J A V (span I (ones I)) (interval V V X Y Z U I (ones I)) (blank O) := by
  have t := (p.leftInv.repeat (ones I)).seq p.rightInv
  apply (((unit S J A V 1).front p.left p.right I).seq t).map
  intro u _
  unfold combine many inverted blank
  rw [← (O u).A.mul_assoc _ (gp _ _ _)]
  exact reference_value _ _ _ _

end

section
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (powG ones)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced Variant diff AuxAt)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine atTime)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Operands (Change Package Fixes On Kind wanted)
variable {a b d e h i j l m n p q r s t u w B H K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}

/-! ## One interval restores the original family and has a silent reference -/

structure Piece (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (V : PositiveWord b) (L : Nat) (P W : PositiveWord b) (F : Values O) : Prop where
  variant : Variant R P W
  stands : Fill S J A V L P F
  quiet : Fill S J A V L W (blank O)
  answer : Response J A (Top J A) F (diff G S P W)

theorem Fill.quiet (p : Fill S J A V L W (blank O)) {u}
    (h : Top J A (J.key u)) :
    (O u).ψ (evalPositive G S W) = (O u).ψ (evalPositive G S (copies V L)) :=
  (ExtraCalls.passed (O u).node.action).mp (p.now.selected _ h)

theorem relative (p : Fill S J A V L P F) (w : Fill S J A V L W (blank O))
    (test : ∀ u i, AuxAt O u i → A (J.aux u i) →
      Auxiliary (O u).A (O u).ψ steps i (diff G S P W)) :
    Response J A (Top J A) F (diff G S P W) := by
  refine ⟨?_,?_,test⟩
  · intro u h
    have e := p.now.selected u h
    unfold diff at e ⊢
    rw [(O u).node.action.map_mul,(O u).node.action.inv,w.quiet h,
      ← (O u).node.action.inv,← (O u).node.action.map_mul]
    exact e
  intro u h no
  have rest : Rest J A (J.key u) :=
    ⟨h,fun e => (show TwoLeaves.Simple J (J.key u) from ⟨u,rfl⟩).disjoint e.2⟩
  apply (ExtraCalls.passed (O u).node.action).mpr
  exact ((ExtraCalls.passed (O u).node.action).mp (p.now.rest u rest no)).trans
    ((ExtraCalls.passed (O u).node.action).mp (w.now.rest u rest no)).symm

theorem front_distinct (a : Variant R X V) (Y Z U) (I I' : List Bool) (i) :
    expand R (interval V X X Y Z U I i) ≠ expand R (interval V V X Y Z U I' i) := by
  intro e
  unfold interval front at e
  rw [Transport.assoc (X++Y),Transport.assoc (V++Y),Prepare.expand_add R (X++Y),
    Prepare.expand_add R (V++Y)] at e
  exact (Prepare.distinct a (show ExtraCalls.Balanced Y Y from fun _ => rfl)).2
    (Prepare.prefix_eq _ _ ((Prepare.join a.1 (show ExtraCalls.Balanced Y Y from fun _ => rfl)).width R) e)

theorem piece (masks : AuxSums.Masks K (true::I) (false::I'))
    (joint : Reduce.Separating G gen K) (cat : Catalogue.Ready lab O)
    (fam : Family J A) (p : Quad S J A V X Y Z U F₁ F₂) (a : Variant R X V) :
    Piece S R J A V (span I (ones I+1)) (interval V X X Y Z U I (ones I+1))
      (interval V V X Y Z U I' (ones I+1)) (bracket O F₁ F₂) := by
  have l : I'.length = I.length := (Nat.succ.inj masks.length).symm
  have count : ones I' = ones I+1 := masks.same.symm
  have app := p.variant I
  have ref := p.reference I'
  rw [count,span,l] at ref
  refine ⟨⟨fun i => (app.balance i).trans (ref.balance i).symm,front_distinct a _ _ _ _ _ _⟩,
    app,ref,relative app ref ?_⟩
  intro u i ok h
  unfold interval
  rw [suffix]
  exact cancel_words masks joint (cat.valid u)
    (Operands.domain cat.covers fam p.left.now ok h)
    (Operands.domain cat.covers fam p.right.now ok h)

theorem Fill.fixed (p : Fill S J A V L P F) {u}
    (h : Top J A (J.key u)) (l) :
    Fixes (O u).A ((O u).ψ (evalPositive G S V)) (F u) l := by
  have t := (p.reads l).selected _ h
  rw [(O u).node.action.conj,Successive.epi_power (O u).node.action,p.now.selected _ h] at t
  exact t

theorem Piece.map (p : Piece S R J A V L P W F) (h : ∀ u, Top J A (J.key u) → F u = F₁ u) :
    Piece S R J A V L P W F₁ :=
  ⟨p.variant,p.stands.map h,p.quiet,Prepare.again p.answer h⟩

end

section
open SWP.Reduce (weave changes)
open SWP.SimpleQuotients (comm)
open SWP.WordMerge (copies)
open SWP.Abelian (powG ones)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced Variant diff AuxAt)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values inverted)
open SWP.Prepare (blank combine atTime)
open SWP.Affine (gp gp_add gp_mul gp_one)
open SWP.Operands (Change Package Fixes On Kind wanted)
variable {a b d e h i j l m n p q r s t u w B H K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {gen : Fin 2 → Fin n} {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q}
  {A : Fin q → Prop} {R : Dictionary 2 b} {P V W X Y Z U : PositiveWord b} {F F₁ F₂ : Values O}
  {I I' : List Bool}
variable {place : Place O T} {z₁ z₂ : Fin m} {time : Fin r → Nat} {bit : Fin r → Bool}
  {slots : Nat}

/-! ## Stretch each prepared change by blank slots to reach its return time -/

theorem inv_unit (G : FinGroup n) : G.inv G.one = G.one :=
  (G.one_mul _).symm.trans (G.mul_inv _)

theorem comm_unit (G : FinGroup n) : comm G G.one G.one = G.one := by
  rw [SimpleQuotients.comm,conjugate_one,G.mul_inv]

theorem stretch (p : Change S R J A V F X) (j)
    (h : ∀ u l, Fixes (O u).A ((O u).ψ (evalPositive G S V)) (F u) ((j+1)*l)) :
    ∃ P, Variant R P (copies V (j+1)) ∧ Fill S J A (copies V (j+1)) 1 P F := by
  have e : copies V (j+1) = V ++ copies V j := by
    rw [Nat.add_comm j,Prepare.block];rfl
  have d := Prepare.distinct p.variant (show ExtraCalls.Balanced (copies V j) (copies V j)
    from fun _ => rfl)
  rw [← e] at d
  refine ⟨_,d,atom d.1 ?_ ?_⟩
  · rw [e,suffix]; exact p.response
  intro u l
  unfold Fixes
  rw [Prepare.value,Successive.epi_power (O u).node.action,← gp_mul]
  exact h _ _

theorem invert_target (place : Place O T) (z₁ z₂ bit time e) (x) :
    wanted place z₁ z₂ bit time e .leftInv x =
      inverted O (wanted place z₁ z₂ bit time e .left) x ∧
    wanted place z₁ z₂ bit time e .rightInv x =
      inverted O (wanted place z₁ z₂ bit time e .right) x := by
  unfold inverted wanted
  by_cases h : On bit time e x
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,ite_eq_right h,inv_unit]
  exact ⟨rfl,rfl⟩

theorem four (p : Package S R J A place z₁ z₂ V bit slots time i) (j : Fin slots) :
    ∃ X Y Z U, Variant R X (copies (copies V i) (j.val+1)) ∧
      Quad S J A (copies (copies V i) (j.val+1)) X Y Z U
        (wanted place z₁ z₂ bit time (j.val+1) .left)
        (wanted place z₁ z₂ bit time (j.val+1) .right) := by
  have each (s : Kind) : ∃ P, Variant R P (copies (copies V i) (j.val+1)) ∧
      Fill S J A (copies (copies V i) (j.val+1)) 1 P (wanted place z₁ z₂ bit time (j.val+1) s) := by
    obtain ⟨P,h⟩ := p.supply j s
    exact stretch h j.val (fun x l => p.clock.fixed _ _ _ _ x)
  obtain ⟨X,a,hx⟩ := each .left
  obtain ⟨Y,_,hy⟩ := each .right
  obtain ⟨Z,_,hz⟩ := each .leftInv
  obtain ⟨U,_,hu⟩ := each .rightInv
  exact ⟨X,Y,Z,U,a,hx,hy,hz.map (fun x _ => (invert_target _ _ _ _ _ _ x).1),
    hu.map (fun x _ => (invert_target _ _ _ _ _ _ x).2)⟩

end

end SWP.Restore
