import SWP.S08OrbitComparisons.Assembly.LeafWords
import SWP.Foundations.Mathlib.Fintypes

/-! # Reference and distinct variant on an empty family -/

namespace SWP.RootWords

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.WordMerge (copies count)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest Ordinary Active Next)
open SWP.ControlGate (Values context Shape keyCost)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Periods (Test)
variable {a b c d e h i j l m n p q r s t u v w B K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X Y : PositiveWord b} {tag : Fin q → Nat}
  {cut : Test} {req : Fin N → Values O} {α β : Fin b}

def Empty (A : Fin q → Prop) := ∀ z, ¬A z

theorem swap (h : LeafWords.Apart R α β) : Variant R [β,α] [α,β] := by
  constructor
  · intro i
    exact Nat.add_comm (if β = i then 1 else 0) (if α = i then 1 else 0)
  obtain ⟨x,y,X,Y,a,d,ne⟩ := h
  change R β ++ expand R [α] ≠ R α ++ expand R [β]
  rw [a,d,List.cons_append,List.cons_append]
  exact fun e => ne (List.cons.inj e.symm).1

theorem empty (h : LeafWords.Apart R α β) (a : Empty A) :
    Solution S R J A req [α,β] := by
  intro i
  exact ⟨[β,α],swap h,fun _ t => (a _ t.2.1).elim,
    fun _ t => (a _ t).elim,fun _ _ _ t => (a _ t).elim⟩

/-- Price the positive word and the substitution for its reversed companion
separately. The order is irrelevant for the second length. -/
structure Cost (I : Dictionary b b) (P : PositiveWord b) (L : Nat) : Prop where
  plain : P.length ≤ L
  inverse : (expand I P).length ≤ L

theorem Cost.mono (p : Cost I P L) (h : L ≤ M) : Cost I P M :=
  ⟨Nat.le_trans p.plain h,Nat.le_trans p.inverse h⟩

theorem Cost.add (p : Cost I P L) (q : Cost I V M) : Cost I (P++V) (L+M) := by
  constructor
  · rw [List.length_append]
    exact Nat.add_le_add p.plain q.plain
  rw [Prepare.expand_add,List.length_append]
  exact Nat.add_le_add p.inverse q.inverse

theorem Cost.transfer (p : Cost I P L) (h : ExtraCalls.Balanced V P) : Cost I V L :=
  ⟨Nat.le_trans (Nat.le_of_eq h.length) p.plain,Nat.le_trans (Nat.le_of_eq (h.width I)) p.inverse⟩

theorem Cost.repeat (p : Cost I P L) (h : i ≤ M) : Cost I (copies P i) (M*L) := by
  constructor
  · rw [WordMerge.copies_length]
    exact Nat.mul_le_mul h p.plain
  rw [Prepare.expanded_copies]
  exact Nat.mul_le_mul h p.inverse

/-! ## Inverse companions on earlier actions, including balanced variants -/

def star (I : Dictionary b b) (P : PositiveWord b) := expand I (Transport.rev P)

theorem reverse_count (P : PositiveWord b) : ExtraCalls.Balanced (Transport.rev P) P := by
  intro i
  unfold count
  induction P with
  | nil => rfl
  | cons j P ih =>
    rw [Transport.rev,WordMerge.weight_append,ih,Nat.add_comm]
    rfl

theorem star_length (I : Dictionary b b) (P : PositiveWord b) :
    (star I P).length = (expand I P).length := (reverse_count P).width I

theorem Cost.star (p : Cost I P L) : (RootWords.star I P).length ≤ L :=
  Nat.le_trans (Nat.le_of_eq (star_length _ _)) p.inverse

theorem star_eval (good : o.good S I) (P : PositiveWord b) :
    o.ψ (evalPositive G S (star I P)) = o.A.inv (o.ψ (evalPositive G S P)) := by
  rw [AltLoops.evaluate o.node.action,AltLoops.evaluate o.node.action,star,AltInvert.evaluate]
  exact OneSplit.reversal (fun i => (inv_eq_of_mul_eq_one o.A (good i)).symm) _

theorem star_add (I : Dictionary b b) (P Q : PositiveWord b) :
    star I (P++Q) = star I Q ++ star I P := by
  rw [star,Transport.flip,Prepare.expand_add];rfl

def Done (S : Fin b → Fin n) (R : Dictionary 2 b) (I : Dictionary b b)
    (J : Keys O q) (A : Fin q → Prop) (req : Fin N → Values O) (L : Nat) :=
  ∃ V, Cost I V L ∧ Solution S R J A req V

theorem Done.mono (p : Done S R I J A req L) (h : L ≤ M) : Done S R I J A req M := by
  obtain ⟨V,l,a⟩ := p
  exact ⟨V,l.mono h,a⟩

/-- The first two trees require no stored inverse. -/
def forgetful (b : Nat) : Dictionary b b := fun _ => []

theorem free (p : P.length ≤ L) : Cost (forgetful b) P L := by
  have l : Small (forgetful b) 0 := fun _ => Nat.le_refl 0
  have h := AltInvert.expand_length l P
  rw [Nat.mul_zero] at h
  exact ⟨p,Nat.le_trans h (Nat.zero_le _)⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.WordMerge (copies count)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest Ordinary Active Next)
open SWP.ControlGate (Values context Shape keyCost)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Periods (Test)
variable {a b c d e h i j l m n p q r s t u v w B K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X Y : PositiveWord b} {tag : Fin q → Nat}
  {cut : Test} {req : Fin N → Values O} {α β : Fin b}

/-! ## One request list and restoration with its companion bound -/

structure Frame (K s v : Nat) (gen : Fin 2 → Fin n) (lab : Nat → Model → Nat)
    (O : Fin r → Orbit G steps) (req : Fin N → Values O) : Prop where
  big : 2 ≤ K
  sch : Projective.Schreier
  ore : ModelProbes.SimpleInputs
  cls : ClassWidth v
  joint : Reduce.Separating G gen K
  cat : Catalogue.Ready lab O
  size : N ≤ K^s
  unit : ∃ i, ∀ x, req i x = (O x).A.one

theorem Frame.prior (h : Frame K s v gen lab O req) :
    ∀ x y, Prior O x y ∨ ¬Prior O x y := h.cat.cases h.sch

theorem Frame.unitAt (h : Frame K s v gen lab O req) (J : Keys O q) (A) :
    Prepare.Identity J A req := by
  obtain ⟨i,e⟩ := h.unit
  exact ⟨i,fun x _ => e x⟩

theorem Frame.pos (h : Frame K s v gen lab O req) : 0 < K :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) h.big

def Reinstall (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b)
    (J : Keys O q) (A : Fin q → Prop) (req : Fin N → Values O) :=
  ∀ V, Solution S R J (Rest J A) req V →
    ∀ i, Restore.Request (context S J (Rest J A) req V (K^c)) K c s (req i)

theorem reinstall (h : Frame K s v gen lab O req) (keys : q ≤ K^s) (fam : Family J A)
    (p : Done S R I J (Rest J A) req L) (data : Reinstall K c s S R J A req) :
    Done S R I J A req (K^Restore.factorPower c v s*L) := by
  obtain ⟨V,l,sol⟩ := p
  obtain ⟨i,W,le,e,a⟩ := Restore.restore_balanced h.big keys h.size h.sch h.ore h.cls
    h.joint h.cat fam sol (h.unitAt _ _) (data _ sol)
  exact ⟨W,(l.repeat le).transfer e,a⟩

theorem cost_slots {D : Dictionary b a} {W : PositiveWord a}
    (slots : ∀ i, Cost I (D i) L) (le : W.length ≤ M) :
    Cost I (expand D W) (M*L) := by
  apply Cost.mono (M:=M*L) (L:=W.length*L) _ (Nat.mul_le_mul_right L le)
  clear le
  induction W with
  | nil =>
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons i w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (slots i).add ih

/-- The same slot bound prices both the row and its inverse. -/
def Slots (I : Dictionary b b) (L M : Nat) (P : PositiveWord b) :=
  ∃ a, ∃ D : Dictionary b a, ∃ W : PositiveWord a, P = expand D W ∧ W.length ≤ M ∧
    ∀ i, Cost I (D i) L

theorem Slots.cost (p : Slots I L M P) : Cost I P (M*L) := by
  obtain ⟨_,_,_,rfl,l,w⟩ := p
  exact cost_slots w l

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.WordMerge (copies count)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest Ordinary Active Next)
open SWP.ControlGate (Values context Shape keyCost)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Periods (Test)
variable {a b c d e h i j l m n p q r s t u v w B K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X Y : PositiveWord b} {tag : Fin q → Nat}
  {cut : Test} {req : Fin N → Values O} {α β : Fin b}
open SWP.ExtraCalls (Path Edge Split Call Needed Pin either both)
open SWP.TwoLeaves (either_of)
variable {sp : Split O q t} {pin : ∀ x, Pin (O x)} {refs : Fin steps.length → PositiveWord b}
  {pairs : Fin steps.length → PositiveWord b × PositiveWord b}

/-! ## Every auxiliary recursive call is a decidable closed family -/

theorem path_cases (J : Keys O q) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (u : Fin q) (i : Nat) (z : Fin q) (l : J.level z ≤ i) :
    Path J u z ∨ ¬Path J u z := by
  induction i generalizing z with
  | zero => exact .inr (fun p => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le p.lt l))
  | succ i ih =>
    rcases TwoLeaves.compareEdge J pr u z with e|no
    · exact .inl (.one e)
    have can (w : Fin q) : (Path J u w ∧ Edge J w z) ∨ ¬(Path J u w ∧ Edge J w z) := by
      rcases TwoLeaves.compareEdge J pr w z with e|n
      · exact both (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le e.1 l))) (.inl e)
      exact .inr (fun h => n h.2)
    rcases either can with ⟨_,p,e⟩|bad
    · exact .inl (.step p e)
    apply Or.inr
    intro h
    cases h with
    | one e => exact no e
    | step p e => exact bad ⟨_,p,e⟩

theorem call_family (sp : Split O q t) (i : Nat) : Family sp.Z (Call sp i) := by
  refine ⟨fun h p => h.closed p,?_,?_⟩
  · intro u a
    obtain ⟨_,_,path⟩ := a.trace
    exact TwoLeaves.first path
  intro u
  have cmp (z) := path_cases sp.Z sp.decidePrior u _ z (Nat.le_refl _)
  apply either_of (ExtraCalls.selected _ _ _)
  apply either_of (either (fun z => both (ExtraCalls.selected _ _ z) (cmp z)))
  apply either
  intro x
  apply both _ (cmp _)
  apply both (sp.decideActive x)
  exact (ExtraCalls.hits_cases sp.T (sp.D x)).elim
    (fun e => .inr (fun n => n e)) (fun n => .inl n)

/-- The left subtree supplies the negative branch and each extra call.
The bound and list of requests are shared by all the calls. -/
def Below (S : Fin b → Fin n) (R : Dictionary 2 b) (I : Dictionary b b)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Test)
    (req : Fin N → Values O) (L : Nat) :=
  ∀ dir B, Family J B → Next J tag A cut dir B → Done S R I J B req L

theorem Below.ordinary (p : Below S R I J A tag cut req L) (fam : Family J A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) (dir) :
    Done S R I J (Ordinary J tag A cut dir) req L :=
  p dir _ (fam.child pr)
    (TwoLeaves.ordinary (TwoLeaves.frontier fam.closed fam.idx fam.cases pr))

theorem Below.extra (p : Below S R I sp.Z A tag cut req L)
    (active : ∀ x, sp.active x → Active sp.Z A (sp.Z.key x)) (j) :
    Done S R I sp.Z (Call sp j) req L :=
  p false _ (call_family sp j) (TwoLeaves.extra active j)

end

section
open SWP.PositiveWalk
open SWP.AltInvert (Dictionary expand)
variable {b a B L M K e c : Nat} {I : Dictionary b b} {P V : PositiveWord b}

/-! ## Cutting a cost bound into slots

A short positive word may have a long companion. Charge their combined
length, and close each slot just before it would overflow. Except for
the first slot each one is at least half full. -/

def mass (I : Dictionary b b) (P : PositiveWord b) := P.length + (expand I P).length

theorem mass_add (I : Dictionary b b) (P V : PositiveWord b) :
    mass I (P ++ V) = mass I P + mass I V := by
  unfold mass
  rw [Prepare.expand_add,List.length_append,List.length_append]
  omega

theorem chunks (small : ∀ i, 2 * mass I [i] ≤ B) (P : PositiveWord b) :
    ∃ Q : PositiveWord b, ∃ xs : List (PositiveWord b),
      (Q :: xs).flatten = P ∧ (∀ V ∈ Q :: xs, mass I V ≤ B) ∧
        xs.length * B + 2 * mass I Q ≤ 2 * mass I P := by
  induction P with
  | nil =>
    exact ⟨[],[],rfl,by simp [mass,expand],by simp⟩
  | cons i P ih =>
    obtain ⟨Q,xs,eq,cost,len⟩ := ih
    have low := small i
    have high := cost Q (by simp)
    have e (X : PositiveWord b) : mass I (i :: X) = mass I [i] + mass I X :=
      mass_add I [i] X
    by_cases fit : mass I [i] + mass I Q ≤ B
    · refine ⟨i::Q,xs,congrArg (List.cons i) eq,?_,?_⟩
      · intro V mem
        rcases List.mem_cons.mp mem with rfl | rest
        · rw [e]
          exact fit
        exact cost V (List.mem_cons_of_mem _ rest)
      rw [e Q,e P]
      omega
    refine ⟨[i],Q::xs,congrArg (List.cons i) eq,?_,?_⟩
    · intro V mem
      rcases List.mem_cons.mp mem with rfl | rest
      · omega
      exact cost V rest
    rw [List.length_cons,Nat.succ_mul,e P]
    omega

theorem expanded (F : Dictionary b a) (w : PositiveWord a) :
    expand F w = (w.map F).flatten := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [expand,List.map_cons,List.flatten_cons,ih]

theorem Cost.slots (cost : Cost I P (K^e * B)) (big : 2 ≤ K) (pos : 0 < B)
    (small : ∀ i, 2 * mass I [i] ≤ B) (le : e+3 ≤ c) :
    Slots I B (K^c) P := by
  obtain ⟨Q,xs,eq,fit,len⟩ := chunks small P
  let ys := Q::xs
  refine ⟨ys.length,ys.get,List.finRange _,?_,?_,?_⟩
  · rw [expanded,List.map_get_finRange]
    exact eq.symm
  · have lt : xs.length ≤ 4 * K^e := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_assoc]
      unfold mass at len
      have hm := cost.plain
      have hi := cost.inverse
      omega
    rw [List.length_finRange]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < K) le)
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big 3))
    have z : 0 < K^e := Nat.pow_pos (by omega)
    change xs.length+1 ≤ K^e * 8
    omega
  intro i
  have l := fit _ (ys.get_mem i)
  unfold mass at l
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) l,Nat.le_trans (Nat.le_add_left _ _) l⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.WordMerge (copies count)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest Ordinary Active Next)
open SWP.ControlGate (Values context Shape keyCost)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Periods (Test)
variable {a b c d e h i j l m n p q r s t u v w B K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X Y : PositiveWord b} {tag : Fin q → Nat}
  {cut : Test} {req : Fin N → Values O} {α β : Fin b}
open SWP.ExtraCalls (Path Edge Split Call Needed Pin either both)
open SWP.TwoLeaves (either_of)
variable {sp : Split O q t} {pin : ∀ x, Pin (O x)} {refs : Fin steps.length → PositiveWord b}
  {pairs : Fin steps.length → PositiveWord b × PositiveWord b}
variable {F : Fin r → Nat}

/-! ## Preparation and length bounds for the witness pairs in extra calls -/

def pinPower (c s : Nat) := c + ControlGate.partCost c s + c + 1

def PinData (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b)
    (sp : Split O q t) (pin : ∀ x, Pin (O x)) (req : Fin N → Values O) :=
  ∀ j : Fin steps.length, Needed sp j.val → ∀ V,
    Solution S R sp.Z (Call sp j.val) req V →
    ControlGate.Program (context S sp.Z (Call sp j.val) req V (K^c)) K c s c
      (fun x => (O x).ψ (pin x).lift)

theorem prepare_calls (h : Frame K s v gen lab O req) (keys : q ≤ K^s)
    (p : Below S R I sp.Z A tag cut req L)
    (active : ∀ x, sp.active x → Active sp.Z A (sp.Z.key x))
    (pins : PinData K c s S R sp pin req) :
    ∃ refs, (∀ j, Cost I (refs j) L) ∧ ExtraCalls.Ready S R sp pin refs (K^pinPower c s) := by
  obtain ⟨refs,use⟩ := CosetWords.finite_selection
    (fun j : Fin steps.length => fun V => Cost I V L ∧ Solution S R sp.Z (Call sp j.val) req V)
    (fun j => p.extra active j.val)
  refine ⟨refs,fun j => (use j).1,?_⟩
  intro j need
  exact ControlGate.Program.pins h.big (Nat.le_refl _) keys (call_family sp j.val)
    h.prior (use j).2 (h.unitAt _ _) (pins _ need _ (use j).2)

def PairCost (I : Dictionary b b) (L : Nat) (pair : PositiveWord b × PositiveWord b) :=
  Cost I pair.1 L ∧ Cost I pair.2 L

theorem pair_cost (p : ExtraCalls.Family S R sp pin refs M pairs)
    (bound : ∀ j, Cost I (refs j) L) (j) : PairCost I (M*L) (pairs j) := by
  rcases ExtraCalls.needed sp j.val with need|no
  · obtain ⟨m,le,e,d,_⟩ := (p j).1 need
    have l : Cost I (pairs j).2 (M*L) := by rw [e];exact (bound j).repeat le
    exact ⟨l.transfer d.1,l⟩
  rw [(p j).2 no]
  exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,⟨Nat.zero_le _,Nat.zero_le _⟩⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.WordMerge (copies count)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest Ordinary Active Next)
open SWP.ControlGate (Values context Shape keyCost)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Periods (Test)
variable {a b c d e h i j l m n p q r s t u v w B K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X Y : PositiveWord b} {tag : Fin q → Nat}
  {cut : Test} {req : Fin N → Values O} {α β : Fin b}
open SWP.ExtraCalls (Path Edge Split Call Needed Pin either both)
open SWP.TwoLeaves (either_of)
variable {sp : Split O q t} {pin : ∀ x, Pin (O x)} {refs : Fin steps.length → PositiveWord b}
  {pairs : Fin steps.length → PositiveWord b × PositiveWord b}
variable {F : Fin r → Nat}
open SWP.OneSplit (Headers Rows branch)
open SWP.Prepare (copiesFor)
variable {Z : Keys O Q}
variable {xs : List (PositiveWord b)}
open SWP.OrbitBudget (Fee)
variable {ys : List Fee}

/-! ## Local inputs to the nondegenerate split and its polynomial price -/

def header (K c s : Nat) := copiesFor (K^c) (K^keyCost c s)

def prefixPower (c s : Nat) := keyCost c s + c + 1

def mixPower (c s : Nat) := prefixPower c s + (c + pinPower c s) + 1

def factor (c s v : Nat) := Restore.factorPower c v s + mixPower c s

theorem header_price (big : 2 ≤ K) (c s : Nat) : header K c s ≤ K^prefixPower c s :=
  (Prepare.pay big (Nat.le_refl _) (Nat.le_refl _)).2

theorem mix_price (big : 2 ≤ K) (c s L : Nat) :
    header K c s * L + K^c*(K^pinPower c s*L) ≤ K^mixPower c s*L := by
  have a : Gate.Bound K (prefixPower c s) (header K c s) := ⟨header_price big c s⟩
  have b : Gate.Bound K (c+pinPower c s) (K^c*K^pinPower c s) := ⟨Nat.le_of_eq
    (Nat.pow_add _ _ _).symm⟩
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (a.plus b big).le

def Shapes (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b)
    (J : Keys O q) (A : Fin q → Prop) (req : Fin N → Values O) :=
  ∀ V, Solution S R J A req V → ∀ i, Shape (context S J A req V (K^c)) K c s (req i)

def Column (K c s : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b) (I : Dictionary b b)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Test)
    (req : Fin N → Values O) (L : Nat) :=
  ∀ W, Cost I W L → Solution S R J (Ordinary J tag A cut true) req W →
  ∀ V, Cost I V L → Solution S R J (Ordinary J tag A cut false) req V →
  ∀ P, Headers S R J A tag cut req P (copies V (header K c s)) →
    ∃ m n Z, Rows S J A req P (copies V (header K c s)) m (branch J A tag cut true) G.one Z n ∧
      Slots I (K^pinPower c s*L) (K^c) Z

end

end SWP.RootWords
