import SWP.S08OrbitComparisons.Root.Trials.FromTrials

/-! # Finite request lists at either end of a split -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch side)
open SWP.ExtraCalls (Keys Variant)
open SWP.TwoLeaves (Ordinary)
open SWP.LastTree (Response Top)
open SWP.ControlGate (Values Place Board)
variable {n l m q r t K C e h N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat}
  {cut : Periods.Test} {x : Fin r} {T : FinGroup m} {dir : Bool} {P V : PositiveWord l}

/-- All requests available at a fixed end use the same reference. No bound on
the number of possible requests is needed. Only one is made at a given slot. -/
def Can (S : Fin l → Fin n) (E : Dictionary 2 l) (J : Keys O q)
    (A : Fin q → Prop) (dir : Bool) (P : PositiveWord l) (f : Values O) :=
  ∃ V, Variant E V P ∧ Response J A (Top J A) f
    (Prepare.compareAt G S V P (TwoEnds.endOf dir))

def Supported (own : Fin r → Prop) (f : Values O) :=
  ∀ x, ¬own x → f x = (O x).A.one

variable {own : Fin r → Prop}

noncomputable def list (S : Fin l → Fin n) (E : Dictionary 2 l) (J : Keys O q)
    (A : Fin q → Prop) (dir : Bool) (P : PositiveWord l) (own : Fin r → Prop) :
    Σ N, Fin N → Values O := by
  classical
  let R := {f : Values O // Can S E J A dir P f ∧ Supported own f}
  let _ : Fintype R := Fintype.ofFinite _
  exact ⟨Fintype.card R,fun i => ((Fintype.equivFin R).symm i).val⟩

noncomputable def board (S : Fin l → Fin n) (E : Dictionary 2 l) (J : Keys O q)
    (A : Fin q → Prop) (dir : Bool) (P : PositiveWord l) (own : Fin r → Prop) (H : Nat) :
    Board O q (list S E J A dir P own).1 :=
  ⟨J,A,(list S E J A dir P own).2,evalPositive G S P,H⟩

variable {H : Nat} {f : Values O}

theorem served (S : Fin l → Fin n) (E : Dictionary 2 l) (J : Keys O q) (A dir P own H) :
    TwoEnds.Served S E J A (board S E J A dir P own H).req P dir := by
  classical
  let R := {f : Values O // Can S E J A dir P f ∧ Supported own f}
  let _ : Fintype R := Fintype.ofFinite _
  exact fun i => ((Fintype.equivFin R).symm i).property.1

theorem supported (S : Fin l → Fin n) (E : Dictionary 2 l) (J : Keys O q) (A dir P own H) :
    ∀ i, Supported own ((board S E J A dir P own H).req i) := by
  classical
  let R := {f : Values O // Can S E J A dir P f ∧ Supported own f}
  let _ : Fintype R := Fintype.ofFinite _
  exact fun i => ((Fintype.equivFin R).symm i).property.2

theorem Can.index (ok : Can S E J A dir P f) (off : Supported own f) (H) :
    ∃ i, (board S E J A dir P own H).req i = f := by
  classical
  let R := {f : Values O // Can S E J A dir P f ∧ Supported own f}
  let _ : Fintype R := Fintype.ofFinite _
  let g : R := ⟨f,ok,off⟩
  refine ⟨Fintype.equivFin R g,?_⟩
  exact congrArg Subtype.val ((Fintype.equivFin R).symm_apply_apply g)

theorem Can.slot {u : Place O T} {bit : Fin r → Bool}
    (ok : ∀ y, Can S E J A dir P (ControlGate.copy O bit (u.constant y)))
    (off : ∀ x, ¬own x → ∀ y, u.put x y = (O x).A.one) (D H) :
    ControlGate.Slot (board S E J A dir P own H) u D bit := by
  choose addr h using fun y => (ok y).index (own:=own)
    (fun x hx => by rw [ControlGate.copy,Place.constant,off x hx,ite_self]) H
  exact ⟨addr,fun x _ y _ => congrFun (h y) x⟩

variable {want : Values O} {g : Fin n}
theorem onBranch (h : branch J A tag cut dir x) :
    Top J (Ordinary J tag A cut dir) (J.key x) :=
  ⟨h.1.1,⟨h.1.2.1,fun _ => h.2⟩,fun i m => h.1.2.2 i m.1⟩

theorem restricted (value : Response J (Ordinary J tag A cut dir)
    (Top J (Ordinary J tag A cut dir)) want g)
    (off : ∀ x, ¬branch J A tag cut dir x → want x = (O x).A.one) :
    Response J (Ordinary J tag A cut dir) (side J A tag cut dir) want g := by
  refine ⟨fun x hx => value.selected x (onBranch hx),?_,value.auxiliary⟩
  intro x hx miss
  by_cases top : Top J (Ordinary J tag A cut dir) (J.key x)
  · exact (value.selected x top).trans (off _ miss)
  exact value.rest x hx top

theorem selected (value : Response J (Ordinary J tag A cut dir)
    (side J A tag cut dir) want g)
    (off : ∀ x, ¬branch J A tag cut dir x → want x = (O x).A.one) :
    Response J (Ordinary J tag A cut dir) (Top J (Ordinary J tag A cut dir)) want g := by
  refine ⟨?_,fun x hx no => value.rest x hx (fun m => no (onBranch m)),value.auxiliary⟩
  intro x hx
  by_cases hit : branch J A tag cut dir x
  · exact value.selected x hit
  exact (value.rest x hx.2.1 hit).trans (off _ hit).symm

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Place)
open SWP.RootBatch (Split)
variable {n l b q r t K C e L h s z v d : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {early : Bool}
open SWP.RootBatch (flag)
open SWP.CosetReader (Wire)
variable {own : Fin r → Prop}

/-! ## Selecting the model, orbit size and output position -/

def Here (M : Index K C O) (own : Fin r → Prop) (j : Fin M.size) (d : Nat) (x : Fin r) :=
  own x ∧ M.index x = j ∧ (O x).node.b = d

def Region (M : Index K C O) (own : Fin r → Prop) (j : Fin M.size) (d : Nat) :=
  ∃ x, Here M own j d x

namespace Region
variable (R : Region M own j d)

theorem size (lab : Labels M) (R : Region M own j d) : d ≤ K^2 := by
  obtain ⟨x,_,_,rfl⟩ := R
  exact lab.small x

theorem pos (lab : Labels M) (R : Region M own j d) : 0 < d := by
  obtain ⟨x,_,_,rfl⟩ := R
  exact lab.positive x

/-- Outside this class use a real member for the table calculations.
The placements at those orbits are trivial. -/
noncomputable def rep (R : Region M own j d) (x : Fin r) : Fin r := by
  classical
  exact if Here M own j d x then x else Classical.choose R

theorem here (R : Region M own j d) (x : Fin r) : Here M own j d (R.rep x) := by
  unfold rep
  split
  · assumption
  exact Classical.choose_spec R

theorem fixed (R : Region M own j d) (hx : Here M own j d x) : R.rep x = x :=
  ite_eq_left hx

noncomputable def place (R : Region M own j d) (a : Book lab e t) (i : Fin d) :
    Place O (group M j) := by
  classical
  let u := i.castLE (R.size lab)
  refine ⟨fun x y => if Here M own j d x then (a.pts.place j u).put x y else (O x).A.one,?_⟩
  intro x
  by_cases hx : Here M own j d x
  · simp only [hx,ite_true]
    exact (a.pts.place j u).point x
  exact .inl (fun _ _ => ite_eq_right hx)

theorem at_place (R : Region M own j d) (a : Book lab e t) (i : Fin d)
    (hx : Here M own j d x) (y) :
    (R.place a i).put x y = (a.pts.place j (i.castLE (R.size lab))).put x y :=
  ite_eq_left hx

theorem away (R : Region M own j d) (a : Book lab e t) (i : Fin d)
    (hx : ¬Here M own j d x) (y) : (R.place a i).put x y = (O x).A.one :=
  ite_eq_right hx

end Region

variable (u : Split K h s z v early S E I J A tag cut a L)
include u

theorem key_room : 3 ≤ ControlGate.testDepth q q := by
  obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := u.both
  have ne : J.key x ≠ J.key y := by
    intro e
    rw [e,hy] at hx
    contradiction
  have nd := fun a => ne (Fin.ext a)
  have big : 2 ≤ q := by omega
  have k := DyadicCalendar.ceilLog_positive big
  unfold ControlGate.testDepth
  omega

theorem dimension (d : Nat) (pos : 0 < d) (le : d ≤ K^2) :
    Wire a.bits 2 (fun x => (O x).node.b = d) := by
  obtain ⟨_,ind⟩ := u.index
  obtain ⟨i,hi⟩ := ind.point ⟨d-1,by omega⟩
  have lo : Wire a.bits 1 (fun x => d ≤ (O x).node.b) := by
    apply ((Wire.bit a.bits i).mono (by decide : 0 ≤ 1)).congr
    intro x
    rw [hi]
    simp only
    omega
  have up : Wire a.bits 1 (fun x => ¬ d < (O x).node.b) := by
    by_cases hd : d < K^2
    · obtain ⟨k,hk⟩ := ind.point ⟨d,hd⟩
      exact ((Wire.bit a.bits k).congr hk).neg
    exact (Wire.constant _ _ True).congr (fun x =>
      ⟨fun _ lt => hd (Nat.lt_of_lt_of_le lt (lab.small x)),fun _ => trivial⟩)
  exact (lo.both up).congr (fun x => by omega)

omit u in
theorem flag_wire (a : Book lab e t) (bit) :
    Wire a.bits 0 (fun x => flag (a.bits x) bit = true) := by
  cases bit with
  | none => exact (Wire.constant _ _ True).congr (fun _ => ⟨fun _ => rfl,fun _ => trivial⟩)
  | some i => exact Wire.bit _ i

theorem test (R : Region M own j d) (bit : Option (Fin t)) :
    Wire a.bits (ControlGate.testDepth q q)
      (fun x => (O x).node.b = d ∧ flag (a.bits x) bit = true) :=
  ((dimension u d (R.pos lab) (R.size lab)).both
    ((flag_wire a bit).mono (Nat.zero_le _))).mono (key_room u)

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch side)
open SWP.ExtraCalls (Keys)
open SWP.TwoLeaves (Ordinary)
open SWP.LastTree (Solution)
open SWP.ControlGate (Values Place Stock Board)
open SWP.RootWords (Cost)
open SWP.RootBatch (Split)
open SWP.WordMerge (copies)
variable {n l m b q r t K C e L h s z v d p N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {j : Fin M.size} {x : Fin r} {early dir : Bool}
  {P V : PositiveWord l}
open SWP.RootBatch (flag)
variable {own : Fin r → Prop}
open SWP.ControlGate (copy)
open SWP.RootWords (header prefixPower)

/-! ## Preparing the two ordinary children at opposite ends -/

noncomputable abbrev child (S : Fin l → Fin n) (E : Dictionary 2 l)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Periods.Test)
    (dir : Bool) (P : PositiveWord l) (K e : Nat) :=
  board S E J (Ordinary J tag A cut dir) dir P (branch J A tag cut dir) (K^e)

def Available (a : Book lab e t) (Γ : Board O q N) (own : Fin r → Prop) :=
  (∃ i, ∀ x, Γ.req i x = (O x).A.one) ∧
  ∀ {j d} (R : Region M own j d) (i : Fin d),
    Stock Γ (R.place a i) (a.offers j).probes a.bits

theorem selection (fam : LastTree.Family J A) (tag cut dir) :
    ExtraCalls.Selection J (Ordinary J tag A cut dir) (side J A tag cut dir) := by
  have pr := fun x y => Classical.em (Earlier.Prior O x y)
  have f := fam.rest pr
  exact OneSplit.side_choice (LastTree.top f.closed f.idx f.cases pr) _ _ _

variable (u : Split K h s z v early S E I J A tag cut a L)
include u

theorem prepare {f : Values O} (sol : Solution S E J (Ordinary J tag A cut dir) a.req V)
    (off : ∀ x, ¬branch J A tag cut dir x → f x = (O x).A.one)
    (w : ControlGate.Gated (a.board J (Ordinary J tag A cut dir) (evalPositive G S V) e)
      (K^ControlGate.keyCost e s) (branch J A tag cut dir) f) :
    Can S E J (Ordinary J tag A cut dir) dir (copies V (header K e s)) f := by
  have pr := fun x y => Classical.em (Earlier.Prior O x y)
  have sel := selection u.fam tag cut dir
  obtain ⟨i,hi⟩ := a.unit
  obtain ⟨B,b,r⟩ := (w.control sel).realize sel (u.fam.child pr) pr sol
    ⟨i,fun x _ => hi x⟩ (TwoEnds.endOf dir)
  exact ⟨B,b,selected r off⟩

theorem offer (sol : Solution S E J (Ordinary J tag A cut dir) a.req V)
    (R : Region M (branch J A tag cut dir) j d) (i : Fin d) (bit : Option (Fin t)) (y) :
    Can S E J (Ordinary J tag A cut dir) dir (copies V (header K e s))
      (copy O (fun x => flag (a.bits x) bit) ((R.place a i).constant y)) := by
  let sel := selection u.fam tag cut dir
  let b := a.board J (Ordinary J tag A cut dir) (evalPositive G S V) e
  let w := i.castLE (R.size lab)
  let _ := (a.offers j).cases
  obtain ⟨_,cost,data⟩ := (a.offers j).data.reader
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 2) u.big
  have stock : Stock b (a.pts.place j w) (a.offers j).probes a.bits :=
    a.stock pos (Nat.le_refl e) _ _
  have key := u.record.membership sel.cases
  have g := (stock.mask data (key.both (test u R bit))).constant data y
  have off (x) (hx : ¬branch J A tag cut dir x) :
      copy O (fun x => flag (a.bits x) bit) ((R.place a i).constant y) x = (O x).A.one := by
    rw [copy,Place.constant,R.away a i (fun h => hx h.1),ite_self]
  apply prepare u sol off
  obtain ⟨f,p,hf⟩ := g.mono (ControlGate.key_bound u.big u.keys u.keys cost)
  refine ⟨f,p,?_⟩
  intro x top
  rcases hf x top with ⟨⟨active,hd,on⟩,eq⟩|⟨no,eq⟩
  · refine .inl ⟨active,?_⟩
    rw [eq,copy,ite_eq_left on,Place.constant,Place.constant]
    by_cases m : M.index x = j
    · exact (R.at_place a i ⟨active,m,hd⟩ _).symm
    rw [a.pts.other _ _ x m,R.away a i (fun h => m h.2.1)]
  by_cases active : branch J A tag cut dir x
  · refine .inl ⟨active,?_⟩
    rw [eq,copy,Place.constant]
    split
    · rename_i on
      exact (R.away a i (fun h => no ⟨active,h.2.2,on⟩) _).symm
    rfl
  exact .inr ⟨active,eq⟩

theorem initial (dir : Bool) :
    ∃ P, Cost I P (K^prefixPower e s * L) ∧
      Available a (child S E J A tag cut dir P K e) (branch J A tag cut dir) := by
  obtain ⟨V,cost,sol⟩ := u.child dir
  let P := copies V (header K e s)
  have one : Can S E J (Ordinary J tag A cut dir) dir P (Prepare.blank O) := by
    apply prepare u sol (fun _ _ => rfl)
    refine ⟨_,ControlGate.Spell.one _ _,?_⟩
    intro x _
    rcases Classical.em (branch J A tag cut dir x) with h | h
    · exact .inl ⟨h,rfl⟩
    exact .inr ⟨h,rfl⟩
  obtain ⟨i,hi⟩ := one.index (own:=branch J A tag cut dir) (fun _ _ => rfl) (K^e)
  refine ⟨P,cost.repeat (RootWords.header_price u.big e s),⟨i,fun x => congrFun hi x⟩,?_⟩
  intro j d R y
  let _ := (a.offers j).cases
  exact ControlGate.supply (a.offers j).data
    (Nat.lt_of_lt_of_le (by decide) u.big) lab.small (a.offers j).price
    (fun k => Can.slot (offer u sol R y none) (fun _ h => R.away a y (fun z => h z.1)) _ _)
    (fun k i => Can.slot (offer u sol R y (some k)) (fun _ h => R.away a y (fun z => h z.1)) _ _)

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n m b q r t K C e h z d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {a : Book lab e t}
  {A : Fin q → Prop} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}
variable {own : Fin r → Prop}
open SWP.BaseAction (base)
open SWP.ReadingShift (singleton)
variable {g g' : Fin n} {u : Naming o T d}

/-! ## Reading the base group in the requested coordinates -/

theorem normal (o : Orbit G steps) : CoreNormal G (base o) := by
  intro g x
  refine ⟨fun h => ?_,(BaseAction.normal o).stable g trivial x⟩
  have e := (BaseAction.normal o).stable (G.inv g) trivial _ h
  rwa [← conjugate_mul,G.inv_mul,conjugate_one] at e

theorem equal (u : Naming o T d) (a : base o g) (b : base o g') :
    o.ψ g = o.ψ g' ↔ ∀ i, u.π i g = u.π i g' := by
  rw [BaseAction.same o a b]
  constructor
  · intro eq i
    exact (u.coord.iso (u.order i)).2 _ _ (by rw [u.square,u.square,eq])
  intro eq i
  obtain ⟨j,rfl⟩ := u.order.surjective i
  rw [← u.square,← u.square,eq]

def At (u : Naming o T d) (z : Fin o.m) (f : Fin d → Fin m) :=
  ∃ g, base o g ∧ o.ψ g = z ∧ ∀ i, u.π i g = f i

namespace At
variable {f f' : Fin d → Fin m} {b b' : Fin o.m}

theorem actual (p : At u (o.ψ g) f) : base o g ∧ ∀ i, u.π i g = f i := by
  obtain ⟨y,h,e,c⟩ := p
  have hg : base o g := by unfold base; rw [← e]; exact h
  exact ⟨hg,fun i => ((equal u h hg).mp e i).symm.trans (c i)⟩

theorem eq (p : At u b f) (p' : At u b' f) : b = b' := by
  obtain ⟨y,h,rfl,c⟩ := p
  obtain ⟨y',h',rfl,c'⟩ := p'
  exact (equal u h h').mpr (fun i => (c i).trans (c' i).symm)

theorem one (u : Naming o T d) : At u o.A.one (fun _ => T.one) :=
  ⟨G.one,u.coords.normal.group.1,o.node.action.one,
    fun i => Section.Hom.one (u.coords.onto i).mul u.coords.normal.group⟩

theorem mul (p : At u b f) (p' : At u b' f') :
    At u (o.A.mul b b') (fun i => T.mul (f i) (f' i)) := by
  obtain ⟨y,h,rfl,c⟩ := p
  obtain ⟨y',h',rfl,c'⟩ := p'
  exact ⟨_,u.coords.normal.group.2.1 _ _ h h',o.node.action.map_mul _ _,
    fun i => by rw [(u.coords.onto i).mul _ _ h h',c,c']⟩

theorem conj {i : Fin d} {y : Fin m} (p : At u b (singleton T i y)) (h : base o g) :
    At u (conjugate o.A (o.ψ g) b) (singleton T i (conjugate T (u.π i g) y)) := by
  obtain ⟨w,hw,rfl,c⟩ := p
  refine ⟨_,u.coords.normal.stable g trivial _ hw,o.node.action.conj _ _,?_⟩
  intro k
  rw [Section.Hom.conj (u.coords.onto k).mul u.coords.normal.group h hw,c]
  by_cases same : k = i
  · subst k
    unfold ReadingShift.singleton
    rw [ite_eq_left rfl,ite_eq_left rfl]
  unfold ReadingShift.singleton
  rw [ite_eq_right same,ite_eq_right same,conjugate_identity]

end At

noncomputable def named (lab : Labels M) (hx : Here M own j d x) :
    Naming (O x) (group M j) d :=
  hx.2.2 ▸ Naming.atOrbit lab hx.2.1

theorem placed (R : Region M own j d) (a : Book lab e t) (hx : Here M own j d x)
    (i : Fin d) (y) :
    At (named lab hx) ((R.place a i).put x y) (singleton (group M j) i y) := by
  rw [R.at_place a i hx]
  obtain ⟨ownx,rfl,rfl⟩ := hx
  obtain ⟨g,h,eq,coord⟩ := lab.single a.pts (x:=x) rfl (i.castLE (lab.small x)) y
  let u := Naming.atOrbit lab (x:=x) rfl
  refine ⟨g,BaseAction.lift _ h,eq,?_⟩
  intro k
  change u.π k g = _
  apply (u.coord.iso (u.order k)).2
  rw [u.square,BaseAction.original _ h,coord]
  have ix : lab.index x (u.order k) = k.castLE (lab.small x) := lab.index_row _ _
  dsimp only
  rw [ix,ReadingShift.singleton]
  by_cases e : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rfl
  have ne : k.castLE (lab.small x) ≠ i.castLE (lab.small x) :=
    fun he => e (Fin.ext (congrArg (@Fin.val (K^2)) he))
  rw [ite_eq_right e,ite_eq_right ne]
  rfl

theorem place_action (R : Region M own j d) (a : Book lab e t) (hx : Here M own j d x)
    (i : Fin d) (g) (hg : base (O x) g) (y) :
    conjugate (O x).A ((O x).ψ g) ((R.place a i).put x y) =
      (R.place a i).put x (conjugate (group M j) ((named lab hx).π i g) y) :=
  ((placed R a hx i y).conj hg).eq (placed R a hx i _)

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.ControlGate (Board)
open SWP.RootBatch (Naming)
variable {n l m b q r t K C e h z d p c N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m} {dir : Bool}
  {V : PositiveWord l}
variable {own : Fin r → Prop}
variable {W : Fin c → PositiveWord l}
open SWP.BaseAction (base)
variable {g : Fin n} {u : Naming o T d}

/-! ## Reading an individual probe from either end -/

namespace Region

noncomputable def sample (R : Region M own j d) (x : Fin r) : {y // Here M own j d y} :=
  ⟨R.rep x,R.here x⟩

theorem sample_eq (R : Region M own j d) (hx : Here M own j d x) :
    R.sample x = ⟨x,hx⟩ :=
  Subtype.ext (R.fixed hx)

end Region

noncomputable def tables (a : Book lab e t) (hx : Here M own j d x) :
    Boundary.Book (named lab hx).act (named lab hx).spin (group M j) (a.offers j).probes := by
  let _ := (a.offers j).cases
  have data := (a.offers j).data
  apply Classical.choice
  obtain ⟨_,_,r⟩ := data.reader
  exact Boundary.book (named lab hx).wreath r.distinct data.invariant

structure Spacers (S : Fin l → Fin n) (W : Fin c → PositiveWord l) (V : PositiveWord l)
    (p : Nat) : Prop where
  gen : EdgeRead.Generated G (TwoEnds.values G S W)
  power : Trials.Powers W V p

namespace Spacers
variable (w : Spacers (G:=G) S W V p)

include w in
theorem contains (pos : 0 < p) : ∃ i, W i = V := by
  obtain ⟨i,hi⟩ := w.power ⟨1,Nat.succ_lt_succ pos⟩
  exact ⟨i,hi⟩

noncomputable def view (w : Spacers (G:=G) S W V p) (a : Book lab e t)
    (i : Fin d) (y : {x // Here M own j d x}) :
    TwoEnds.Scene W d (group M j) (a.offers j).probes :=
  let u := named lab y.property
  ⟨n,G,u.act,u.spin,tables a y.property,i,S,Row.transitive u.node,w.gen⟩

noncomputable def scene (w : Spacers (G:=G) S W V p) (a : Book lab e t)
    (R : Region M own j d) (i : Fin d) (x : Fin r) :=
  w.view a i (R.sample x)

include w in
theorem source {Γ : Board O q N} (ok : Available a Γ own) (R : Region M own j d)
    (i : Fin d) (dir : Bool) :
    TwoEnds.Source Γ S (R.place a i) (w.scene a R i) dir := by
  apply TwoEnds.source
  intro k z
  refine ⟨_,(ok.2 R k).full z,?_⟩
  intro x _
  by_cases hx : Here M own j d x
  · rw [scene,R.sample_eq hx]
    let u := named lab hx
    obtain ⟨g,hg,eq,c⟩ := placed R a hx k ((a.offers j).probes z)
    exact .inr ⟨(O x).ψ,base (O x),u.π,g,(O x).node.action.map_mul,fun _ => rfl,
      normal (O x),u.law,hg,eq,c,place_action R a hx i⟩
  exact .inl (R.away a i hx)

end Spacers

theorem outer (M : Index K C O) (j) :
    ∃ k, k ≤ K^3 ∧ ∃ f : Fin k → Fin (M.fee j).model.size → Fin (M.fee j).model.size,
      Outer.Covers (group M j) f := by
  let b := M.fee j
  obtain ⟨k,le,z,h⟩ := External.outer_automorphisms_by_degree b.model.group b.model.simple
    b.degree b.minimum.1
  exact ⟨k,Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans le (Nat.pow_le_pow_left (M.fit j) _)),z,h⟩

end

end SWP.RootMix
