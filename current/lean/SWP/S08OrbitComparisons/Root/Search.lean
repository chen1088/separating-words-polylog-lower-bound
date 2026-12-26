import SWP.S06FactorActions.Reduction.RootBoundedAlphabet
import SWP.S08OrbitComparisons.Root.PinProgram

/-! # Recording sample lengths and the fallback slot for every run -/

namespace SWP.RootSearch

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Successive (Row Short)
open SWP.Earlier (Orbit samples)
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Refinement index index_ok)
open SWP.DyadicCalendar (ceilLog)
variable {b K h r n q R L : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}

theorem samples_short (rows : List (Row b))
    (before : ∀ t ∈ rows, Short t.2.1 L) :
    ∀ w ∈ samples rows, w.length ≤ 2^L := by
  induction rows with
  | nil => simp [samples]
  | cons t ts ih =>
    obtain ⟨kind,I,J⟩ := t
    have small : Short I L := before _ (List.mem_cons_self ..)
    have tail := ih (fun t m => before t (List.mem_cons_of_mem _ m))
    cases kind with
    | derived => exact tail
    | alt _ | second _ =>
      intro w hw
      rcases List.mem_append.mp hw with mem | mem
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        exact small i
      exact tail _ mem

theorem steps_bound (big : 2 ≤ K) (len : L ≤ 30*ceilLog K) : L ≤ K^6 := by
  have factor : 30 ≤ K^5 := Nat.le_trans (by decide) (Nat.pow_le_pow_left big _)
  have one : ceilLog K ≤ K := DyadicCalendar.ceilLog_le.mpr (Growth.le_two_pow K)
  rw [show (6:Nat) = 5+1 from rfl,Nat.pow_succ]
  exact Nat.le_trans len (Nat.mul_le_mul factor one)

/-- Refine with a number in range, assigning slot zero on overflow.
This pins the bits even for runs which will never be visited. -/
theorem refine (J : Keys O q) (F : Fin r → Nat) (p : 0 < R) :
    ∃ Z : Keys O (q*R), ∃ X : Refinement J Z F R,
      ∀ x, X.slot (Z.key x) = index p (F x) := by
  let D x := (index p (F x)).val+1
  obtain ⟨Z,⟨Y⟩⟩ := LastTree.refine_keys J D p
  have all v x (h : ExtraCalls.Parent Z v x) : (Y.slot v).val+1 = D x :=
    Y.read v x h (Nat.succ_pos _) (index p _).isLt
  let X : Refinement J Z F R :=
    ⟨Y.forget,Y.slot,Y.inj,Y.key,Y.aux,Y.level,fun v x parent pos le =>
      (all v x parent).trans (index_ok p pos le)⟩
  exact ⟨Z,X,fun x => Fin.ext (Nat.succ.inj (all _ x (.inl rfl)))⟩

end

section
open SWP.PositiveWalk SWP.DyadicCalendar
open SWP.Periods (Tree)
open SWP.AltInvert (Dictionary Small val)
open SWP.Schedule (Step Model)
open SWP.OrbitBudget (Fee)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Family Refinement)
open SWP.TwoLeaves (Visit)
open SWP.RootCompact (keyPower firstPower)
open SWP.RootAlphabetBound (power spelling)
open SWP.External (generalized_palfy_wolf outer_automorphisms_by_degree)
variable {n K N E D B C : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}
  {steps : List Step} {Δ : Nat}

/-! ## Construct the three period searches and all terminal inverse dictionaries

Choose the run grid before the samples, the two tags from those samples,
and a table of all possible third tags before the first visit. The cost exponents are
independent of the group, of the degree and of the chosen branches. -/

def labels (N D : Nat) := TypePrimes.primeExponent (FirstTag.broadJobExponent D N)

def inversePower (N E D B C m : Nat) :=
  let t := firstPower C * 8
  Successive.coeff (power N E D B m) (ModelBounds.coefficient E B D) 30 (t + t)

def runPower (C : Nat) := firstPower C * 8 + 10 * 8

def samplePower (C h : Nat) := runPower C + (6 + h)

def grid (K C : Nat) := (K^firstPower C)^8 * (K^10)^8

theorem grid_size (K C) : grid K C = K^runPower C := by
  rw [grid, runPower, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]

/-- Fix each possible refinement before the run selecting it. -/
structure Branch {r q : Nat} {O : Fin r → Orbit G steps}
    {b : Nat} {S : Fin b → Fin n} (J : Keys O q)
    (generated : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) K) where
  I : Dictionary b b
  F : Fin r → Nat
  final : LastTree.Final generated pt I F
  Z : Keys O (q * K^10)
  X : Refinement J Z F (K^10)
  slot : ∀ p x, X.slot (Z.key x) = LastTree.index p (F x)

/-- The inner assignments use one common alphabet. The inverse dictionary
at the third tree may depend on the first two visits, never on a terminal
orbit. The field `entry` includes inverses at *every* third-tree leaf. -/
structure Data (K C h w p Δ : Nat) (G : FinGroup n) (gen : Fin 2 → Fin n)
    (steps : List Step) where
  b : Nat
  R : Dictionary 2 b
  spells : Small R (Reduce.bound p (ceilLog K) Δ)
  nonempty : ∀ i, 0 < (R i).length
  letters : b ≤ K^h
  apart : ∃ α β, LeafWords.Apart R α β
  generated : EdgeRead.Generated G (val G gen R)
  lab : Nat → Model → Nat
  r : Nat
  O : Fin r → Orbit G steps
  catalogue : Catalogue.Ready lab O
  raw : ∃ a, ∃ W : Dictionary b a, Successive.Alphabet K h W ∧
    RootAlphabetBound.RawAt K (val G gen R) W O
  pt : ∀ x, RecordRead.Point (O x) K
  matchesPoint : ∀ x, OrbitPoint.Matches (O x) (pt x)
  q : Nat
  J : Keys O q
  models : RootModels.Index K C O
  identified : RootCompact.Identified models J
  keys : q * K^10 ≤ K^keyPower C
  firstTag : Fin q → Nat
  secondTag : Fin q → Nat
  samples : ∃ xs d e f f₁ f₂, TwoLeaves.Data J (val G gen R) (ceilLog K)
    (K^firstPower C) (K^10) xs d e f f₁ f₂ firstTag secondTag ∧
    RootCompact.Depends models J d e f ∧ (∀ x, f x ≤ K^10) ∧
    xs.length ≤ K^samplePower C h ∧ ∀ v ∈ xs, v.length ≤ RootWords.limit K w
  T : Tree
  U : Tree
  V : Tree
  trees : LastTree.Three K (K^firstPower C) steps.length 30 (firstPower C) T U V
  bank : Fin (grid K C) → Branch J generated pt
  cost : ∀ z i, (Loops.err (bank z).I i).length ≤ RootWords.limit K w
  entry : ∀ d A e B, Visit J firstTag T (Catalogue.root J) A d →
    Family J B → Visit J secondTag U A B e →
    ∃ z, RootWords.Entry K h w (val G gen R) J B V (bank z).I (bank z).F (bank z).Z (bank z).X

theorem Data.weights {h w p} (a : Data K C h w p Δ G gen steps) :
    ∃ xs d e f f₁ f₂, TwoLeaves.Data a.J (val G gen a.R) (ceilLog K)
      (K^firstPower C) (K^10) xs d e f f₁ f₂ a.firstTag a.secondTag := by
  obtain ⟨xs,d,e,f,f₁,f₂,p,_⟩ := a.samples
  exact ⟨xs,d,e,f,f₁,f₂,p⟩

theorem prepare {m : Nat} {F : Degree.Family} {Φ : Bands.Fields}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (orders : Degree.OrderInput F B)
    (linear : Bands.ClassicalModels F Φ) (ore : ModelProbes.SimpleInputs)
    (sch : Projective.Schreier) (big : 2 ≤ K) (joint : Reduce.Separating G gen K)
    (ls : ModelList.Lists G ys zs) (within : ModelList.Within ys Δ) (wide : 10 ≤ m) :
    ∃ x : Data K (labels N D) (power N E D B m) (inversePower N E D B (labels N D) m)
      (spelling N E D B m) Δ G gen (ModelList.plan ys zs K),
      RootUniform.AllRaw K m (val G gen x.R) x.O := by
  let C := labels N D
  have pk : 0 < K := by omega
  have len := RootWords.steps_le (ModelList.plan_length ys zs K)
  obtain ⟨lab, pl, pos, odd, r, O, cat⟩ := RootInputs.labelled_catalogue classify degree ls big
  have cap : TypePrimes.modelDegreeExponent D N ≤ C := by
    unfold C labels TypePrimes.primeExponent FirstTag.broadJobExponent
    omega
  obtain ⟨M⟩ := RootModels.enumerate classify degree big cap joint ls cat.valid
  obtain ⟨⟨pt, matched⟩, ready⟩ := RootInputs.records_and_setups joint cat
    outer_automorphisms_by_degree
  obtain ⟨a, W, ZS, spell, nonempty, generated, alpha, systems, plan, raw, allRaw, available⟩ :=
    RootAlphabetBound.schedule classify degree orders linear ore big joint cat
      outer_automorphisms_by_degree ls within wide
  obtain ⟨P, Q, runs⟩ := RootInputs.run_grid (K^firstPower C) (K^10)
  obtain ⟨rs, bs, xs, family⟩ := RootSchedule.scheduled_family_of_runs
    classify degree orders pl ls alpha runs (Nat.le_refl _) RootAlphabetBound.room
  obtain ⟨q, J, keys, ident, d, e, f, f₁, f₂, t₁, t₂, weights, dep, few⟩ :=
    RootCompact.grouped_tags big len joint cat pl pos odd generalized_palfy_wolf sch M pt
      (val G gen (RootLetters.enlarge W)) xs
  obtain ⟨T, U, V, trees⟩ := RootPeriods.trees K (K^firstPower C) _ (firstPower C)
    big len (Nat.pow_pos pk) (Nat.le_refl _)
  obtain ⟨third, reads⟩ := ThirdBound.tags_exist generated pt bs
  have refines (z : Fin (grid K C)) := refine J (third z) (Nat.pow_pos pk : 0 < K^10)
  let Z z := Classical.choose (refines z)
  let X z := Classical.choose (Classical.choose_spec (refines z))
  let bank (z : Fin (grid K C)) : Branch J generated pt := ⟨bs z, third z, reads z, Z z, X z,
    fun _ => Classical.choose_spec (Classical.choose_spec (refines z))⟩
  refine ⟨⟨_, RootLetters.enlarge W, spell, nonempty, alpha.letters, ⟨_, _, RootLetters.apart W⟩,
    generated, lab, r, O, cat, ⟨_,_,alpha,raw⟩, pt, matched, q, J, M, ident, keys, t₁, t₂,
    ⟨xs, d, e, f, f₁, f₂, weights, dep, few, ?_, ?_⟩,
    T, U, V, trees, bank, fun z i => (family.run z).cost i, ?_⟩, allRaw⟩
  · have length := steps_bound big
      (RootSchedule.scheduled_length_bound (ys:=ys) (zs:=zs) (K:=K) lab)
    have runs : grid K C ≤ K^runPower C := Nat.le_of_eq (grid_size K C)
    exact Nat.le_trans family.count
      (OrderAttr.product runs (OrderAttr.product length alpha.letters))
  · intro v mem
    obtain ⟨z,hz⟩ := family.only v mem
    exact samples_short _ (family.run z).before v hz
  intro d₀ A e₀ B₀ first fam second
  obtain ⟨z, pass⟩ := ThirdBound.current generalized_palfy_wolf sch
    cat.covers generated pt weights.tags weights.first weights.second weights.labels
    weights.types runs (Catalogue.family J).idx trees.first trees.second first second family
    ready plan reads
  have cap : ∀ u, B₀ u → ∀ x, ExtraCalls.Parent J u x → third z x ≤ K^10 := by
    intro u a x key
    obtain ⟨i, eq, _⟩ := (pass u a x key).2.2.2.2
    rw [eq]
    exact i.isLt
  refine ⟨z, ?_, (family.run z).cost, cap, ?_⟩
  · rintro x ⟨u, y, a, key, earlier⟩
    exact (pass u a y key).2.2.1 x earlier
  intro d₁ Y path
  obtain ⟨visit, _⟩ := path.visit (fam.back (X z)) (cat.cases sch)
  exact LastTree.inverses alpha systems ready available sch (pt := pt) (gen := generated)
    (reads z) (family.run z).cost fam.closed cap (X z) trees.third visit

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.ControlGate (Record)
open SWP.RootCompact (keyPower)
variable {n K C h w p Δ d t q r α : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {steps : List Step}
  {O : Fin r → Earlier.Orbit G steps}

/-! ## A simultaneous record of all key refinements

The index of the run may be learned only after two visits. The list of
bits must already support every such choice. Keep the original key,
the refined key for each possible run and a block of additional readings.
Only the chosen key block is needed to restrict a solution. -/

theorem key_record {ι : Type} {I : Fin r → ι → Bool} {J : ExtraCalls.Keys O q}
    (addr : Fin q → ι) (read : ∀ x i, I x (addr i) = decide (J.key x = i)) :
    Record J I q := by
  refine ⟨addr, fun j i => decide (j = i), ?_⟩
  intro x j
  constructor
  · intro eq i
    rw [read, eq]
  intro h
  exact of_decide_eq_true ((read x j).symm.trans ((h j).trans (decide_eq_true rfl)))

def bitPower (C d : Nat) := keyPower C + (runPower C + keyPower C) + 1 + d + 1

namespace Data
variable (a : Data K C h w p Δ G gen steps)

theorem baseKeys (pos : 0 < K) : a.q ≤ K^keyPower C :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)) a.keys

abbrev Feature (t : Nat) :=
  (Fin a.q ⊕ (Fin (grid K C) × Fin (a.q * K^10))) ⊕ Fin t

def width (t : Nat) := Fintype.card (a.Feature t)

theorem width_le (big : 2 ≤ K) (len : t ≤ K^d) : a.width t ≤ K^bitPower C d := by
  have x : Gate.Bound K (keyPower C) a.q := ⟨a.baseKeys (by omega)⟩
  have y : Gate.Bound K (runPower C) (grid K C) := ⟨Nat.le_of_eq (grid_size K C)⟩
  have z : Gate.Bound K (keyPower C) (a.q * K^10) := ⟨a.keys⟩
  have u : Gate.Bound K d t := ⟨len⟩
  simp only [width, Feature, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact ((x.plus (y.prod z) big).plus u big).le

def bit (extra : Fin a.r → Fin t → Bool) (x : Fin a.r) : a.Feature t → Bool
  | .inl (.inl j) => decide (a.J.key x = j)
  | .inl (.inr (run, j)) => decide ((a.bank run).Z.key x = j)
  | .inr i => extra x i

noncomputable def bits (extra : Fin a.r → Fin t → Bool) (x) (j : Fin (a.width t)) :=
  a.bit extra x ((Fintype.equivFin (a.Feature t)).symm j)

theorem record (extra : Fin a.r → Fin t → Bool) : Record a.J (a.bits extra) a.q := by
  apply key_record (fun j => Fintype.equivFin (a.Feature t) (.inl (.inl j)))
  intro x i
  simp only [Data.bits, Equiv.symm_apply_apply, Data.bit]

theorem refined (extra : Fin a.r → Fin t → Bool) (run) :
    Record (a.bank run).Z (a.bits extra) (a.q * K^10) := by
  apply key_record (fun j => Fintype.equivFin (a.Feature t) (.inl (.inr (run, j))))
  intro x i
  simp only [Data.bits, Equiv.symm_apply_apply, Data.bit]

theorem extra_bit (extra : Fin a.r → Fin t → Bool) (x i) :
    a.bits extra x (Fintype.equivFin (a.Feature t) (.inr i)) = extra x i := by
  simp only [Data.bits, Equiv.symm_apply_apply, Data.bit]

end Data

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Record)
open SWP.RootCompact (keyPower firstPower)
open SWP.RootRequests (Labels Book requestPower)
open SWP.AltInvert (Dictionary val)
open SWP.RootWords (Frame Shapes Reinstall)
variable {n K C h w p Δ d t e v c s q r : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps}

/-! ## Uniform controls for the actual three trees

The same requests work for the two weighted searches, for every possible
refinement at entry to the third search and for every subset of keys at a
split. The size exponents depend only on the model bounds and a bound for
the number of additional record bits. -/

def controlPower (C d e : Nat) := keyPower C + requestPower C (bitPower C d) e

namespace Data
variable (a : Data K C h w p Δ G gen steps)

abbrev lettersAt := val G gen a.R

/-- These fields are constructed below without any child solution,
row program, leaf oracle or test-passing premise. -/
structure Controls (l : Labels a.models) (b : Book l e t) (s v : Nat) : Prop where
  frame : Frame K s v gen a.lab a.O b.req
  keys : a.q ≤ K^s
  refined : a.q * K^10 ≤ K^s
  read : Record a.J b.bits a.q
  reads : ∀ i, Record (a.bank i).Z b.bits (a.q * K^10)
  room : e ≤ s

theorem controlsOf (inputs : ModelProbes.SimpleInputs) (sch : Projective.Schreier)
    (cls : SimultaneousLinear.ClassWidth v) (big : 2 ≤ K)
    (joint : Reduce.Separating G gen K)
    (l : Labels a.models) (extra : Fin a.r → Fin t → Bool) (le : t ≤ K^d)
    (b : Book l e (a.width t)) (lit : b.bits = a.bits extra) :
    a.Controls l b (controlPower C d e) v := by
  have pos : 0 < K := by omega
  have cap : a.q * K^10 ≤ K^controlPower C d e :=
    Nat.le_trans a.keys (Nat.pow_le_pow_right pos (Nat.le_add_right _ _))
  have len : Book.count a.models e (a.width t) ≤ K^controlPower C d e :=
    Nat.le_trans (Book.size _ big (a.width_le big le))
      (Nat.pow_le_pow_right pos (Nat.le_add_left _ _))
  refine ⟨⟨big, sch, inputs, cls, joint, a.catalogue, len, b.unit⟩,
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)) cap, cap, ?_, ?_, ?_⟩
  · rw [lit]
    exact a.record extra
  · rw [lit]
    exact a.refined extra
  unfold controlPower requestPower
  omega

namespace Controls
variable {a} {l : Labels a.models} {b : Book l e t} (g : a.Controls l b s v) {A : Fin a.q → Prop}
include g

theorem early (cost : s ≤ c) (A : Fin a.q → Prop) :
    Reinstall K c s a.lettersAt a.R a.J A b.req ∧
      Shapes K c s a.lettersAt a.R a.J A b.req := by
  have room := Nat.le_trans g.room cost
  exact ⟨b.reinstall g.frame.pos room g.keys g.read, b.shapes g.frame.pos room g.keys g.read⟩

theorem late (cost : s ≤ c) (i) (A : Fin (a.q * K^10) → Prop) :
    Reinstall K c s a.lettersAt a.R (a.bank i).Z A b.req ∧
      Shapes K c s a.lettersAt a.R (a.bank i).Z A b.req := by
  have room := Nat.le_trans g.room cost
  exact ⟨b.reinstall g.frame.pos room g.refined (g.reads i),
    b.shapes g.frame.pos room g.refined (g.reads i)⟩

end Controls
end Data

end

end SWP.RootSearch
