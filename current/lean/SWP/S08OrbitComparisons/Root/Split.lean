import SWP.S08OrbitComparisons.Root.PowerStep

/-! # Data at a mixed split after cycle selection

All input words are paid for at the same scale L. The construction of
the trials must enlarge this scale by a power independent of the exponent
used for the tree budget. -/
namespace SWP.RootBatch

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys)
open SWP.RootWords (Cost)
variable {n l q r t K C e L : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n} {I : Dictionary l l} {a : Book lab e t}
  {J : Keys O q} {A : Fin q → Prop}

open SWP.RootCycle (Menu Return)
open SWP.LastTree (Family Solution)
open SWP.OneSplit (branch Both)
open SWP.TwoLeaves (Ordinary)
open SWP.RootWords (pinPower Frame)
variable {s h z v c d : Nat} {E : Dictionary 2 l} {names : Nat → Schedule.Model → Nat}
  {gen : Fin 2 → Fin n} {tag : Fin q → Nat} {cut : Periods.Test} {early : Bool}

structure Split (K h s z v : Nat) (early : Bool) (S : Fin l → Fin n)
    (E : Dictionary 2 l) (I : Dictionary l l) (J : Keys O q) (A : Fin q → Prop)
    (tag : Fin q → Nat) (cut : Periods.Test) {M : Index K C O} {lab : Labels M}
    (a : Book lab e t) (L : Nat) : Prop where
  big : 2 ≤ K
  ore : ModelProbes.SimpleInputs
  width : SimultaneousLinear.ClassWidth v
  catalogue : Earlier.Catalogue O
  fam : Family J A
  both : Both J A tag cut
  keys : q ≤ K^s
  record : ControlGate.Record J a.bits q
  index : ∃ pick : Fin l → Fin l, a.Indexed (fun i => S (pick i))
  room : e ≤ s
  gen : EdgeRead.Generated G S
  letters : l ≤ K^h
  ne : 0 < l
  pos : 0 < L
  unit : ∀ i, Cost I [i] L
  menu : Menu K z early S I J A tag cut L
  back : Return K early S I O (branch J A tag cut true)
  child : ∀ side, ∃ W, Cost I W L ∧ Solution S E J (Ordinary J tag A cut side) a.req W

def Builds (C h s z e v d : Nat) : Prop :=
  ∀ {K n l q r t L} {G : FinGroup n} {steps : List Step}
    {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M}
    {S : Fin l → Fin n} {E : Dictionary 2 l} {I : Dictionary l l}
    {J : Keys O q} {A : Fin q → Prop} {tag : Fin q → Nat} {cut : Periods.Test}
    {early : Bool} {a : Book lab e t},
    Split K h s z v early S E I J A tag cut a L →
      Tests d S I J A (branch J A tag cut true) a L

theorem Builds.column (build : Builds C h s z e v d) (frame : Frame K s v gen names O a.req)
    (pick : Fin l → Fin l)
    (raw : RootUniform.AllRaw K e (fun i => S (pick i)) O)
    (ind : a.Indexed (fun i => S (pick i)))
    (generated : EdgeRead.Generated G S) (alph : l ≤ K^h) (ne : 0 < l)
    (keys : q ≤ K^s) (read : ControlGate.Record J a.bits q) (sized : e ≤ s)
    (fam : Family J A) (both : Both J A tag cut)
    (pos : 0 < L) (small : ∀ i, Cost I [i] L)
    (menu : Menu K z early S I J A tag cut (K^pinPower c s * L))
    (back : Return K early S I O (branch J A tag cut true))
    (room : budget C (testDegree d h) h s e v ≤ c) :
    RootWords.Column K c s S E I J A tag cut a.req L := by
  apply RootBatch.column frame pick raw ind generated alph fam pos small room
  intro W wl w V vl vs
  let B := K^pinPower c s*L
  have le : L ≤ B := Nat.le_mul_of_pos_left _ (Nat.pow_pos frame.pos)
  have letters := fun i => (small i).mono le
  have split : Split K h s z v early S E I J A tag cut a B := by
    refine ⟨frame.big,frame.ore,frame.cls,frame.cat.covers,fam,both,keys,read,⟨pick,ind⟩,
      sized,generated,alph,ne,Nat.lt_of_lt_of_le pos le,letters,menu,back,?_⟩
    intro side
    cases side with
    | false => exact ⟨V,vl.mono le,vs⟩
    | true => exact ⟨W,wl.mono le,w⟩
  exact (build split).cover frame.big alph ne generated (fun _ h => h.1) letters

end SWP.RootBatch
