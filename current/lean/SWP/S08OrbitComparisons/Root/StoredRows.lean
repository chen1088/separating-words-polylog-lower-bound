import SWP.S08OrbitComparisons.Root.StoredAssembly

/-! # The paired construction supplies the uniform model-list seed -/
namespace SWP.RootCitations

open SWP.PositiveWalk
open SWP.OrbitBudget (Fee)
open SWP.ModelList (Lists plan)
open SWP.RootRequests (Labels Book flags)
open SWP.RootLevel (ReadingBound)
open SWP.RootCompact (firstPower)

variable {p : Parameters} {R c u K n : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {ys zs : List Fee}

def StoredRows (p : Parameters) (c u : Nat) : Prop :=
  ∀ {K n} {G : FinGroup n} {gen} {ys zs : List Fee}, 2 ≤ K →
    Reduce.Separating G gen K → Lists G ys zs →
    ∀ (x : Search p K G gen ys zs), RootUniform.AllRaw K p.e x.lettersAt x.O →
      ∀ {l : Labels x.models} {t} (b : Book l p.e t),
        x.Controls l b p.slots p.width → b.Indexed x.lettersAt →
          x.StoredMixed b c p.slots u

/-- A solution in the positive root alphabet, before the binary expansion.
The book retains the point and action indices used throughout the three trees. -/
def Solved (p : Parameters) (K D : Nat) (G : FinGroup n) (gen : Fin 2 → Fin n)
    (ys zs : List Fee) :=
  ∃ x : Search p K G gen ys zs, ∃ l : Labels x.models, ∃ t, ∃ b : Book l p.e t,
    x.Controls l b p.slots p.width ∧ b.Indexed x.lettersAt ∧
    RootWords.Done x.lettersAt x.R (RootWords.forgetful x.b) x.J (Catalogue.root x.J)
      b.req (RootWords.limit K D)

theorem Solved.passes {D : Nat} (h : Solved p K D G gen ys zs) :
    Catalogue.Passes G (plan ys zs K) gen
      (Reduce.bound (D+p.cost) (DyadicCalendar.ceilLog K) (ModelList.delta ys)) := by
  obtain ⟨x,l,t,b,g,_,V,lp,sol⟩ := h
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) (ModelList.within_delta ys).1
  exact Catalogue.passes g.frame.cat.covers (Reduce.seed (Catalogue.family x.J) g.frame.prior
    (Catalogue.at_key x.J) (g.frame.unitAt _ _) sol (RootWords.binary_cost pos lp.plain x.spells))

theorem Inputs.solved (inp : Inputs p) (read : ReadingBound R)
    (cost : p.slots ≤ c) (enough : p.terminal R ≤ u) (rows : StoredRows p c u)
    (big : 2 ≤ K) (joint : Reduce.Separating G gen K) (ls : Lists G ys zs) :
    Solved p K (RootWords.exponent c p.slots p.width p.h p.w u 30 (firstPower p.C)) G gen ys zs := by
  obtain ⟨x,raw⟩ := inp.prepare big joint ls
  obtain ⟨sys⟩ := RootLevel.system inp read big ls joint x
  obtain ⟨t⟩ := RootLevel.travel big x
  have fit := RootLevel.fits ls joint
  obtain ⟨a⟩ := RootLevel.atlas sys t (RootLevel.rigid ls K) fit x.catalogue
  let l := a.labels x.models
  obtain ⟨tmp,_⟩ := RootRequests.book inp.classified inp.simple.inputs (K:=K)
    (by omega) l (t:=0) (fun _ => Fin.elim0)
  let w := RootRequests.length x.models x.b p.e
  let extra := flags l x.lettersAt tmp.offers
  let b : Book l p.e (x.width w) := ⟨tmp.pts,tmp.offers,x.bits extra⟩
  have size : w ≤ K^p.d := RootRequests.length_le _ _ big x.letters
  have g : x.Controls l b p.slots p.width :=
    x.controlsOf inp.simple.inputs inp.simple.schreier inp.simple.classes big joint l extra size b rfl
  have ind : b.Indexed x.lettersAt := by
    apply RootRequests.indexed
    intro i
    exact ⟨_,fun y => x.extra_bit extra y i⟩
  have len := ModelList.plan_length ys zs K
  refine ⟨x,l,_,b,g,ind,g.solution cost len (rows big joint ls x raw b g ind) ?_⟩
  exact fun z _ _ _ _ A _ _ _ => RootLevel.terminal inp a len
    (RootRequests.readable tmp.offers a inp fit) b rfl enough z A

end SWP.RootCitations
