import SWP.S08OrbitComparisons.Root.Split

/-! # Feeding the same trial construction to all three trees -/
namespace SWP.RootCycle

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys)
open SWP.RootRequests (Book Labels)
open SWP.AltInvert (Dictionary)
variable {n l r K C q c s t e v : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {J : Keys O q} {x : Fin r} {A : Fin q → Prop} {S : Fin l → Fin n}
  {I : Dictionary l l}
open SWP.OneSplit (branch live)
variable {L H d : Nat} {tag : Fin q → Nat} {cut : Periods.Test}
variable {p : Nat} {g : Fin n} {early : Bool}

theorem Seeds.mono {d' : Nat} (big : 0 < K) (a : Seeds K d early S I J A tag cut L) (le : d ≤ d') :
    Seeds K d' early S I J A tag cut L := by
  obtain ⟨b,fit,f,ok,hit⟩ := a
  have bnd := Nat.pow_le_pow_right big le
  exact ⟨b,Nat.le_trans fit bnd,f,fun i =>
    ⟨(ok i).1.mono (Nat.mul_le_mul_right _ bnd),(ok i).2⟩,hit⟩

def degree (h e : Nat) := max (earlyDegree e) (lateDegree h)

end SWP.RootCycle

namespace SWP.RootSearch.Data.Controls

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.RootRequests (Labels Book)
open SWP.RootBatch (Builds testDegree)
open SWP.RootCycle (degree)
open SWP.RootWords (limit initial)
open SWP.OneSplit (Both branch)
open SWP.LastTree (Family)

variable {n K C h w p Δ e c s v u t H d : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {steps : List Step} {a : Data K C h w p Δ G gen steps} {l : Labels a.models} {b : Book l e t}
  (g : a.Controls l b s v) (raw : RootUniform.AllRaw K e a.lettersAt a.O)
  (ind : b.Indexed a.lettersAt) (build : Builds C (h+1) s (degree h e+2) e v d)
  (room : RootBatch.budget C (testDegree d (h+1)) (h+1) s e v ≤ c)

include g raw ind build room

theorem earlySplit {tag : Fin a.q → Nat} {F D : Fin a.r → Nat} {attr : Fin a.q → Nat}
    (cost : s ≤ c) (weights : ExtraCalls.Weights a.J F D attr tag)
    (A cut) (fam : Family a.J A) (ok : cut.Legal H) (both : Both a.J A tag cut) :
    Calls a b c s (limit K (initial h w u)) A tag cut := by
  intro L le below
  obtain ⟨α,_⟩ := a.apart
  have letters := Nat.le_trans a.letters
    (Nat.pow_le_pow_right g.frame.pos (Nat.le_succ h))
  have pos : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) le
  have seeds := RootCycle.firstTwo g.frame a.pt a.trees.width (Nat.le_trans g.room cost)
    g.keys g.read a.identified (Nat.le_trans g.keys (Nat.pow_le_pow_right g.frame.pos cost))
    weights ok below
  exact build.column g.frame id raw ind a.generated letters (Nat.zero_lt_of_lt α.isLt)
    g.keys g.read g.room fam both pos (fun _ => RootWords.free pos)
    (seeds.mono g.frame.pos (le_max_left _ _)).menu (RootCycle.direct _) room

theorem mixed (cost : s ≤ c) : a.StoredMixed b c s u := by
  obtain ⟨_,_,_,_,_,_,data⟩ := a.weights
  refine ⟨g.earlySplit raw ind build room cost data.first,
    g.earlySplit raw ind build room cost data.second,?_⟩
  intro z base _ entry code A cut fam inside ok both L le
  obtain ⟨α,_⟩ := a.apart
  have pos : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) le
  let j := a.bank z
  have recd := j.X.recorded (fun x => (j.final x).pos) entry.cap
  have scale : 0 < K^RootWords.pinPower c s * L := Nat.mul_pos (Nat.pow_pos g.frame.pos) pos
  have seeds := RootCycle.third (A:=A) (J:=j.Z) (tag:=j.X.color) g.frame.big a.letters
    code j.final ok (fun x live => recd _ (inside _ live.2.1.1) x (.inl rfl)) scale
  have back := RootCycle.pairedReturn (S:=a.lettersAt) (I:=j.I)
    g.frame.sch g.frame.cat.covers a.pt code (branch j.Z A j.X.color cut true)
    (fun x hx y hy => entry.saved y
      ⟨_,x,(inside _ hx.1.2.1.1).1,j.X.parent (.inl rfl),hy⟩)
  exact build.column g.frame (Stored.original code)
    (Stored.allRaw code raw j.I) (Stored.indexed code ind j.I)
    (Stored.generated code a.generated j.I) (Stored.count g.frame.big a.letters)
    (Nat.mul_pos (Nat.zero_lt_of_lt α.isLt) (by decide)) g.refined (g.reads z)
    g.room fam both pos (fun i => (Stored.unit code [i]).mono pos)
    (seeds.mono g.frame.pos (le_max_right _ _)).menu back room

end SWP.RootSearch.Data.Controls

namespace SWP.RootCitations

variable {p : Parameters} {d : Nat}

def Trials (p : Parameters) (d : Nat) := RootBatch.Builds p.C (p.h+1) p.slots
  (RootCycle.degree p.h p.e+2) p.e p.width d

end SWP.RootCitations
