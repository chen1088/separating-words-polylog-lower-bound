import SWP.S07OrbitRouting.Relations.RootPositionHashes

/-! # Turning position tests into conditional group names -/
namespace SWP.RootRelations.Context
open SWP.PositiveWalk
open SWP.LevelNames (Short Inside Holds inputs reading)
open SWP.Gate (Test Bounded)
open SWP.Wires (Env Wire)
variable {X : Context} {a r v U L l t h k : Nat} {D : Data X a r v U L}

abbrev World (X : Context) (j) := {π // X.valid j π}

def bank (X : Context) (j) (W : Fin l → SignedWord X.b) (p : X.World j) : Env l :=
  ⟨_,(X.D j).group,reading X.G X.S p.val W⟩

def Tested (X : Context) (j : Fin X.s) (t h : Nat) (P : X.Flag) :=
  ∃ B, Bounded t h B ∧ (∀ w ∈ inputs B, Inside X.G X.S X.H w) ∧
    ∀ π, X.valid j π → (Holds X.G X.S π B ↔ P j π)

variable {P Q : X.Flag} {j : Fin X.s} {W : Fin l → SignedWord X.b}

theorem pull (mem : ∀ i, Inside X.G X.S X.H (W i)) (B : Test l) (p : X.World j) :
    Holds X.G X.S p.val (Readout.pull W B) ↔ (X.bank j W p).TrueAt B := by
  have ev (z) := (LevelNames.project X.sub (X.onto j p.val p.property).mul mem z).2
  induction B with
  | eq v w => rw [Readout.pull,Holds,ev,ev]; exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | both _ _ a b => exact and_congr a b

theorem from_wire (list : ∀ i, Short X.G X.S X.H t (W i))
    (p : Wire (X.bank j W) 1 h (fun x => P j x.val)) : X.Tested j t h P := by
  obtain ⟨B,height,e⟩ := p
  have bound := Readout.pull_bound height (D:=W) (fun i => (list i).2)
  rw [Nat.one_mul] at bound
  have inside := fun i => (list i).1
  exact ⟨_,bound,EdgeRead.installed X.sub inside B,fun π ok =>
    (pull inside B (j:=j) ⟨π,ok⟩).trans (e ⟨π,ok⟩)⟩

theorem Tested.mono (p : X.Tested j t h P) (le : h ≤ k) : X.Tested j t k P := by
  obtain ⟨B,ht,mem,eq⟩ := p
  exact ⟨B,Wires.raise_depth ht le,mem,eq⟩

theorem Tested.congr (p : X.Tested j t h P) (e : ∀ π, X.valid j π → (P j π ↔ Q j π)) :
    X.Tested j t h Q := by
  obtain ⟨B,ht,mem,eq⟩ := p
  exact ⟨B,ht,mem,fun π ok => (eq π ok).trans (e π ok)⟩

theorem Tested.both (p : X.Tested j t h P) (q : X.Tested j t h Q) :
    X.Tested j t (h+1) (fun i π => P i π ∧ Q i π) := by
  obtain ⟨B,ht,mem,eq⟩ := p
  obtain ⟨C,ct,valid,same⟩ := q
  exact ⟨.both B C,.both ht ct,fun w hw => (List.mem_append.mp hw).elim (mem w) (valid w),
    fun π ok => and_congr (eq π ok) (same π ok)⟩

theorem Tested.yes (p : ∀ π, X.valid j π → P j π) : X.Tested j t h P :=
  ⟨.yes,.eq (Nat.zero_le _) (Nat.zero_le _),LevelNames.valid_yes X.sub,
    fun π ok => ⟨fun _ => p π ok,fun _ => LevelNames.always _ _ _⟩⟩

def Source (X : Context) (t h L : Nat) :=
  LeafWords.Source X.G X.S X.H (fun j => (X.D j).group) X.valid t h L

theorem name (src : X.Source t h L) (test : X.Tested j t h P) (D : Data X a r v U L) :
    ∃ n : Name X (D.pres j) L, D.Marks j P n := by
  obtain ⟨B,bound,mem,eq⟩ := test
  obtain ⟨W,w⟩ := Classical.axiomOfChoice (src B bound mem j)
  let raw := fun (x : X.View) z => x.val (W z)
  have on (π) (h : X.valid j π) (good : P j π) (z) :
      raw (X.probe j π h) z = z := (w z).2.1 π h ((eq _ h).mpr good)
  have other (i) (π) (h : X.valid i π) (ne : i ≠ j) (z) :
      raw (X.probe i π h) z = (X.D i).group.one := (w z).2.2.2 i ne π h
  have off (i) (π) (h : X.valid i π) (bad : ¬P i π) (z) :
      raw (X.probe i π h) z = (X.D i).group.one := by
    by_cases e : i = j
    · subst i
      exact (w z).2.2.1 _ π h (fun a => bad ((eq π h).mp a))
    exact other i π h e z
  refine ⟨⟨raw,fun z => Real.atom (w z).1,?_⟩,on,off⟩
  intro i π good y z _ _
  by_cases same : i = j
  · subst i
    by_cases get : P j π
    · rw [on π good get,on π good get,on π good get]; rfl
    rw [off _ π good get,off _ π good get,off _ π good get]
    exact ((X.D j).group.one_mul _).symm
  rw [other i π good same,other i π good same,other i π good same]
  exact ((X.D i).group.one_mul _).symm

namespace Data

def Reads (D : Data X a r v U L) (t : Nat) :=
  ∀ j, ∃ l, ∃ W : Fin l → SignedWord X.b, (∀ i, Short X.G X.S X.H t (W i)) ∧
    ∀ k u, Wire (X.bank j W) 1 1 (fun x => D.pos j x.val k = u)

theorem Reads.position (rd : D.Reads t) (j k u) :
    X.Tested j t 1 (fun i π => D.pos i π k = u) := by
  obtain ⟨l,W,short,read⟩ := rd j
  exact from_wire short (read k u)

theorem Reads.hash {f d K : Nat} {B : Hashes r v K f d} (rd : D.Reads t)
    (p : B.Reads h) (j k u) : X.Tested j t h (fun i π => B.tag k (D.pos i π) = u) := by
  obtain ⟨l,W,short,read⟩ := rd j
  exact from_wire short (p (X.bank j W) (fun x => D.pos j x.val) read k u)

end Data
end SWP.RootRelations.Context
