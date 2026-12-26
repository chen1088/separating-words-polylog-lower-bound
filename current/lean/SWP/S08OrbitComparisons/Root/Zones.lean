import SWP.S08OrbitComparisons.Root.LevelModels

/-! # Normalized coordinates of an actual catalogue entry

A stage has one model of each listed isomorphism type. Each orbit can
therefore be read in one model at all its points. Every permitted choice
of the quotient maps is included in the observation space.
-/

namespace SWP.RootLevel

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (term Model Step)
open SWP.ModelList (Lists plan Equivalent)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.OrbitBudget (Fee)
open SWP.RootModels (model)
variable {n b K h R r : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {ys zs : List Fee} {lab : Nat → Model → Nat}

def Rigid (steps : List Step) :=
  ∀ s : Stage steps, ∀ j k, Equivalent (s.ms.get j) (s.ms.get k) → j = k

theorem rigid (ls : Lists G ys zs) (K) : Rigid (plan ys zs K) := by
  rintro ⟨i,lt,ms,atLevel⟩
  obtain ⟨t,_,⟨_,eq⟩|⟨_,eq⟩⟩ := slot lt atLevel
  · subst ms
    intro j k h
    exact (nodup ls.clean.1 K _).get_inj_iff.mp
      (same ls.clean.1 (List.get_mem _ j) (List.get_mem _ k) h)
  subst ms
  intro j k h
  exact (nodup ls.clean.2 K _).get_inj_iff.mp
    (same ls.clean.2 (List.get_mem _ j) (List.get_mem _ k) h)

namespace Stage

abbrev Index (s : Stage steps) := Fin s.ms.length
abbrev order (s : Stage steps) (j : s.Index) := (s.ms.get j).size
abbrev T (s : Stage steps) (j : s.Index) := group s.ms j

end Stage

variable {u : System p K h R G S steps} {s : Stage steps} {j : s.Index} {o : Orbit G steps}

abbrev Label (u : System p K h R G S steps) (s : Stage steps) (j : s.Index)
    (o : Orbit G steps) (a : Fin o.node.b) :=
  LeafWords.Labels (u.frame s).group (u.frame s).valid o a j

theorem label (u : System p K h R G S steps) (rig : Rigid steps)
    (level : o.level = s.i) (eq : Equivalent (model o) (s.ms.get j))
    (a : Fin o.node.b) : ∃ π f, Label u s j o a π f := by
  obtain ⟨f,h⟩ := eq
  have iso := RootIdleLevel.valid_iso (o:=o) (D:=s.ms.get j) h
  have onto := RootIdleLevel.coordinate_onto (o:=o) (D:=s.ms.get j) h a
  rw [level] at onto
  obtain ⟨k,g,w,v⟩ := (u.levels s).chart.full j _ onto
  have same := rig s j k ⟨g,w.1⟩
  subst k
  exact ⟨_,_,v,RootTerminal.iso_iso iso w,fun _ _ => rfl⟩

set_option genInjectivity false in
structure Zone (u : System p K h R G S steps) (s : Stage steps) (j : s.Index)
    (o : Orbit G steps) where
  level : o.level = s.i
  π : Fin o.node.b → Fin n → Fin (s.order j)
  f : Fin o.node.b → Fin o.node.d → Fin (s.order j)
  ok : ∀ a, Label u s j o a (π a) (f a)

theorem zone (u : System p K h R G S steps) (rig : Rigid steps)
    (level : o.level = s.i) (eq : Equivalent (model o) (s.ms.get j)) :
    Nonempty (Zone u s j o) := by
  obtain ⟨π,v⟩ := Classical.axiomOfChoice (label u rig level eq)
  obtain ⟨f,w⟩ := Classical.axiomOfChoice v
  exact ⟨⟨level,π,f,w⟩⟩

theorem cover (u : System p K h R G S steps) (rig : Rigid steps)
    (cat : Catalogue.Ready lab O) (x : Fin r) :
    ∃ s : Stage steps, ∃ j, Nonempty (Zone u s j (O x)) := by
  obtain ⟨_,D,_,⟨ms,a,mem⟩,_,_,_,_,_,f,ep⟩ := cat.valid x
  let s := stage (cat.level x) a
  obtain ⟨j,rfl⟩ := List.get_of_mem mem
  exact ⟨s,j,zone u rig rfl ⟨f,ep⟩⟩

structure Spot (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (s : Stage steps) (j : s.Index) where
  x : Fin r
  chart : Zone u s j (O x)
  origin : Fin (O x).node.b

namespace Spot
variable (v : Spot u O s j)

abbrev map := v.chart.π v.origin

theorem extend (rig : Rigid steps) (x : Fin r) (level : (O x).level = s.i)
    (a : Fin (O x).node.b) {π f} (hit : Label u s j (O x) a π f) :
    ∃ v : Spot u O s j, v.x = x ∧ v.map = π := by
  have eq : Equivalent (model (O x)) (s.ms.get j) := ⟨f,hit.2.1.1⟩
  have choose (i) : ∃ ρ g, Label u s j (O x) i ρ g ∧ (i = a → ρ = π) := by
    by_cases e : i = a
    · subst i
      exact ⟨π,f,hit,fun _ => rfl⟩
    obtain ⟨ρ,g,h⟩ := label u rig level eq i
    exact ⟨ρ,g,h,fun same => (e same).elim⟩
  obtain ⟨ρ,h⟩ := Classical.axiomOfChoice choose
  obtain ⟨g,w⟩ := Classical.axiomOfChoice h
  exact ⟨⟨x,⟨level,ρ,g,fun i => (w i).1⟩,a⟩,rfl,(w a).2 rfl⟩

end Spot

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (term term_normal Model Step)
open SWP.RootCitations (Parameters Inputs)
open SWP.Earlier (Orbit)
open SWP.RootWords (limit)
open SWP.OrderAttr (observe Signal)
open SWP.RecordRead (Linked Detectors Checks)
open SWP.LevelNames (Holds)
variable {n b K h R r t e d M i : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j : s.Index}

/-! ## A signed test at the observed points gives a detector at all later levels -/

theorem identify_at {o : Orbit G steps} {D : Model} {q : Fin n → Fin D.size}
    (att : OrbitPull.Attached G (term G steps o.level) D.group q o.A o.ψ)
    {E : Model} {π : Fin n → Fin E.size}
    (ep : Onto G (term G steps o.level) E.group π)
    (same : ∀ z, term G steps o.level z → (π z = E.group.one ↔ q z = D.group.one)) :
    ∃ a f, Readout.Iso o.node.T E.group f ∧
      ∀ z, term G steps o.level z → π z = f (o.node.π a z) := by
  have kill (x) (hx : term G steps o.level x)
      (zero : ∀ a, o.node.π a x = o.node.T.one) : π x = E.group.one := by
    apply (same x hx).mpr
    apply Catalogue.kills att hx
    apply (o.node.kernel x).mpr
    intro a y hy
    have hom : Hom G (term G steps o.level) o.node.T (o.node.π a) :=
      (o.node.coord.onto a).mul
    rw [hom.conj o.node.coord.normal.group hx hy,zero,conjugate_one]
  obtain ⟨a,f,iso,h⟩ := factor (D:=E) o.node.coord ep kill
  exact ⟨a,f,iso,fun z hz => (h z hz).symm⟩

theorem Spot.locate (rig : Rigid steps) (x : Fin r) (level : (O x).level = s.i)
    {D : Model} {q : Fin n → Fin D.size}
    (att : OrbitPull.Attached G (term G steps s.i) D.group q (O x).A (O x).ψ)
    {π} (v : (u.frame s).valid j π)
    (same : ∀ z, term G steps s.i z → (π z = (s.T j).one ↔ q z = D.group.one)) :
    ∃ a : Spot u O s j, a.x = x ∧ a.map = π := by
  have ep := (u.frame s).onto j π v
  have sub := congrArg (term G steps) level.symm
  rw [sub] at att ep same
  obtain ⟨a,f,iso,h⟩ := identify_at (o:=O x) (D:=D) (E:=s.ms.get j) att ep same
  exact Spot.extend rig x level a (f:=f) ⟨v,iso,h⟩

def env (u : System p K h R G S steps) (O : Fin r → Orbit G steps)
    (s : Stage steps) (j : s.Index) :=
  observe S (term_normal G steps s.i).group (fun x : Spot u O s j => x.map)

theorem link (rig : Rigid steps) {P : Fin r → Prop}
    (all : ∀ j, Signal (env u O s j) t d (fun x => P x.x)) :
    ∃ F : (u.frame s).Test, Checks (u.frame s) S F t d ∧ Linked (u.frame s) F O P := by
  obtain ⟨B,h⟩ := Classical.axiomOfChoice all
  refine ⟨fun j π => Holds G S π (B j),fun j =>
    ⟨_,(h j).1,(h j).2.1,fun _ _ => Iff.rfl⟩,?_⟩
  intro x level D q att j π v same
  obtain ⟨a,rfl,rfl⟩ := Spot.locate (u:=u) (D:=D) rig x level att v same
  exact (h j).2.2 a

theorem detectors (inp : Inputs p) (u : System p K h R G S steps)
    (rig : Rigid steps) (cat : Earlier.Catalogue O) (len : steps.length = 3*DyadicCalendar.rounds K)
    (F : Fin r → Nat) (depth : 4^d ≤ limit K e)
    (tests : ∀ (s : Stage steps) (m : Fin M) j,
      Signal (env u O s j) (limit K (operand p h e)) d (fun x => ¬F x.x ∣ m.val+1))
    (le : i ≤ steps.length) :
    Detectors S O F i M (limit K (detectPower p h R e)) := by
  apply RecordRead.all_steps inp.simple.schreier
  intro k ms a m
  let s := stage (Nat.lt_of_lt_of_le k.isLt le) a
  obtain ⟨P,checks,pair⟩ := link (P:=fun x => ¬F x ∣ m.val+1) rig (tests s m)
  obtain ⟨V,short,ok⟩ := u.detector s inp len depth checks
  exact ⟨V,short,fun y lt =>
    (RecordRead.detect inp.simple.schreier cat pair lt ok).trans
      (RecordRead.no_bad _ _ _ _ _)⟩

end

end SWP.RootLevel
