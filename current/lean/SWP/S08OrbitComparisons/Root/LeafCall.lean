import SWP.S08OrbitComparisons.Root.Views

/-! # A conditional letter at one numbered row -/
namespace SWP.RootLevel

open SWP.PositiveWalk
open SWP.Schedule (Step term)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.LeafWords (Alternatives)
open SWP.LevelNames (Holds Inside inputs)
open SWP.RootRequests (Book)
open SWP.RootModels (Index)
open SWP.EdgeRead (rank)
open SWP.ReadingShift (singleton)

variable {n b K h R r C e t d w : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j k : s.Index} {o : Orbit G steps} {M : Index K C O} {a : Atlas u O}

theorem Atlas.chart (a : Atlas u O) {x} (atLevel : (O x).level = s.i) :
    ∃ j, Nonempty (Zone u s j (O x)) := by
  obtain ⟨s',k,v⟩ := a.site x
  have he := Stage.ext (v.level.symm.trans atLevel)
  subst s'
  exact ⟨k,⟨v⟩⟩

structure Call (u : System p K h R G S steps) (s : Stage steps) (j : s.Index)
    (y : Fin (s.order j)) (t d : Nat) where
  test : Gate.Test b
  depth : Gate.Bounded t d test
  valid : ∀ v ∈ inputs test, Inside G S (term G steps s.i) v

namespace Call
variable {y : Fin (s.order j)} (c : Call u s j y t d)

def plan : Alternatives G S (term G steps s.i) s.order 1 t d :=
  ⟨fun _ => j,fun _ => c.test,fun _ => y,fun _ => c.depth,fun _ => c.valid⟩

abbrev table (o : Orbit G steps) (z : Fin o.m) :=
  LeafWords.Table c.plan (u.frame s).group (u.frame s).valid o z

theorem off (v : Zone u s k o) (ne : j ≠ k) : c.table o o.A.one := by
  refine ⟨_,RootLeaves.identity_presents,?_⟩
  intro i
  exact .inl ⟨k,_,_,v.ok i,(v.iso i).1.one,fun _ he => (ne he).elim⟩

theorem silent (v : Zone u s j o) (no : ∀ i, ¬Holds G S (v.π i) c.test) :
    c.table o o.A.one := by
  refine ⟨_,RootLeaves.identity_presents,?_⟩
  intro i
  exact .inl ⟨j,_,_,v.ok i,(v.iso i).1.one,fun _ _ => no i⟩

theorem single (v : Zone u s j o) (i : Fin o.node.b) {f : Fin o.node.d} {z : Fin o.m}
    (image : Prepare.Presents o (singleton o.node.T i f) z)
    (val : v.f i f = y) (iff : ∀ k, Holds G S (v.π k) c.test ↔ k = i) :
    c.table o z := by
  refine ⟨_,image,?_⟩
  intro k
  by_cases he : k = i
  · subst k
    refine .inr ⟨0,_,_,v.ok i,?_,(iff i).mpr rfl,?_⟩
    · rw [ReadingShift.singleton,ite_eq_left rfl]
      exact val
    intro q ne
    exact (ne (Subsingleton.elim _ _)).elim
  refine .inl ⟨j,_,_,v.ok k,?_,fun _ _ h => he ((iff k).mp h)⟩
  rw [ReadingShift.singleton,ite_eq_right he]
  exact (v.iso k).1.one

end Call

namespace Atlas
variable (a : Atlas u O) (M : Index K C O)

theorem rank_row {x} (v : Zone u s j (O x)) (i k : Fin (O x).node.b) :
    rank (v.key (a.dec s j)) k = i.val ↔ k = (a.labels M).row x i := by
  rw [(a.here M v i).1]
  exact ⟨fun he => (v.exact_key _).inj _ _ (he.trans (v.rank_row _ i).symm),
    fun he => he.symm ▸ v.rank_row _ _⟩

theorem at_point {x} (v : Zone u s j (O x)) (book : Book (a.labels M) e w)
    (z : Fin (M.fee (M.index x)).model.size) (pos : Fin (K^2))
    (c : Call u s j (bridge (a.matched M v) z) t d)
    (fires : ∀ i, Holds G S (v.π i) c.test ↔ rank (v.key (a.dec s j)) i = pos.val) :
    c.table (O x) ((book.pts.place (M.index x) pos).put x z) := by
  by_cases small : pos.val < (O x).node.b
  · let i : Fin (O x).node.b := ⟨_,small⟩
    have eq : Fin.castLE ((a.labels M).small x) i = pos := Fin.ext rfl
    rw [← eq]
    exact c.single v _ (book.pts.actual x i z) ((a.here M v i).2 z)
      (fun k => (fires k).trans (a.rank_row M v i k))
  have big := Nat.le_of_not_lt small
  rw [book.pts.absent _ _ _ big]
  apply c.silent v
  intro k yes
  exact Nat.not_le_of_lt (EdgeRead.rank_lt _ k) (by rw [(fires k).mp yes]; exact big)

end Atlas
end SWP.RootLevel
