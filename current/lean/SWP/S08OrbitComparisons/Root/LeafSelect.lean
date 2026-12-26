import SWP.S08OrbitComparisons.Root.LeafCall

/-! # One alternative suffices for any model, row and record bit -/
namespace SWP.RootLevel.Atlas

open SWP.PositiveWalk
open SWP.Schedule (Step term)
open SWP.RootCitations (Parameters)
open SWP.Earlier (Orbit)
open SWP.LeafWords (Alternatives Encodes)
open SWP.LevelNames (Holds)
open SWP.RootRequests (Book)
open SWP.RootModels (Index)
open SWP.EdgeRead (rank)
open SWP.OrderAttr (Signal)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Values)
open SWP.LastTree (Top)

variable {n b K h R r C e t d w q : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {u : System p K h R G S steps} {s : Stage steps}
  {j k : s.Index} {M : Index K C O} {a : Atlas u O} {J : Keys O q} {A : Fin q → Prop}
  {F : Values O}

def Written (u : System p K h R G S steps) (s : Stage steps)
    (J : Keys O q) (A : Fin q → Prop) (F : Values O) (t d : Nat) :=
  ∃ l, ∃ plan : Alternatives G S (term G steps s.i) s.order l t d,
    l ≤ 1 ∧ Encodes J A s.i F plan (u.frame s).group (u.frame s).valid

theorem idle (a : Atlas u O) (none : ∀ x, (O x).level = s.i → F x = (O x).A.one) :
    Written u s J A F t d := by
  let plan := RootTerminal.empty_plan (G:=G) (S:=S) s.order (term G steps s.i) t d
  have unit (x) (hx : (O x).level = s.i) :
      LeafWords.Table plan (u.frame s).group (u.frame s).valid (O x) (O x).A.one := by
    obtain ⟨k,⟨v⟩⟩ := a.chart hx
    refine ⟨_,RootLeaves.identity_presents,fun i => ?_⟩
    exact .inl ⟨k,_,_,v.ok i,(v.iso i).1.one,fun j => Fin.elim0 j⟩
  refine ⟨0,plan,by decide,?_,fun x hx _ _ => unit x hx⟩
  intro x hx _
  rw [none x hx]
  exact unit x hx

def Fire (a : Atlas u O) (s : Stage steps) (j : s.Index) (J : Keys O q)
    (A : Fin q → Prop) (bit : Fin r → Bool) (pos : Fin (K^2)) (v : Spot u O s j) :=
  (Top J A (J.key v.x) ∧ bit v.x = true) ∧ rank (v.chart.key (a.dec s j)) v.origin = pos.val

theorem select (book : Book (a.labels M) e w)
    (m : Fin M.size) (pos : Fin (K^2)) (bit : Fin r → Bool) (z : Fin (M.fee m).model.size)
    (read : ∀ j, Signal (env u O s j) t d (a.Fire s j J A bit pos)) :
    Written u s J A (Restore.letter (book.pts.place m pos) z bit) t d := by
  by_cases has : ∃ j, Matched M m s j
  case neg =>
    apply a.idle
    intro x level
    obtain ⟨k,⟨v⟩⟩ := a.chart level
    have ne : M.index x ≠ m := by
      intro eq
      subst m
      exact has ⟨k,a.matched M v⟩
    rw [Restore.letter,book.pts.other _ _ _ ne,ite_self]
  obtain ⟨j,match_j⟩ := has
  obtain ⟨B,small,ok,reads⟩ := read j
  let c : Call u s j (bridge match_j z) t d := ⟨B,small,ok⟩
  have on (x) (v : Zone u s j (O x)) (i) :
      Holds G S (v.π i) c.test ↔
        (Top J A (J.key x) ∧ bit x = true) ∧ rank (v.key (a.dec s j)) i = pos.val :=
    reads ⟨x,v,i⟩
  refine ⟨1,c.plan,Nat.le_refl _,?_,?_⟩
  · intro x level top
    obtain ⟨k,⟨v⟩⟩ := a.chart level
    by_cases he : k = j
    · subst k
      have he := unique_model (a.matched M v) match_j
      subst m
      rw [Restore.letter]
      by_cases yes : bit x = true
      · rw [ite_eq_left yes]
        exact a.at_point M v book z pos c (fun i => (on x v i).trans
          ⟨And.right,fun p => ⟨⟨top,yes⟩,p⟩⟩)
      rw [ite_eq_right yes]
      exact c.silent v (fun i h => yes ((on x v i).mp h).1.2)
    have ne : M.index x ≠ m := by
      intro eq
      subst m
      exact he (a.unique_slot M (a.matched M v) match_j)
    rw [Restore.letter,book.pts.other _ _ _ ne,ite_self]
    exact c.off v (Ne.symm he)
  intro x level _ no
  obtain ⟨k,⟨v⟩⟩ := a.chart level
  by_cases he : k = j
  · subst k
    exact c.silent v (fun i h => no ((on x v i).mp h).1.1)
  exact c.off v (Ne.symm he)

end SWP.RootLevel.Atlas
