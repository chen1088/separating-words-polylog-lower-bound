import DFA.RankMachine
import DFA.CoveredRank

/-!
# Comparing short-word ranks with state costs

These inequalities hold at finite lengths and use no group
theory. The upper comparison uses the at-most-length extremum
because two cut lists can have different lengths.
-/
namespace DFA.Revision.Rank
noncomputable section
open Classical PrefixImages
variable {σ : Type} {x y w u v z : Word} {p q : List Word} {n d : ℕ}

lemma eval_last {α : Type} (A : DFA Bool α) (w : Word) (a : Bool) :
    A.eval (w++[a])=A.step (A.eval w) a := by
  rw [eval,evalFrom_of_append]; rfl

lemma Split.small (h : Split z w p u) (hw : w.length≤n) : u.length≤n := by
  rw [← h.recover,List.length_append] at hw
  omega

lemma Split.run (h : Split z w p u) (hw : w.length≤n)
    (f : Word → Bool) (A : DFA Bool σ) :
    (machine z n f A).eval w=(A.eval (p.map f),recent z.length w,buffer n u) := by
  induction h with
  | start => rfl
  | @cut w p u a h hit ih =>
    have le : w.length≤n := by simp at hw; omega
    rw [eval_last,ih le,List.map_append,List.map_singleton,eval_last]
    change step z n f A _ a=_
    simp only [step,read_buffer (h.small le),read_recent,ends_with,if_pos hit]
  | @more w p u a h miss ih =>
    have le : w.length≤n := by simp at hw; omega
    rw [eval_last,ih le]
    change step z n f A _ a=_
    simp only [step,read_buffer (h.small le),read_recent,ends_with,if_neg miss]

lemma Split.simulate (h : Split z w p u) (hw : w.length≤n)
    (f : Word → Bool) (A : DFA Bool σ) :
    w ∈ (machine z n f A).accepts ↔ (p++[u]).map f ∈ A.accepts := by
  rw [mem_accepts,mem_accepts,h.run hw,List.map_append,List.map_singleton,eval_last]
  change A.step _ (f (buffer n u).val)∈A.accept ↔ _
  rw [read_buffer (h.small hw)]

theorem upper (b : Bool) (n : ℕ) (pos : 1≤d) :
    maximum b n d≤atMost (cutBound n d) := by
  apply rank_le.mpr
  rintro x y ⟨ne,hx,hy,_⟩
  obtain ⟨z,hz,l,r⟩ := sparse d hx hy
  have big := pos.trans_eq hz.symm
  obtain ⟨p,u,left⟩ := split_exists z x
  obtain ⟨q,v,right⟩ := split_exists z y
  have different : p++[u]≠q++[v] := by
    intro e
    have h := congrArg List.flatten e
    simp only [List.flatten_append,List.flatten_singleton,left.recover,right.recover] at h
    exact ne h
  obtain ⟨f,hf⟩ := label _ _ different
  have ll : ((p++[u]).map f).length≤cutBound n d := by
    rw [List.length_map,List.length_append,left.length big]; exact l
  have rr : ((q++[v]).map f).length≤cutBound n d := by
    rw [List.length_map,List.length_append,right.length big]; exact r
  obtain ⟨σ,fin,A,dist,cap⟩ := atMost_le.mp le_rfl _ _ hf ll rr
  refine ⟨_,inferInstance,machine z n f A,?_,z,hz,(image n f A z big).trans cap⟩
  rwa [left.simulate hx.le,right.simulate hy.le]

/-- Both comparisons in the rank theorem. The second lower bound
uses the maximum over balanced pairs on both sides. -/
theorem comparison (pos : 1≤d) (_le : d≤n) :
    (1≤shrink n d → separationNumber (shrink n d)≤maximum false n d) ∧
    maximum false n d ≤ atMost (1+2*(n+1-d)/2^d) ∧
    (2≤shrink n d → ordinary true (shrink n d)≤maximum true n d) := by
  refine ⟨fun h => ?_,upper false n pos,fun h => lower true pos (by omega)⟩
  rw [← ordinary_eq]
  exact lower false pos h

end
end DFA.Revision.Rank
