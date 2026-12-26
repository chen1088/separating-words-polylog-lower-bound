import SWP.S05SimpleGroups.RecognizeOrder

/-! # Recognizing a three-cycle by the order test -/
namespace SWP.Recognize
open SWP.PositiveWalk SWP.Pure SWP.Cycles SWP.Counting
open SWP.Support (Action)
open SWP.Affine (gp)
variable {n d r : Nat} {G : FinGroup n} {A : Action G d} {Y : Fin r → Fin n} {x s : Fin n}
  {a e i j u : Fin d} {p : Three d}

theorem complete (big : 7 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (pass : test G Y x) : IsThree A x := by
  obtain ⟨live,ret⟩ := (prime_order three).mp pass.1
  obtain ⟨a,mv⟩ := moves alt live
  have o := orbit ret mv
  rcases casesOf (fun i => Away a (A.act x a) (A.act x (A.act x a)) i ∧ A.act x i ≠ i)
      with ⟨e,he,em⟩|only
  · have p := orbit ret em
    have hf := o.next he
    have hg := o.next hf
    obtain ⟨u,hu,ku⟩ := spare big a (A.act x a) (A.act x (A.act x a)) e
      (A.act x e) (A.act x (A.act x e))
    by_cases fixedPoint : A.act x u = u
    · obtain ⟨j,hj⟩ := cover ⟨a,e,u,Ne.symm he.1,Ne.symm hu.1,Ne.symm ku.1⟩
      exact (fixed (s:=Y j) o p he hf hg hu ku fixedPoint hj (allowed.mp (pass.2 j))).elim
    · obtain ⟨j,hj⟩ := cover ⟨a,e,A.act x e,Ne.symm he.1,Ne.symm hf.1,p.tri.1⟩
      exact (moving (s:=Y j) o p he hf hg hu ku fixedPoint ret hj (allowed.mp (pass.2 j))).elim
  exact o.unique only

/-- Lemma 5.5. The criterion works for any element and from degree seven.
Only the conjugators need to belong to the list. -/
theorem cycle_test (big : 7 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y) (x : Fin n) :
    IsThree A x ↔ test G Y x :=
  ⟨sound alt Y,complete big alt cover⟩

theorem powers (big : 7 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y) (x : Fin n) :
    IsThree A x ↔ x ≠ G.one ∧ gp G x 3 = G.one ∧ ∀ i, Short G (probe G x (Y i)) := by
  apply Iff.trans (cycle_test big alt cover x)
  constructor
  · intro h
    have p := (prime_order three).mp h.1
    exact ⟨p.1,p.2,fun i => allowed.mp (h.2 i)⟩
  · rintro ⟨live,ret,ok⟩
    exact ⟨(prime_order three).mpr ⟨live,ret⟩,fun i => allowed.mpr (ok i)⟩

end SWP.Recognize
