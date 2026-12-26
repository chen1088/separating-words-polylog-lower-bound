import SWP.S06FactorActions.Schedules.Subnormal

/-! # Composition length with multiplicity

An exact sequence joins composition series of its two smaller groups.
The two lengths add, including repeated occurrences of a simple group.
-/

namespace SWP.Series
open SWP.PositiveWalk SWP.Counting SWP.Subnormal
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
variable {n m l b N d k : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l}
  {π : Fin b → Fin l → Fin n}

inductive Length : {n : Nat} → FinGroup n → Nat → Prop
  | unit {n : Nat} {G : FinGroup n} (all : ∀ x, x = G.one) : Length G 0
  | simple {n : Nat} {G : FinGroup n} (hs : Powers.Simple G) (live : ∃ x, x ≠ G.one) : Length G 1
  | step {n m l i j : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l} {f a d : _}
      (seq : Exact G T V f a d) (up : Length T i) (low : Length V j) : Length G (i+j)

theorem pos (G : FinGroup n) : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt

theorem length_exists (G : FinGroup n) : ∃ i, Length G i := by
  suffices aux : ∀ k n, n ≤ k → ∀ G : FinGroup n, ∃ i, Length G i from
    aux n n (Nat.le_refl _) G
  intro k
  induction k with
  | zero =>
    intro n le G
    exact (Nat.not_lt_of_ge le (pos G)).elim
  | succ k ih =>
    intro n le G
    rcases casesOf (fun x => x ≠ G.one) with live | none
    · rcases casesOf (fun x => x ≠ G.one ∧ ¬∀ y, Minimal.closure G x y)
        with ⟨x,ne,miss⟩ | full
      · have norm := Minimal.closure_normal G x
        have proper : coreCard (Minimal.closure G x) < n := by
          rcases casesOf (fun y => ¬Minimal.closure G x y) with ⟨y,hy⟩ | no
          · have lt := card_lt (P:=Minimal.closure G x) (Q:=Whole) (fun _ _ => trivial) trivial hy
            rwa [card_full (P:=Whole) (fun _ => trivial)] at lt
          · exact (miss (fun y => (Decidable.em _).elim id (fun e => (no y e).elim))).elim
        have size : 1 < coreCard (Minimal.closure G x) := by
          have lt := card_lt (P:=fun i => i = G.one) (Q:=Minimal.closure G x)
            (fun _ h => h ▸ norm.1.1) (Minimal.closure_self G x) ne
          rwa [card_single G.one (fun _ => Iff.rfl)] at lt
        obtain ⟨m,T,D,f,a,d,seq,_⟩ := make_exact norm
        have lt := Nat.mul_lt_mul_of_pos_right size (pos T)
        rw [Nat.one_mul,← seq.count] at lt
        obtain ⟨i,up⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)) T
        obtain ⟨j,low⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le proper le)) D
        exact ⟨_,.step seq up low⟩
      · refine ⟨1,.simple ?_ live⟩
        rintro H norm ⟨x,hx,ne⟩ y
        apply Minimal.closure_sub norm hx y
        by_cases keep : Minimal.closure G x y
        · exact keep
        · exact (full x ⟨ne,fun all => keep (all y)⟩).elim
    · exact ⟨0,.unit (fun x => (Decidable.em _).elim id (fun e => (none x e).elim))⟩

end SWP.Series
