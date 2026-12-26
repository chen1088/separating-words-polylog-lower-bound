import SWP.Foundations.SubgroupNumbering
import SWP.S03GroupWords.SimpleGroups.PurePeel

/-! # Restricting even permutations and extending cycles -/

namespace SWP.Natural

open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action Even)
open SWP.CosetWords (Whole)
variable {n a b : Nat} {G : FinGroup n} {A : Action G a} {B : Action G b}

def Contains (A : Action G a) := ∀ f, Even f → ∃ g, ∀ i, A.act g i = f i

theorem onto_of_inj {f : Fin n → Fin n} (inj : ∀ i j, f i = f j → i = j) :
    ∀ y, ∃ i, f i = y := by
  let R := SimpleQuotients.Image f Whole
  have le := Section.card_inj (H:=Whole) (B:=R) f (fun i _ => ⟨i,trivial,rfl⟩)
    (fun i j _ _ => inj i j)
  have inc (x) (_ : R x) : Whole x := trivial
  intro y
  obtain ⟨x,_,e⟩ := card_of_equal inc (Nat.le_antisymm (card_mono inc) le) y trivial
  exact ⟨x,e⟩

end SWP.Natural

namespace SWP.OrbitCorrection

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
variable {n k d b s a c r : Nat} {G : FinGroup n} {D : FinGroup k} {A : Action G d}
  {H : Fin n → Prop} {t : Fin s → Nat}

section

open SWP.Pure
variable {U : Fin d → Prop} {f : Fin k → Fin n} {e : Fin b → Fin d} {c : Fin d → Fin b}

def restrict_action (A : Action G d) (hom : KernelTests.Hom D G f) (num : Numbering U e c)
    (st : ∀ g i, U i → U (A.act (f g) i)) : Action D b where
  act g j := c (A.act (f g) (e j))
  one j := by rw [hom.one,A.one,num.encode]
  mul g y j := by rw [hom,A.mul,num.decode _ (st y _ (num.valid j))]

theorem restrict_law (A : Action G d) (hom : KernelTests.Hom D G f) (num : Numbering U e c)
    (st : ∀ g i, U i → U (A.act (f g) i)) (g i) :
    e ((restrict_action A hom num st).act g i) = A.act (f g) (e i) :=
  num.decode _ (st g _ (num.valid i))

theorem move_swap (num : Numbering U e c) (a b i) :
    e (Pure.trans a b i) = Pure.trans (e a) (e b) (e i) := by
  by_cases l : i = a
  · rw [l,trans_left,trans_left]
  by_cases r : i = b
  · rw [r,trans_right,trans_right]
  rw [trans_fixed l r,trans_fixed (fun eq => l (num.inj _ _ eq)) (fun eq => r (num.inj _ _ eq))]

theorem map_cycle (num : Numbering U e c) (a b c' i) :
    e (cycle a b c' i) = cycle (e a) (e b) (e c') (e i) := by
  rw [cycle,cycle,move_swap num,move_swap num]

theorem map_triple (num : Numbering U e c) {a b c'} (t : Triple a b c') :
    Triple (e a) (e b) (e c') :=
  ⟨fun h => t.1 (num.inj _ _ h),fun h => t.2.1 (num.inj _ _ h),fun h => t.2.2 (num.inj _ _ h)⟩

theorem even_group (A : Action G d) : FiniteSubgroup G (fun g => Support.Even (A.act g)) :=
  ⟨Support.even_id.congr (fun i => (A.one i).symm),
    fun _ _ hx hy => (hx.mul hy).congr (fun i => (A.mul _ _ i).symm),
    fun g hg => hg.inverse (A.redo g)⟩

variable {q : Fin n → Fin k}

end

section

open SWP.Pure

theorem number_at [DecidablePred H] (grp : FiniteSubgroup G H) (eq : coreCard H = k) :
    ∃ D : FinGroup k, ∃ f q, Numbering H f q ∧ KernelTests.Hom D G f := by
  subst k
  exact subgroup grp

end

end SWP.OrbitCorrection

namespace SWP.EvenStabilizer

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Odd)
variable {n k d b a : Nat} {H : Fin n → Prop} {x y : Fin n}

section

open SWP.Support (Flip backwards)
open SWP.Pure (Small used)

theorem off_end (p : Fin d) (ss : List (Flip d)) (sm : Small p.val ss) : Support.run ss p = p := by
  induction ss with
  | nil => rfl
  | cons x ss ih =>
    have l := sm x (.head _)
    rw [Support.run,ih (fun t h => sm t (.tail _ h))]
    exact x.fixed (fun e => Nat.lt_irrefl _ (e ▸ l.1 : x.a.val < x.a.val))
      (fun e => Nat.lt_irrefl _ (e ▸ l.2 : x.b.val < x.b.val))

/-- Removing the last point of an identity word cancels flips in pairs. -/
theorem identity_length (k : Nat) (le : k ≤ d) (ss : List (Flip d)) (sm : Small k ss)
    (id : ∀ i, Support.run ss i = i) : ∃ j, ss.length = j+j := by
  induction k generalizing ss with
  | zero =>
    cases ss with
    | nil => exact ⟨0,rfl⟩
    | cons x xs => exact (Nat.not_lt_zero _ (sm x (.head _)).1).elim
  | succ k ih =>
    let p : Fin d := ⟨k,le⟩
    obtain ⟨y,ys,t,_,sub,len,e⟩ := Pure.peel p ss sm
    have eq := (e p).symm.trans (id p)
    rw [off_end p ys sub,Pure.trans_left] at eq
    subst y
    have rest (i) : Support.run ys i = i := by
      have a := (e i).symm.trans (id i)
      rwa [Pure.trans_same] at a
    obtain ⟨j,hj⟩ := ih (Nat.le_of_succ_le le) ys sub rest
    exact ⟨t+j,by rw [len,used,ite_eq_left rfl,hj,Nat.add_zero,Nat.add_add_add_comm]⟩

theorem different {f : Fin d → Fin d} (even : Support.Even f) (odd : Odd f) : False := by
  obtain ⟨xs,j,a,h⟩ := even
  obtain ⟨ys,k,b,e⟩ := odd
  have id (i) : Support.run (backwards xs ++ ys) i = i := by
    rw [Support.run_append,e,← h,Support.run_backwards]
  obtain ⟨l,eq⟩ := identity_length d (Nat.le_refl _) _
    (fun t _ => ⟨t.a.isLt,t.b.isLt⟩) id
  rw [List.length_append,Support.backwards_len,a,b,← Nat.add_assoc,Nat.add_add_add_comm j j k k] at eq
  by_cases le : l ≤ j+k
  · exact Nat.not_lt_of_ge (Nat.add_le_add le le) (Nat.lt_of_succ_le (Nat.le_of_eq eq))
  have gt := Nat.lt_of_not_le le
  have lt := Nat.add_lt_add_of_le_of_lt (show j+k+1 ≤ l from gt) gt
  rw [Nat.succ_add] at lt
  exact Nat.lt_irrefl _ (eq ▸ lt : l+l < l+l)

/-- A finite family of yes/no proofs can be turned into a decision table
without a choice principle. -/
theorem decisions (H : Fin n → Prop) (em : ∀ i, H i ∨ ¬H i) : Nonempty (DecidablePred H) := by
  obtain ⟨f,e⟩ := CosetWords.finite_selection (fun i (b : Bool) => b = true ↔ H i) (by
    intro i
    rcases em i with h | h
    · exact ⟨true,fun _ => h,fun _ => rfl⟩
    · exact ⟨false,(fun e => nomatch e),fun x => (h x).elim⟩)
  exact ⟨fun i => if he : f i = true then isTrue ((e i).mp he)
    else isFalse (fun h => he ((e i).mpr h))⟩

end

end SWP.EvenStabilizer
