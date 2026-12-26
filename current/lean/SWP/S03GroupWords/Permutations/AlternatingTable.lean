import SWP.S03GroupWords.Permutations.Enumeration
import SWP.S06FactorActions.Orbits.ActionBounds

/-! # A group table realizing the full alternating group -/

namespace SWP.Gain

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.Pure (Alternating)
open SWP.Label (order)
open SWP.CosetWords (Whole)
variable {n d a b k v i e P H : Nat} {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W] {D B h : W}

variable {G : FinGroup n} {A : Action G d} {T : FinGroup (order k)} {x : Fin k → Fin d} {g : Fin n}

section

open SWP.Support (Injective Flip)

theorem twice {H₀ : Fin n → Prop} [DecidablePred H₀] (grp : FiniteSubgroup G H₀) (out : ¬ H₀ g) :
    2*coreCard H₀ ≤ n := by
  have le : coreCard H₀ ≤ coreCard (fun y => Whole y ∧ ¬ H₀ y) := by
    apply card_inj (G.mul g) _ (fun _ _ _ _ e => cancel_left G e)
    intro i hi
    refine ⟨trivial,?_⟩
    intro h
    have a := grp.2.1 _ _ h (grp.2.2 _ hi)
    rw [G.mul_assoc,G.mul_inv,G.mul_one] at a
    exact out a
  rw [Nat.two_mul]
  have eq := card_split (P:=Whole) (Q:=H₀) (fun _ _ => trivial)
  rw [card_full (P:=Whole) (fun _ => trivial)] at eq
  exact Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq eq)

theorem flip (big : 2 ≤ d) : ∃ f : Fin d → Fin d, Injective f ∧ Support.Odd f := by
  let a : Fin d := ⟨0,Nat.lt_of_lt_of_le (by decide) big⟩
  let b : Fin d := ⟨1,big⟩
  let v : Flip d := ⟨a,b,fun h => Nat.ne_of_lt (show 0 < 1 by decide) (congrArg Fin.val h)⟩
  exact ⟨_,Support.run_injective [v],⟨[v],0,rfl,fun _ => rfl⟩⟩

/-- No alternating table on the tuple has to be supplied. The order
upper bound follows by using one odd permutation, and the lower bound
by the orbit estimate on all even permutations. -/
theorem alternating (big : 2 ≤ d) :
    ∃ T : FinGroup (order d), ∃ B : Action T d, Alternating B := by
  obtain ⟨n,G,A,inj,full⟩ := symmetric d
  let H := fun g => Support.Even (A.act g)
  obtain ⟨dec⟩ := EvenStabilizer.decisions H (fun g =>
    (Support.parity_of_injective (A.inj g)).elim Or.inl
      (fun odd => Or.inr fun even => EvenStabilizer.different even odd))
  let _ : DecidablePred H := dec
  have grp : FiniteSubgroup G H := OrbitCorrection.even_group A
  obtain ⟨f,hf,odd⟩ := flip big
  obtain ⟨g,hg⟩ := full f hf
  have out : ¬ H g := fun h => EvenStabilizer.different (Support.Even.congr h hg) odd
  have small := Nat.le_trans (twice grp out) (Primitive.faith_order (A:=A)
    (fun x _ h => inj _ _ fun i => (h i).trans (A.one i).symm))
  rw [← Label.order_factorial big] at small
  have order' : coreCard H = order d := by
    apply Nat.le_antisymm (Nat.le_of_mul_le_mul_left small (by decide))
    obtain ⟨D,ι,σ,num,hom⟩ := subgroup grp
    have all : Natural.Contains (Batch.along A ι hom) := by
      intro f hf
      obtain ⟨x,e⟩ := full f (Conjugator.injective hf)
      have hx : H x := hf.congr (fun i => (e i).symm)
      exact ⟨σ x,fun i => by change A.act (ι (σ x)) i = _; rw [num.decode _ hx,e]⟩
    have le := Motion.inside_lower all Whole
    rw [card_full (P:=Whole) (fun _ => trivial)] at le
    exact Nat.le_trans le (coreCard_le_n _)
  obtain ⟨T,ι,σ,num,hom⟩ := OrbitCorrection.number_at grp order'
  refine ⟨T,Batch.along A ι hom,⟨fun _ _ e => num.inj _ _ (inj _ _ e),num.valid,?_⟩⟩
  intro f hf
  obtain ⟨x,e⟩ := full f (Conjugator.injective hf)
  have hx : H x := hf.congr (fun i => (e i).symm)
  exact ⟨σ x,fun i => by change A.act (ι (σ x)) i = _; rw [num.decode _ hx,e]⟩

end

end SWP.Gain
