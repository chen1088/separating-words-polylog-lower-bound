import SWP.S08OrbitComparisons.Branches.PrepareScript

/-! # Supplying the earlier key-control and extra-call hypotheses -/

namespace SWP.Prepare
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Variant Selection)
open SWP.LastTree (Family Response Solution)
open SWP.Earlier (Orbit Prior Catalogue)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {a b c d e h l m n p q r u v B K H L M N : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {Z : Keys O q} {x y : Fin r}
  {A sel : Fin q → Prop} {U : Dictionary 2 b} {P V : PositiveWord b} {g : Fin n} {i j : Int}
  {req : Fin N → ∀ x, Fin (O x).m}

section
variable {want : ∀ x, Fin (O x).m} {side : End}
open TwoLeaves (Active Closed Ordinary)

theorem both_children {tag : Fin q → Nat} {test : Periods.Test} {dir : Bool}
    (closed : Closed Z A) (active : Active Z A (Z.key x))
    (selected : ∀ u, sel u → Active Z A u)
    (p : Response Z (Ordinary Z tag A test dir) sel want g) : ExtraCalls.Passed O x g := by
  constructor
  · intro y prior
    have e := ExtraCalls.simple Z prior
    exact p.rest _ (TwoLeaves.shared closed active e _ _ _)
      (fun r => (selected _ r).2.2 _ active.2.1 e)
  intro j ok
  exact p.auxiliary _ _ ok (TwoLeaves.shared closed active (ExtraCalls.auxiliary Z ok) _ _ _)

theorem descent {tag : Fin q → Nat} {test : Periods.Test} {dir : Bool}
    (cat : Catalogue O) (closed : Closed Z A) (active : Active Z A (Z.key x))
    (selected : ∀ u, sel u → Active Z A u)
    (p : Response Z (Ordinary Z tag A test dir) sel want g) :
    (∃ v, Presents (O x) v ((O x).ψ g)) ∧ (O x).θ g = (O x).P.one := by
  have pass := both_children closed active selected p
  obtain ⟨y,h,e⟩ := pass.image cat
  exact ⟨⟨fun i => (O x).node.π i y,y,h,e,fun _ => rfl⟩,pass.fixed cat⟩

theorem restrict (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (unit : Identity Z A req)
    (control : ∀ B, Selection Z A B → ∀ i, Control Z A B req (evalPositive G S V) H L (req i))
    (sol : Solution S U Z A req V) : LastTree.Restrict S U Z A req V (K^(d+c+1)) := by
  intro B a
  refine ⟨copiesFor H L,(pay big span length).2,?_⟩
  intro i
  exact (control _ a i).realize a fam pr sol unit .left

theorem pins {pin : ∀ x, ExtraCalls.Pin (O x)}
    (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (unit : Identity Z A req) (sol : Solution S U Z A req V)
    (control : ∀ B, Selection Z A B → Control Z A B req (evalPositive G S V) H L
      (fun x => (O x).ψ (pin x).lift)) : ExtraCalls.Prepared S U Z A pin V (K^(d+c+1)) := by
  refine ⟨copiesFor H L,(pay big span length).2,?_⟩
  intro B a
  obtain ⟨P,v,h⟩ := (control _ a).realize a fam pr sol unit .left
  exact ⟨P,v,h.selected,h.rest,h.auxiliary⟩

end

section
variable {wanted : Fin M → ∀ x, Fin (O x).m}

/-! ## Common positive variants for prescribed controls at either end -/

def Prepared (S : Fin b → Fin n) (U : Dictionary 2 b) (Z : Keys O q) (A sel : Fin q → Prop)
    (V : PositiveWord b) (wanted : Fin M → ∀ x, Fin (O x).m) (budget : Nat) :=
  ∃ l, 1 ≤ l ∧ l ≤ budget ∧ (copies V l).length ≤ budget*V.length ∧
    ∀ j (side : End), ∃ P, Variant U P (copies V l) ∧
      P.length ≤ budget*V.length ∧ (expand U P).length = l*(expand U V).length ∧
      Response Z A sel (wanted j) (compareAt G S P (copies V l) side)

theorem expanded_copies (U : Dictionary a b) (V l) :
    (expand U (copies V l)).length = l*(expand U V).length := by
  induction l with
  | zero => exact (Nat.zero_mul _).symm
  | succ l ih =>
    rw [copies,expand_add,List.length_append,ih,Nat.succ_mul]

/-- One polynomial reference power, uniform even in the end and virtual times.
The input controls are signed scripts with a specified key test. -/
theorem prepare (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d)
    (fam : Family Z A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution S U Z A req V) (unit : Identity Z A req)
    (pick : Selection Z A sel)
    (control : ∀ j, Control Z A sel req (evalPositive G S V) H L (wanted j)) :
    Prepared S U Z A sel V wanted (K^(d+c+1)) := by
  obtain ⟨pos,cost⟩ := pay big span length
  have fit : (copies V (copiesFor H L)).length ≤ K^(d+c+1)*V.length := by
    rw [WordMerge.copies_length]
    exact Nat.mul_le_mul_right _ cost
  refine ⟨copiesFor H L,pos,cost,fit,?_⟩
  intro j side
  obtain ⟨P,v,h⟩ := (control j).realize pick fam pr sol unit side
  exact ⟨P,v,Nat.le_trans (Nat.le_of_eq v.1.length) fit,
    (v.1.width U).trans (expanded_copies U V _),h⟩

end

end SWP.Prepare
