import DFA.RowViews

/-!
# Charging model selection only at leaves

The cost of splitting uses the row parameters a. The cost of the
complete dictionary uses the group order parameter b, once at a
leaf, with a multiplier for the number of distinct orders.
-/
namespace DFA.Revision.Reading
noncomputable section
open Classical Uniform Uniform.Dictionary Sampling Physical Splitting Stream Rows Control

variable {X I : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, IsSimpleGroup (G i)] {a b c r R u : ℕ}
  (D : Dictionary X G R b)

def after (x : X) (V : (D.sheet c).Goal) : (D.sheet c).Goal :=
  fun t => (D.band t).undo 1 ((fun y => start y.a t.1.val x)⁻¹ * V t)

def visibleCost := max 0 readPrice + 1 + 3

lemma after_known {V : (D.sheet c).Goal} (x : X) (h : (D.sheet c).Known readPrice V) :
    (D.sheet c).Known visibleCost (after D x V) := by
  intro t
  have k : (D.band t).See 0 (fun y => start y.a t.1.val x) := by
    intro j
    exact Cheap.letter (A:=D.data t.1.val t.2) (.inr (some (j,x)))
  exact (k.inv.mul (h t)).undo 1

lemma after_done {V : (D.sheet c).Goal} {S : Finset ℕ} {x : X} {w : Tape X}
    (ok : (D.sheet c).Delivers S (after D x V) w) :
    (D.sheet c).Delivers S V (some x::w) := by
  intro t ht
  funext y
  have eq := congrFun (ok t ht) y
  rw [Sheet.output,after] at eq
  rw [Sheet.output,Physical.run,slot,eq]
  let f : (D.band t).Result := fun y => start y.a t.1.val x
  let g : (D.band t).Result := V t
  change f y * (D.band t).spin y ((D.band t).undo 1 (f⁻¹*g) y) = g y
  rw [← pow_one ((D.band t).spin y),Band.undo_at,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left]

def atLeaf (r b u : ℕ) := leafCost r (blockBits b visibleCost u)+1

variable {D}

lemma leaves (B : Atlas D c) (d : ∀ i, Deep.RowData (G i) a)
    (orders : FewOrders G u) (cap : R≤2^r) (x : X) (S : Finset ℕ) (leaf : Leaf r S)
    (V : Task (desks d R b c)) : (view B d).Can x S (2^atLeaf r b u) V := by
  obtain ⟨w,len,ok⟩ := D.leaves c orders cap (by unfold visibleCost; omega : 0<visibleCost)
    S leaf _ (after_known D x (known B d V))
  apply View.extend (show Starts x (some x::w) from ⟨_,rfl⟩) _ (deliver B d (after_done D ok))
  rw [List.length_cons,len,atLeaf,pow_succ,mul_two]
  exact Nat.add_le_add_left Nat.one_le_two_pow _

def cost (r a b u : ℕ) := Physical.fullCost r (gapBits a) (rowBits a) (atLeaf r b u)

theorem mask [Fintype I] (seeds : ∀ i, Seeds (G i)) (few : Fintype.card I ≤ 2^u)
    (data : ∀ i, Nonempty (Deep.RowData (G i) a))
    (na : ∀ i, Nonabelian (G i)) (size : ∀ i, Fintype.card (G i) ≤ 2^b)
    (small : Fintype.card X≤2^b) (lo : u≤b) (ha : r≤a) (hb : r≤b)
    (pos : 0<R) (cap : R≤2^r) (cut : 64*(r+1)≤c) :
    Comparison X G R c (cost r a b u) := by
  obtain ⟨D⟩ := dictionary small size na (cap.trans (Nat.pow_le_pow_right (by decide) hb))
  have orders : FewOrders G u :=
    ⟨Finset.univ.image (fun i => Fintype.card (G i)),
      Finset.card_image_le.trans ((Finset.card_univ).le.trans few),
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨B⟩ := atlas D seeds (few.trans (Nat.pow_le_pow_right (by decide) lo)) c
  let d := fun i => choice (data i)
  obtain ⟨L,p,l,ok⟩ := ready d cap ha b c
  intro x
  obtain ⟨w,⟨v,rfl⟩,len,h⟩ := View.assemble (universal_tree pos cap cut) ok
    le_rfl p l (leaves B d orders cap x) 1
  rw [List.length_cons] at len
  exact ⟨v,len.le,covers B d h⟩

def chargeRate := 2000000
def orderRate := 2*requested visibleCost+2*inversion 7+16
def factor := chargeRate*8+13+orderRate

lemma cost_le (small : r≤a) (b u : ℕ) :
    cost r a b u ≤ factor*((r+1)*(a+1)+(b+1)*(u+1)) := by
  have e : Physical.charge r (gapBits a) (rowBits a) ≤ chargeRate*(a+1) := by
    unfold Physical.charge gapBits rowBits Splitting.width chargeRate
    omega
  have f : blockBits b visibleCost u ≤ orderRate*((b+1)*(u+1)) := by
    have one := Nat.le_mul_of_pos_right (b+1) (Nat.succ_pos u)
    unfold blockBits Uniform.scale
    apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left (requested visibleCost) one)) le_rfl)
      (Nat.le_mul_of_pos_right 16 (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos u)))).trans
    exact le_of_eq (by unfold orderRate; simp only [Nat.succ_eq_add_one]; ring)
  have t : 8*r+(r+2)+1+1≤13*((r+1)*(a+1)) := by
    have : r+1 ≤ (r+1)*(a+1) := Nat.le_mul_of_pos_right (r+1) (Nat.succ_pos a)
    omega
  have z := Nat.mul_le_mul_right (8*(r+1)) e
  rw [show chargeRate*(a+1)*(8*(r+1))=chargeRate*8*((r+1)*(a+1)) by ring] at z
  unfold cost Physical.fullCost atLeaf leafCost factor
  rw [Nat.add_mul _ orderRate,Nat.add_mul _ 13,Nat.mul_add (chargeRate*8),Nat.mul_add 13,
    Nat.mul_add orderRate]
  omega

end
end DFA.Revision.Reading
