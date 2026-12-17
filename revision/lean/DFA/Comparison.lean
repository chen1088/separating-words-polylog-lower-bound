import DFA.WindowSelection
import DFA.RowCosts

/-!
# A single comparison across all bounded simple groups
-/

/-! One mask on all streams. The large group-specific inputs are
now just names on a single window and positive inverses on arbitrary
generating assignments. -/
namespace DFA.Stream
noncomputable section
open Classical Physical Rows Control Selector Sampling Signals Splitting Inverting
variable {I X : Type} {R m b c f g r l : ℕ}
    {F : I → Type} [∀ i, Group (F i)]

def Inverses (X : Type) {I : Type} (F : I → Type) [∀ i, Group (F i)] (u : ℕ) :=
  ∃ a≤u, ∃ P : Tuple X, Fixed P a ∧ ∀ i, ∀ z : X → F i, Full z → Correct z P

def Covers {I : Type} (F : I → Type) [∀ i, Group (F i)] (R c : ℕ) (w : Tape X) :=
  ∀ i (a : Series X (F i)) h (v : F i), h∈candidates R c → Travels a h v →
    Strong a R → Distinct a R h → observed a 0 w=1

def Comparison (X : Type) {I : Type} (F : I → Type) [∀ i, Group (F i)]
    (R c u : ℕ) :=
  ∀ x : X, ∃ w : Tape X, w.length+1≤2^u ∧ Covers F R c (some x::w)

variable [Fintype I] [Fintype X] [∀ i, Fintype (F i)] [∀ i, IsSimpleGroup (F i)]

theorem given_book (B : Book (Pulse X R) F m) (L : ∀ i, Kit (F i) b)
    (pos : 0<R) (scale : R≤2^r) (cut : 64*(r+1)≤c)
    (count : Fintype.card I≤2^l) (le : l+r≤b) (sx : Fintype.card X≤2^b)
    (names : m≤2^f) (inv : Inverses (Lifted X (viewSize R)) F (2^g)) :
    Comparison X F R c (comparisonPrice r b f g) := by
  intro x
  have rb : r≤b := by omega
  have cap := scale.trans (Nat.pow_le_pow_right (by decide) rb)
  have arms := local_inputs B L c sx cap
  obtain ⟨a,small,P,k,ok⟩ := inv
  have access : Universal (arena B L c) (viewSize R) (2^g) :=
    ⟨a,small,P,k,fun t => ok t.1⟩
  have valid (t : Index I R c) : (arena B L c t).h∈candidates R c := t.2.property
  obtain ⟨w,len,out⟩ := first_mask (arena_size B L c scale rb) pos scale cut valid
    (le_refl (viewSize R)) access (arena_full B L c (by unfold viewSize; omega))
    (arena_straight B L c) (arena_efficient B L c scale rb)
    arms (index_card c count scale le) (upper_local names) le_rfl x
  refine ⟨w,len.trans (Nat.pow_le_pow_right (by decide) (compare_bound r b f g)),?_⟩
  intro i a h v period tr full diff
  exact transfer_grid B L c out period tr full diff

end
end DFA.Stream

/-! Use a complete visible window within each common return
block, and restore the initial marked letter. -/
namespace DFA.Uniform.Dictionary
noncomputable section
open Classical Bounds NormalWords Selector Stream Physical Splitting Finset
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {R b c h : ℕ} (D : Dictionary X G R b)
variable (c : ℕ)
variable [∀ i, IsSimpleGroup (G i)] {r : ℕ}

def blockBits (b a u : ℕ) :=
  2*(requested a*(scale b+1))+2*((inversion 7*(u+1))*(scale b+1))+16

lemma leaf_capacity (b a u : ℕ) :
    Physical.budget (allowance b (requested a)) (inverseBound b u)≤2^blockBits b a u :=
  budget_bound (le_refl (2^(requested a*(scale b+1))))
    (le_refl (2^((inversion 7*(u+1))*(scale b+1))))

theorem leaves [Fact Linear.TwoClasses] {u : ℕ} (orders : FewOrders G u) (cap : R≤2^r) {a : ℕ} (pos : 0<a) :
    (D.sheet c).Leaves r a (Physical.leafCost r (blockBits b a u)) := by
  intro S h W known
  obtain ⟨l,lo,hi,dv⟩ := leaf_block h cap
  have fit : viewSize R≤l*2 := by unfold viewSize; omega
  obtain ⟨w,len,ok⟩ := D.flat c orders fit (fun h t => dvd_mul_of_dvd_left (dv h t) 2)
    known pos (leaf_capacity b a u)
  apply Sheet.solves_le _ ok
  rw [len,Physical.leafCost,pow_add _ _ (blockBits b a u),pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)

def price (r b u : ℕ) := Physical.leafCost r (blockBits b (Sheet.budgets r 3) u)+
  Sheet.splitCost r b 101+1

include D in
theorem compare [Fact Linear.TwoClasses] {u : ℕ} (orders : FewOrders G u) (le : r≤b) (pos : 0<R) (cap : R≤2^r) (cut : 64*(r+1)≤c) :
    Comparison X G R c (price r b u) := by
  intro x
  have live : 0<Sheet.budgets r 3 := by unfold Sheet.budgets; omega
  obtain ⟨w,len,ok⟩ := Sheet.one_mask le pos cap cut (fun t => t.1.property)
    (D.mark_known c x) (D.leaves c orders cap live)
  refine ⟨w,?_,D.covers (D.mark_done x ok)⟩
  rw [len,price,pow_succ,mul_two]
  exact Nat.add_le_add_left Nat.one_le_two_pow _

end
end DFA.Uniform.Dictionary

/-! The cost of the shifted alphabets, in terms of the original
number of differences and window size. -/
namespace DFA.Stream
noncomputable section
open Physical
variable {X I : Type} {F : I → Type} [∀ i, Group (F i)] {R r l c u v : ℕ}

lemma Comparison.weaken (h : Comparison X F R c u) (le : u≤v) : Comparison X F R c v := by
  intro x
  obtain ⟨w,b,h⟩ := h x
  exact ⟨w,b.trans (Nat.pow_le_pow_right (by decide) le),h⟩

lemma room (l : ℕ) : 2^l ≤ 2^(2*l+3) :=
  Nat.pow_le_pow_right (by decide) (by omega)

lemma shifted_size [Fintype X] (letters : Fintype.card X≤2^l) (period : R≤2^l) :
    Fintype.card (Pulse X R)≤2^(2*l+3) ∧ Fintype.card (Lifted X (viewSize R))≤2^(2*l+3) := by
  have v : 3*R+1≤4*2^l := by have := Nat.one_le_two_pow (n:=l); omega
  simp only [Lifted, Pulse,viewSize,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  have small := Nat.mul_le_mul period letters
  have big := Nat.mul_le_mul v letters
  rw [Nat.mul_assoc,← pow_add,← two_mul] at big
  rw [← pow_add,← two_mul] at small
  rw [pow_add]
  have := Nat.one_le_two_pow (n:=2*l)
  omega

def altCost (l s : ℕ) := 5000000000*(l+1)^2+1320*s

lemma alt_fee (le : r≤l) (s : ℕ) :
    comparisonPrice r (2*l+1) (81000*(2*l+3+1)+330*s)
      (4592970*(2*l+3+1)^2+330*s) ≤ altCost l s := by
  unfold comparisonPrice altCost
  have w := Nat.mul_le_mul_right (2*l+1+1) (Nat.add_le_add_right le 1)
  nlinarith only [w,Nat.zero_le l,Nat.zero_le (l^2),Nat.zero_le (l^3)]

end
end DFA.Stream

/-! A comparison for the full bounded family. We state the group
order count separately so that none of the intervening lemmas needs
to enumerate finite simple groups. -/
namespace DFA.Uniform
open Classical Bounds Sampling Stream Dictionary
variable {I X : Type} [Fintype X] {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] {R b c r : ℕ}

def orderBits (r : ℕ) := 512*(r+1)

def requestFee := 6400+entryCost+charge 101 611
def blockFee := 2*requestFee+2*inversion 7*513+16

lemma request_bound (r : ℕ) :
    requested (Sheet.budgets r 3) ≤ requestFee*(r+1) := by
  rw [Nat.mul_succ requestFee]
  unfold requested Sheet.budgets requestFee
  rw [Nat.add_mul, Nat.add_mul]
  omega

def basicSize (r b : ℕ) := (r+1)*(b+1)

lemma block_bound (r b : ℕ) :
    blockBits b (Sheet.budgets r 3) (orderBits r) ≤ blockFee*basicSize r b := by
  have one : 1≤(r+1)*(b+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have cnt : orderBits r+1 ≤ 513*(r+1) := by unfold orderBits; omega
  unfold blockBits scale
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ (request_bound r))) (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (inversion 7) cnt))))
    (show 16≤16*((r+1)*(b+1)) from Nat.le_mul_of_pos_right _ one)).trans
  exact le_of_eq (by unfold blockFee basicSize; ring)

def maskFee := 13+blockFee+Sheet.splitFee 101
def maskPrice (r b : ℕ) := maskFee*basicSize r b

lemma price_bound (le : r≤b) : Dictionary.price r b (orderBits r) ≤ maskPrice r b := by
  have a : 8*r+(r+2)+1+1≤13*basicSize r b := by
    have lb : r+1 ≤ basicSize r b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have k : Sheet.splitCost r b 101 ≤ Sheet.splitFee 101*basicSize r b :=
    Sheet.split_bound le 101
  have l := block_bound r b
  unfold Dictionary.price maskPrice maskFee Physical.leafCost
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem comparison [Fact Linear.TwoClasses] (pos : 0<R) (period : R≤2^r)
    (cut : 64*(r+1)≤c) (le : r≤b)
    (letters : Fintype.card X≤2^b) (size : ∀ i, Fintype.card (G i)≤2^b)
    (nonab : ∀ i, Nonabelian (G i)) (orders : FewOrders G (orderBits r)) :
    Comparison X G R c (maskPrice r b) := by
  obtain ⟨D⟩ := dictionary letters size nonab
    (period.trans (Nat.pow_le_pow_right (by decide) le))
  exact (D.compare c orders le pos period cut).weaken (price_bound le)

end DFA.Uniform
