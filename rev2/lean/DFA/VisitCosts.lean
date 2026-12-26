import DFA.PrimeCounts
import DFA.DiameterConclusion
import DFA.DeepRound

/-!
# One price for the three comparisons at a scale

The scale g will have frequency proportional to 1/g. Use a global
integer t for the logarithmic divisor and keep every rounding loss.
-/
namespace DFA.Revision
noncomputable section
open Classical NormalWords Descent Assembly Phases Sampling
variable {r g t u c : ℕ}

structure Range (r g t : ℕ) : Prop where
  pos : 1≤t
  low : t≤g
  high : g≤2*(r+1)
  room : 2^(512*t)≤r+1

def price (r g t : ℕ) := (r+1)*(r+1+g^2/t)

lemma Range.t_le (a : Range r g t) : t≤r+1 :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
    (show t≤512*t by omega)).trans a.room)

lemma Range.positive (a : Range r g t) : 1≤g := a.pos.trans a.low

lemma base_price (r g t : ℕ) : (r+1)^2 ≤ price r g t := by
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

lemma round_price (r g t : ℕ) : r+1 ≤ price r g t :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans (by rw [← sq]; exact base_price _ _ _)

lemma Range.scaled (a : Range r g t) : g^2≤t*(r+1+g^2/t) := by
  have h := Nat.lt_mul_div_succ (g^2) a.pos
  rw [Nat.left_distrib,Nat.mul_succ] at *
  have := Nat.le_mul_of_pos_right t (Nat.succ_pos r)
  omega

lemma Range.prep (a : Range r g t) : Revision.prep r g ≤ 800*price r g t := by
  have bound := prep_bound (g:=g)
    ((Nat.pow_le_pow_right (by decide) (show 2*t≤512*t by omega)).trans a.room)
  apply Nat.le_of_mul_le_mul_left _ a.pos
  apply bound.trans
  have h : r+1+g^2 ≤ 2*(t*(r+1+g^2/t)) := by
    have e := a.scaled
    have q := Nat.le_mul_of_pos_left (r+1+g^2/t) a.pos
    rw [two_mul]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans q) e
  apply (Nat.mul_le_mul_left _ h).trans
  unfold price
  exact le_of_eq (by ring)

local instance labelFinite {X : Type} [Fintype X] (x : X) (R : ℕ) : Fintype (Label x R) := by
  unfold Label
  infer_instance

/-- The same preparation, charged by the actual number of primes. -/
theorem warm (g : ℕ) (C : Code (limit r)) :
    ∃ D : Code (wide r), C.Within D (prep r g) ∧ Ready r g D ∧
      ∀ z : Tests r, D.diff z=C.diff z := by
  let x : Label C.x (Assembly.window r) := none
  let y : Label C.x (Assembly.window r) := some (⟨0,pos r⟩,⟨C.y,C.ne.symm⟩)
  have ne : x≠y := by simp [x,y]
  let n := Assembly.window r * strip (points r) (Assembly.cut r g)
  have large : Assembly.window r≤n := Nat.le_mul_of_pos_right _ (strip_pos _ _)
  let w := prepare C.x (Assembly.window r) n
  have inj := prepare_injective C.x large
  have same (j) : (w j).length=(w x).length :=
    (prepare_length C.x large j).trans (prepare_length C.x large x).symm
  have size := label_size C.x C.small
  refine ⟨C.advance size x y ne w inj same,
    C.advance_fee size x y ne w inj same ((prepare_length C.x large x).trans_le (strip_cost r g)),?_,?_⟩
  · intro z
    rw [base_value]
    have prep := preparation (C.read z) C.x (Nat.two_pow_pos r)
      (by rw [Fintype.card_fin]; exact le_rfl) (ambient_any r _) (Assembly.cut r g)
    exact prep.2.2.2.2
  intro z
  rw [Code.advance_diff]
  exact prepare_preserves (C.read z) C.x (ambient r) large

variable {I : Type} {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
  [∀ i, IsSimpleGroup (F i)]

theorem simple_round (g : ℕ) (C : State r) (nonab : ∀ i, Nonabelian (F i))
    (outer : ∀ i, SmallOuter (F i) (Assembly.cut r g))
    (mask : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (Assembly.window r) (Assembly.cut r g) u) :
    Achieve C (prep r g + walkFee r u) (AllModels F) := by
  obtain ⟨D,cost,ready,equal⟩ := warm g C
  obtain ⟨p,q,ne,same,b,kill⟩ := Stream.simple_pair (mask D.X D.small) D.ne nonab outer
  obtain ⟨w,inj,len,price,works⟩ := quotient_replacement (Assembly.window r) (inputLog r)
    (ambient r) _ (population r) (fun z => D.read z) D.x p q ne same
  have total := price.trans (walk_cost D.small b)
  have step (z : Tests r) :
      let A := D.diff z
      let B := differences (val (D.read z) ∘ w) 0
      Below A B ∧ AllModels F A B := by
    obtain ⟨sub,norm,h⟩ := works z (Finset.mem_univ _)
    exact ⟨.step .same sub norm,fun i =>
      of_simple (h _ (kill _ (ambient r) (D.read z) (ready z) i))⟩
  obtain ⟨E,time,h⟩ := accept_code D w inj len total (Q:=AllModels F) step
  refine ⟨E,cost.trans time,?_⟩
  intro z
  rw [← equal]
  exact h z

theorem simple_visit (a : Range r g t) (C : State r) (nonab : ∀ i, Nonabelian (F i))
    (outer : ∀ i, SmallOuter (F i) (Assembly.cut r g))
    (mask : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (Assembly.window r) (Assembly.cut r g) u)
    (le : u ≤ c*price r g t) :
    Achieve C ((950+c)*price r g t) (AllModels F) := by
  apply (simple_round g C nonab outer mask).weaken
  unfold walkFee
  have small := Nat.mul_le_mul_left 150 (round_price r g t)
  rw [Nat.add_mul 950]
  have := a.prep
  omega

end
end DFA.Revision
