import DFA.VisitCosts

/-!
# Natural and order-limited comparisons

Write b = 64(r+1) + ⌊g²/t⌋. All groups of log order at most b are
handled by the earlier finite-order comparison, independently of
the size of a conjugacy class. The alternating groups use the new
diameter estimate with the same global divisor t.
-/
namespace DFA.Revision
noncomputable section
open Classical Descent Phases Alt Bounds Assembly DiameterProof.Packing
variable {c r g t : ℕ}

def AltEstimate (c : ℕ) : Prop :=
  ∀ t ≥ 1, ∀ j, Stream.Diameters (2^j) (expense c t j)

theorem estimate (h : Verification.Coverage) (len : CoarseLength) : ∃ c, AltEstimate c := by
  obtain ⟨c,h⟩ := alternating (Cubic.kohl h) (Cubic.simple_degree h) len
  exact ⟨c,fun t p j n lo hi => h t p j n (by omega) hi⟩

lemma Range.cubic (a : Range r g t) :
    100000000*(g+4)^3/t ≤ 25000000000*price r g t := by
  have l := a.positive
  have u : (g+4)^3≤(5*g)^3 := Nat.pow_le_pow_left (by omega) _
  have s := Nat.mul_le_mul a.high a.scaled
  apply Nat.le_of_mul_le_mul_right _ a.pos
  apply (Nat.div_mul_le_self _ _).trans
  unfold price
  linarith only [u,s]

lemma expense_cost (c : ℕ) (a : Range r g t) :
    expense c t (g+4) ≤ (25000000000+6*c)*price r g t := by
  rw [expense,add_mul]
  apply Nat.add_le_add a.cubic
  have k : g+4≤6*(r+1) := by have := a.high; omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left c a.room) k).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (base_price _ _ _))
  exact le_of_eq (by ring)

def natUnit (c : ℕ) := 5000000000*33^2+1320*(25000000000+6*c)

lemma natural_price (c : ℕ) (a : Range r g t) :
    Stream.altCost (wide r) (expense c t (g+4)) ≤ natUnit c*price r g t := by
  rw [natUnit,add_mul,mul_assoc 1320,Stream.altCost]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (expense_cost c a))
  have k : wide r+1≤33*(r+1) := by unfold wide; omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k 2)).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_left _ (base_price _ _ _)

theorem natural (diam : AltEstimate c) (a : Range r g t) (C : State r) :
    Achieve C ((950+natUnit c)*price r g t) (fun A B => Descent.Natural A B g) := by
  have cap := a.high
  let k := 2^(g+4)
  have low : 10≤k := (by decide : 10≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have high : k≤2^wide r := Nat.pow_le_pow_right (by decide) (by unfold wide; omega)
  have enoughPoints (i : Degree k) : 10≤Fintype.card (Fin i.val.val) := by
    rw [Fintype.card_fin]; exact i.property
  letI simple (i : Degree k) : IsSimpleGroup (Stream.Natural k i) :=
    alt_simple ((by decide : 8≤10).trans (enoughPoints i))
  have nonab (i : Degree k) : Sampling.Nonabelian (Stream.Natural k i) :=
    alt_nonab ((by decide : 4≤10).trans (enoughPoints i))
  have outer (i : Degree k) : SmallOuter (Stream.Natural k i) (Assembly.cut r g) :=
    Recognition.natural_outer ((by decide : 9≤10).trans (enoughPoints i))
      (by have := fit r g; omega)
  have p : periodLog r≤wide r := by unfold periodLog wide; omega
  have masks : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X (Stream.Natural k) (window r) (Assembly.cut r g)
        (Stream.altCost (wide r) (expense c t (g+4))) :=
    fun _ _ letters => Stream.natural_mask (pos r) (Assembly.scale r) (fit r g) p letters low high (diam t a.pos (g+4))
  apply (simple_visit a C nonab outer masks (natural_price c a)).implies
  intro A B _ all d lo up
  have hd : d≤k := up.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact all ⟨⟨d,Nat.lt_succ_of_le hd⟩,lo⟩


def light (r g t : ℕ) := 64*(r+1)+g^2/t
def lightUnit := Uniform.maskFee*195

lemma light_price (r g t : ℕ) :
    Uniform.maskPrice (periodLog r) (light r g t) ≤ lightUnit*price r g t := by
  rw [Uniform.maskPrice,lightUnit,mul_assoc]
  apply Nat.mul_le_mul_left
  have b : light r g t+1≤65*(r+1+g^2/t) := by unfold light; have := Nat.zero_le (g^2/t); omega
  have w : periodLog r+1 ≤ 3*(r+1) := by unfold periodLog; omega
  apply (Nat.mul_le_mul w b).trans
  unfold price
  exact le_of_eq (by ring)

theorem small_order [Fact OrderList] (out : OuterBound)
    (a : Range r g t) (C : State r) :
    Achieve C ((950+lightUnit)*price r g t) (fun A B => Bounded A B (light r g t)) := by
  have cap := a.high
  have b : light r g t ≤ 68*(r+1)^2 := by
    unfold light
    nlinarith [Nat.pow_le_pow_left cap 2,Nat.div_le_self (g^2) t]
  have w : wide r ≤ light r g t := by unfold light wide; have := Nat.zero_le (g^2/t); omega
  have p : periodLog r≤wide r := by unfold periodLog wide; omega
  let I := Eligible r (light r g t)
  let F := fun i : I => Model i
  have outer (i : I) : SmallOuter (F i) (Assembly.cut r g) := by
    obtain ⟨O,_,_,size,π,h⟩ := out _ i.val.nonab _ i.val.size
    refine small_outer π (size.trans ?_) h
    unfold Assembly.cut light
    have := Nat.div_le_self (g^2) t
    omega
  have few : Uniform.FewOrders F (Uniform.orderBits (periodLog r)) := by
    obtain ⟨S,h,ok⟩ := (Fact.out : OrderList) r _ b
    exact ⟨S,h,fun i => ok _ i.val.nonab i.val.size i.property⟩
  have masks : ∀ X : Type, ∀ [Fintype X], Fintype.card X≤2^wide r →
      Stream.Comparison X F (window r) (Assembly.cut r g)
        (Uniform.maskPrice (periodLog r) (light r g t)) :=
    fun _ _ letters => Uniform.comparison (G:=F) (pos r) (Assembly.scale r) (fit r g) (p.trans w)
      (letters.trans (Nat.pow_le_pow_right (by decide) w))
      (fun i => i.val.size) (fun i => i.val.nonab) few
  apply (simple_visit (F:=F) a C (fun i => i.val.nonab) outer masks (light_price r g t)).implies
  exact fun _ _ _ h => captured h


end
end DFA.Revision
