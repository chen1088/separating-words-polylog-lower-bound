import DFA.CentralLift

/-!
# Diameter from small changes

An abelian step and a simple step constitute a round. Their
costs multiply. The number of rounds is controlled by the order
of one coordinate, while the cost of one round uses the order
of the whole subgroup. We keep these two quantities separate.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Sampling DiameterProof Descent Bounds

variable {G H I : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  {S : Set H} {p : I → H →* G} {r D E c k L z b : ℕ}

def roundCost (r D E : ℕ) := abPrice r E (r+1)*halfPrice r D

theorem rounds [Fintype I] (small : Small S p D)
    (ord : ∀ s∈S, ∀ x : H, orderOf ⁅s,x⁆≤E)
    (cap : Fintype.card H≤2^r) (wide : Diameter (commutatorSet H) (r+1)) (t : ℕ) :
    Covers S (stage H t) (roundCost r D E ^ t) := by
  induction t with
  | zero => rw [pow_zero,stage]; exact Covers.top S
  | succ t ih =>
    rw [stage,pow_succ,roundCost,← mul_assoc]
    exact simple_step cap small (abelian_step small.gen cap wide ord ih)

theorem diameter [Fintype I] (length : CoarseLength) (out : Assembly.OuterBound)
    (sol : SolubleParts G L) (small : Small S p D)
    (ord : ∀ s∈S, ∀ x : H, orderOf ⁅s,x⁆≤E)
    (cap : Fintype.card H≤2^r) (wide : Diameter (commutatorSet H) (r+1))
    (coord : Fintype.card G≤2^L) :
    Diameter S (roundCost r D E ^ (645*gain L^2)) := by
  obtain ⟨l,b,h⟩ := rounds small ord cap wide (645*gain L^2)
  intro x
  obtain ⟨y,hy,m⟩ := h x
  have eq := inv_mul_eq_one.mp
    (small.joint _ (fun i => image length out sol (p i) coord _ m))
  rw [← eq]
  exact hy.weaken (by omega)

def rate (b : ℕ) := 16*b+512

lemma single_round (u : Upper z b r) (v : Upper z b D) (w : Upper z b E) :
    Upper z (rate b) (roundCost r D E) := by
  have a := ((Upper.const 1).add (u.plus.times 8)).add ((u.times 8).mul w)
  have d := ((((v.pow 2).times 128).mul u.plus).mul (Upper.const 2)).mul (v.times 2).plus
  have h := (Upper.const 1).add ((upper_product u d).times 8)
  exact (a.mul h).mono (by unfold rate; omega)

def totalRate (b f : ℕ) := rate b*(645*(f+2)^2)

lemma price {f : ℕ} (u : Upper z b r) (v : Upper z b D) (w : Upper z b E)
    (size : L+1≤f*(z+1)^2) :
    roundCost r D E ^ (645*gain L^2) ≤ 2^(totalRate b f*(z+1)*gain z^2) := by
  have h := (single_round u v w).out
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 645 (Nat.pow_le_pow_left (gain_up size) 2))).trans ?_
  unfold totalRate
  exact le_of_eq (by ring)

end
end DFA.Revision.Series
