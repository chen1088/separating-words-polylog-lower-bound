import SWP.Foundations.Iteration
import SWP.S03GroupWords.Walk.PositiveWalk
import SWP.Foundations.Sampling

/-! `periods.tex`, lem:walk. A fixed time t has (a+1)^t equiprobable
index strings, including lazy steps. Multiply each weight by the number of
unused suffixes to bring every time to the same mass before mixing. -/

namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Number of unused suffixes in a common string of length N-1. -/
def timeScale (a : Nat) {N : Nat} (t : Fin N) : Nat := (a+1)^(N-1-t.val)

theorem equal_time_mass (a : Nat) {N : Nat} (t : Fin N) :
    timeScale a t * (a+1)^t.val = (a+1)^(N-1) := by
  have ht : t.val ≤ N-1 := Nat.le_sub_of_add_le t.isLt
  unfold timeScale
  rw [← Nat.pow_add, Nat.sub_add_cancel ht]

def averageDenominator (a N : Nat) := N * (a+1)^(N-1)

def averageInducedNum (G : FinGroup n) (S : Fin a → Fin n) (N : Nat) (g : Fin n) :=
  sumFin N (fun t => timeScale a t * inducedNum G S t g)

def averageWalkNum (G : FinGroup n) (S : Fin a → Fin n) (N : Nat) (g : Fin n) :=
  sumFin N (fun t => timeScale a t * walkNum G S t g)

theorem averageInduced_eq_walk (G : FinGroup n) (S : Fin a → Fin n)
    (N : Nat) : ∀ g, averageInducedNum G S N g = averageWalkNum G S N g := by
  intro g
  exact sumFin_congr fun t => congrArg (fun x => timeScale a t * x) (inducedNum_walkNum G S t g)

theorem sumFin_averageWalkNum (G : FinGroup n) (S : Fin a → Fin n) (N : Nat) :
    sumFin n (averageWalkNum G S N) = averageDenominator a N := by
  unfold averageWalkNum
  rw [SWP.PositiveWalk.sumFin_swap (F := fun g t => timeScale a t * walkNum G S t g)]
  refine Eq.trans (sumFin_congr (g := fun _ => (a+1)^(N-1)) ?_) (sumFin_const N _)
  intro t
  rw [sumFin_mul_const, sumFin_walkNum, equal_time_mass]

theorem sumFin_averageInducedNum (G : FinGroup n) (S : Fin a → Fin n) (N : Nat) :
    sumFin n (averageInducedNum G S N) = averageDenominator a N :=
  (sumFin_congr (averageInduced_eq_walk G S N)).trans (sumFin_averageWalkNum G S N)

private theorem scale_dist (c x y : Nat) : ndist (c*x) (c*y) = c * ndist x y := by
  unfold ndist
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]

/-- Convexity with the correct common denominator, not the sum of raw counts. -/
theorem average_tv_le (G : FinGroup n) (S : Fin a → Fin n) (N : Nat) (s : Fin n) :
    tvNum (translate G s (averageWalkNum G S N)) (averageWalkNum G S N) ≤
      sumFin N (fun t => timeScale a t * tvNum (translate G s (walkNum G S t)) (walkNum G S t)) := by
  let x := fun g (t : Fin N) => timeScale a t * translate G s (walkNum G S t) g
  let y := fun g (t : Fin N) => timeScale a t * walkNum G S t g
  have h := sumFin_mono (K := n) (f := fun g => ndist (sumFin N (x g)) (sumFin N (y g)))
    (g := fun g => sumFin N (fun t => ndist (x g t) (y g t)))
    (fun g => ndist_sum_le (x g) (y g))
  rw [SWP.PositiveWalk.sumFin_swap (F := fun g t => ndist (x g t) (y g t))] at h
  refine Nat.le_trans h (Nat.le_of_eq (sumFin_congr ?_))
  intro t
  unfold tvNum
  rw [← sumFin_mul_const]
  exact sumFin_congr fun g => scale_dist _ _ _

/-- Interface for a telescoped estimate. No per-time tolerance is needed. -/
theorem average_tolerates_of_sum (G : FinGroup n) (S : Fin a → Fin n) (N δNum δDen : Nat)
    (hsum : ∀ i : Fin a, sumFin N (fun t => timeScale a t *
      tvNum (translate G (S i) (walkNum G S t)) (walkNum G S t)) * δDen ≤
      2 * averageDenominator a N * δNum) :
    Tolerates G S (averageWalkNum G S N) δNum δDen := by
  intro i
  rw [sumFin_averageWalkNum]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (average_tv_le G S N (S i))) (hsum i)

/-- The induced realization of the averaged law has precisely the same
mass and tolerance as its walk presentation. -/
theorem averageInduced_tolerates (G : FinGroup n) (S : Fin a → Fin n)
    (N δNum δDen : Nat) (hT : Tolerates G S (averageWalkNum G S N) δNum δDen) :
    Tolerates G S (averageInducedNum G S N) δNum δDen := by
  let hp := averageInduced_eq_walk G S N
  intro i
  have ht : ∀ x, translate G (S i) (averageInducedNum G S N) x =
      translate G (S i) (averageWalkNum G S N) x :=
    fun x => hp (G.mul (G.inv (S i)) x)
  rw [tvNum_congr_left ht, tvNum_congr_right hp, sumFin_congr hp]
  exact hT i

theorem le_averageDenominator (a N : Nat) : N ≤ averageDenominator a N := by
  have h : N*1 ≤ N*(a+1)^(N-1) := Nat.mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos a))
  rw [Nat.mul_one] at h
  exact h

theorem averageDenominator_pos {a N : Nat} (hN : 1 ≤ N) : 1 ≤ averageDenominator a N :=
  Nat.le_trans hN (le_averageDenominator a N)

/-!
## Normalized positive-word variation estimates

The project deliberately keeps finite laws in integer weights.  Consequently
normalization is stated by the two equations proved below and by a
cross-multiplied approximation bound; no unproved division/library statement
is imported.
-/

/-- Cross-multiplied form of `cor:walk-uniform`.  Under tolerance `δNum/δDen`,
signed diameter `d` and positive total mass `D`, the law `μ` scaled by `n`
and the uniform weights `D/n` lie within `2*d*δNum/δDen` total variation.

The premise `hmass` establishes exactly the integer mass normalization.
The inequality contains no division and hence no hidden zero-denominator case. -/
theorem uniform_approximation_scaled (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen d D : Nat)
    (hT : Tolerates G S μ δNum δDen)
    (hDiam : SignedDiameterLe G S d)
    (hmass : sumFin n μ = D) (_hD : 0 < D) :
    tvNum (fun i => n * μ i) (fun _ => D) * δDen ≤
      2 * (n * D) * (δNum * d) := by
  have hn : 1 ≤ n :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le G.one.val) G.one.isLt)
  have h := uniform_bound G S μ δNum δDen d hT hDiam
  rw [hmass] at h
  calc
    tvNum (fun i => n * μ i) (fun _ => D) * δDen
        ≤ n * (2 * D * δNum * d) := h
    _ = 2 * (n * D) * (δNum * d) := by
      rw [Nat.mul_assoc (2 * D) δNum d]
      calc
        n * (2 * D * (δNum * d))
            = (n * (2 * D)) * (δNum * d) := (Nat.mul_assoc _ _ _).symm
        _ = ((n * 2) * D) * (δNum * d) := by rw [Nat.mul_assoc n 2 D]
        _ = (2 * (n * D)) * (δNum * d) := by
              rw [Nat.mul_comm n 2, Nat.mul_assoc 2 n D]

end SWP
