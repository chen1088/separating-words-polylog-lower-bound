import SWP.Foundations.Mathlib.Algebra
import SWP.S02Identities.ProbabilityCore
import SWP.Foundations.WeightedCover

/-! # Weight transfer between heavy states at distance at most three -/

namespace SWP.Probability

/-- The stopping-denominator parameter used for nearby-heavy transfer. -/
def stopDenominator (N K : Nat) : Nat := 32768 * N ^ 4 * K ^ 3

private theorem stopDenominator_pos {N K : Nat} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    0 < stopDenominator N K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hN)) (Nat.pow_pos hK)

/-- The gap after at most three steps is controlled by the cubic case. -/
private theorem cubic_gap (c e : Nat) (pos : 1 ≤ c) (short : e ≤ 2) :
    (c+1)^(e+1) - c^(e+1) ≤ 7*c^e := by
  have sq : c ≤ c^2 := by simpa [Nat.pow_two] using Nat.le_mul_of_pos_right c pos
  have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> ring_nf <;> omega

private theorem budget {N K : Nat} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    512 * N^4 * 7 * K^3 ≤ stopDenominator N K - 1 := by
  have pos : 0 < N^4 * K^3 := Nat.mul_pos (Nat.pow_pos hN) (Nat.pow_pos hK)
  rw [show 512 * N^4 * 7 * K^3 = 3584 * (N^4 * K^3) by ring, stopDenominator, Nat.mul_assoc]
  omega

private theorem gap_bound {N K : Nat} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    ∀ (r : Nat), r ≤ 3 →
      512 * N ^ 4 *
          ((stopDenominator N K * K) ^ r - ((stopDenominator N K - 1) * K) ^ r) ≤
        (stopDenominator N K - 1) ^ r := by
  intro r hr
  cases r with
  | zero => simp
  | succ e =>
    let c := stopDenominator N K - 1
    have hc : 1 ≤ c := le_trans (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hN)) (by decide))
      (Nat.pow_pos hK)) (budget hN hK)
    have eq : stopDenominator N K = c+1 := (Nat.sub_add_cancel (stopDenominator_pos hN hK)).symm
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.sub_mul]
    have gap : (stopDenominator N K)^(e+1) - c^(e+1) ≤ 7*c^e := by
      rw [eq]
      exact cubic_gap c e hc (Nat.le_of_succ_le_succ hr)
    calc
      _ ≤ 512*N^4 * (7*c^e * K^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul gap (Nat.pow_le_pow_right hK hr))
      _ = c^e * (512*N^4*7*K^3) := by ring
      _ ≤ c^e * c := Nat.mul_le_mul_left _ (budget hN hK)
      _ = _ := (Nat.pow_succ _ _).symm

/-- Explicit three-move return-deficit estimate for `lem:common-list`. -/
theorem three_move_deficit {N K : Nat}
    (step : Fin N → Fin K → Fin N) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : Nat) (t : Fin N) (w : List (Fin K)) (hw : w.length ≤ 3) :
    512 * N ^ 4 *
        (G (stopDenominator N K) step h t t -
          G (stopDenominator N K) step h (stepWord step t w) t) ≤
      denom (stopDenominator N K) K h := by
  have hc : 0 < stopDenominator N K - 1 := le_trans (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hN)) (by decide))
    (Nat.pow_pos hK)) (budget hN hK)
  have drop := (Nat.le_add_left _ _).trans
    (deficit_general step (stopDenominator_pos hN hK) hK h t w)
  have bound := Nat.mul_le_mul_left (512*N^4) drop
  rw [Nat.mul_left_comm, ← Nat.mul_assoc (512*N^4)] at bound
  exact Nat.le_of_mul_le_mul_left
    (bound.trans (Nat.mul_le_mul_right _ (gap_bound hN hK _ hw))) (Nat.pow_pos hc)

/-- Write A for the reciprocal heavy threshold. Each of the two deficit
bounds has multiplier 8 A². The first bounds the mass of walks missing s.
The second controls the loss of return weight at t. -/
private theorem transfer_budget {A H P Q S T U V X : Nat}
    (ha : 0 < A) (hp : 0 < P) (hh : H ≤ P)
    (hs : Q ≤ A*S) (ht : Q ≤ A*T)
    (es : 8*A*A*(S-U) ≤ Q) (et : 8*A*A*(T-V) ≤ Q)
    (meet : U*P ≤ S*H) (move : P*V ≤ H*X + (P-H)*Q) :
    Q ≤ 2*A*X := by
  let C := 8*A*A
  have miss : (P-H)*S ≤ P*(S-U) := by
    rw [Nat.mul_comm U, Nat.mul_comm S] at meet
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  have err : C*((P-H)*Q) ≤ A*(P*Q) := by
    calc
      _ ≤ C*((P-H)*(A*S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
      _ = C*(A*((P-H)*S)) := by ring
      _ ≤ C*(A*(P*(S-U))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ miss)
      _ = A*(P*(C*(S-U))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ es)
  have loss : P*(T-X) ≤ P*(T-V) + (P-H)*Q := by
    have hx := Nat.mul_le_mul_right X hh
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have short : C * (T-X) ≤ 2*A*Q := by
    refine Nat.le_of_mul_le_mul_left ?_ hp
    rw [Nat.mul_left_comm P C]
    calc
      _ ≤ C*(P*(T-V) + (P-H)*Q) := Nat.mul_le_mul_left _ loss
      _ = P*(C*(T-V)) + C*((P-H)*Q) := by ring
      _ ≤ P*Q + A*(P*Q) := Nat.add_le_add (Nat.mul_le_mul_left _ et) err
      _ ≤ A*(P*Q) + A*(P*Q) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha) _
      _ = _ := by ring
  have scaled : 4 * (A*(T-X)) ≤ Q := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by decide : 0 < 2) ha)
    rw [show 2*A*(4*(A*(T-X))) = C*(T-X) by unfold C; ring]
    exact short
  rw [Nat.mul_sub] at scaled
  rw [Nat.mul_assoc]
  omega

/-- The explicit finite-horizon nearby-heavy transfer bound.  The two lists
are actual current-alphabet words of length at most three, and their common
endpoint is `z`; no reachability probability is assumed. -/
theorem nearby_transfer {N K : Nat}
    (step : Fin N → Fin K → Fin N) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : Nat) (s t z : Fin N)
    (hs : denom (stopDenominator N K) K h ≤
      8 * (N * N) * G (stopDenominator N K) step h s s)
    (ht : denom (stopDenominator N K) K h ≤
      8 * (N * N) * G (stopDenominator N K) step h t t)
    (ws wt : List (Fin K))
    (hws : ws.length ≤ 3) (hwt : wt.length ≤ 3)
    (hzs : stepWord step s ws = z) (hzt : stepWord step t wt = z) :
    denom (stopDenominator N K) K h ≤
      16 * (N * N) * G (stopDenominator N K) step h s t := by
  let A := 8 * (N * N)
  have hD := stopDenominator_pos hN hK
  have es := three_move_deficit step hN hK h s ws hws
  have et := three_move_deficit step hN hK h t wt hwt
  have eq : 512 * N^4 = 8*A*A := by unfold A; ring
  rw [hzs, eq] at es
  rw [hzt, eq] at et
  rw [show 16 * (N*N) = 2*A by unfold A; ring]
  exact transfer_budget (Nat.mul_pos (by decide) (Nat.mul_pos hN hN))
    (Nat.pow_pos (Nat.mul_pos hD hK)) (hitWeight_le_pow step hD h z s)
    hs ht es et (G_mul_pow_le step hD h z s) (G_transfer_le step hD hK h z s t)

theorem return_pos_of_three_word {N K : Nat}
    (step : Fin N → Fin K → Fin N) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : Nat) (t : Fin N) (w : List (Fin K)) (hw : w.length ≤ 3)
    (ht : denom (stopDenominator N K) K h ≤
      8 * (N * N) * G (stopDenominator N K) step h t t) :
    0 < G (stopDenominator N K) step h (stepWord step t w) t := by
  have den := denom_pos (r:=h) (stopDenominator_pos hN hK) hK
  have pos : 0 < G (stopDenominator N K) step h t t :=
    Nat.pos_of_mul_pos_left (den.trans_le ht)
  have coeff : 8*(N*N) < 512*N^4 := by
    have le := Nat.pow_le_pow_right hN (by decide : 2 ≤ 4)
    rw [Nat.pow_two] at le
    exact (Nat.mul_le_mul_left 8 le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hN))
  apply Nat.pos_of_ne_zero
  intro hz
  have drop := three_move_deficit step hN hK h t w hw
  rw [hz, Nat.sub_zero] at drop
  exact (Nat.not_lt_of_ge (drop.trans ht)) (Nat.mul_lt_mul_of_pos_right coeff pos)

/-!
## Concrete paths from positive finite stopping weights

The induction on `G` does not use a reachability hypothesis.  A positive time
zero weight gives equality, hence the empty word; a positive continuation sum
gives some letter with positive child weight.
-/

private theorem eq_zero_of_nonpositive : ∀ (n : Nat), (¬ 0 < n) → n = 0
  | 0, _ => rfl
  | n + 1, h => False.elim (h (Nat.zero_lt_succ n))

private theorem positive_sumFin_witness : ∀ {K : Nat} (f : Fin K → Nat),
    0 < sumFin K f → ∃ a, 0 < f a
  | 0, f, hpos => by
      change 0 < 0 at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
  | K + 1, f, hpos => by
      rw [sumFin_succ K] at hpos
      by_cases hlast : 0 < f (Fin.last K)
      · exact ⟨Fin.last K, hlast⟩
      · by_cases htail : 0 < sumFin K (fun i => f i.castSucc)
        · obtain ⟨a, ha⟩ := positive_sumFin_witness (fun i : Fin K => f i.castSucc) htail
          exact ⟨a.castSucc, ha⟩
        · have hzero : sumFin K (fun i => f i.castSucc) = 0 :=
            eq_zero_of_nonpositive _ htail
          rw [hzero, Nat.zero_add] at hpos
          exact False.elim (hlast hpos)

/-- A positive stopped-walk weight is witnessed by a concrete current-alphabet
word of length at most `h+1`; in particular the length is allowed to be zero. -/
theorem word_of_positive_G {N K D : Nat}
    (step : Fin N → Fin K → Fin N) :
    ∀ (h : Nat) (s t : Fin N), 0 < G D step h s t →
      ∃ w : List (Fin K), w.length ≤ h + 1 ∧ stepWord step s w = t
  | 0, s, t, hpos => by
      by_cases hst : s = t
      · refine ⟨[], Nat.zero_le 1, ?_⟩
        exact hst
      · change 0 < (if s = t then 1 else 0) at hpos
        rw [ite_eq_right hst] at hpos
        exact False.elim (Nat.lt_irrefl 0 hpos)
  | h + 1, s, t, hpos => by
      let S : Nat := sumFin K (fun a => G D step h (step s a) t)
      change 0 < (if s = t then D ^ (h + 1) * K ^ (h + 1) else 0) +
        (D - 1) * S at hpos
      by_cases hsum : 0 < S
      · obtain ⟨a, ha⟩ := positive_sumFin_witness (fun a => G D step h (step s a) t)
          (show 0 < S from hsum)
        obtain ⟨w, hwlen, hwend⟩ := word_of_positive_G step h (step s a) t ha
        refine ⟨a :: w, ?_, ?_⟩
        · change w.length + 1 ≤ h + 1 + 1
          exact Nat.add_le_add_right hwlen 1
        · change stepWord step (step s a) w = t
          exact hwend
      · have hzero : S = 0 := eq_zero_of_nonpositive S hsum
        rw [hzero, Nat.mul_zero, Nat.add_zero] at hpos
        by_cases hst : s = t
        · refine ⟨[], Nat.zero_le (h + 1 + 1), hst⟩
        · rw [ite_eq_right hst] at hpos
          exact False.elim (Nat.lt_irrefl 0 hpos)

/-!
## Exact overflow weights and polynomial-horizon truncation

The finite horizon `h` permits `h+1` stopping opportunities.  Consequently the
exact overflow numerator uses exponent `h+1`, not `h`.  At horizon `D*k`, the
block estimate with exponent `D*k` controls exactly one additional factor
`D-1 ≤ D`.  All bounds below are cross-multiplied natural-number inequalities.
-/

/-- Exact total numerator of the overflow event at horizon `h`. -/
theorem overflow_weight {N K D : Nat} (step : Fin N → Fin K → Fin N) :
    ∀ (h : Nat) (s : Fin N),
      overflow D step h s = (D - 1) ^ (h + 1) * K ^ h
  | 0, s => by
      change D - 1 = (D - 1) ^ (0 + 1) * K ^ 0
      rw [Nat.pow_succ (D - 1) 0, Nat.pow_zero, Nat.one_mul,
        Nat.pow_zero, Nat.mul_one]
  | h + 1, s => by
      change (D - 1) * sumFin K (fun a => overflow D step h (step s a)) =
        (D - 1) ^ (h + 1 + 1) * K ^ (h + 1)
      have hp : ∀ a : Fin K, overflow D step h (step s a) =
          (D - 1) ^ (h + 1) * K ^ h :=
        fun a => overflow_weight step h (step s a)
      rw [sumFin_congr hp, sumFin_const]
      rw [Nat.pow_succ (D - 1) (h + 1), Nat.pow_succ K h]
      calc
        (D - 1) * (K * ((D - 1) ^ (h + 1) * K ^ h)) =
            (D - 1) * ((D - 1) ^ (h + 1) * (K * K ^ h)) := by
          rw [Nat.mul_left_comm K ((D - 1) ^ (h + 1)) (K ^ h)]
        _ = (D - 1) ^ (h + 1) * ((D - 1) * (K * K ^ h)) :=
          Nat.mul_left_comm (D - 1) ((D - 1) ^ (h + 1)) (K * K ^ h)
        _ = ((D - 1) ^ (h + 1) * (D - 1)) * (K * K ^ h) :=
          (Nat.mul_assoc ((D - 1) ^ (h + 1)) (D - 1) (K * K ^ h)).symm
        _ = ((D - 1) ^ (h + 1) * (D - 1)) * (K ^ h * K) := by
          rw [Nat.mul_comm K (K ^ h)]

/-- Cross-multiplied overflow bound at the exact horizon `D*k`.
The hypotheses `M ≤ D` and `D ≤ 2^k` give a failure probability at most `1/M`
for every start state. -/
theorem overflow_cross_mul {N K : Nat} (step : Fin N → Fin K → Fin N)
    (D k M : Nat) (hD : 2 ≤ D) (hMD : M ≤ D) (hDpow : D ≤ 2 ^ k) (s : Fin N) :
    M * overflow D step (D * k) s ≤ denom D K (D * k) := by
  have hbase : D * (D - 1) ^ (D * k) ≤ D ^ (D * k) :=
    SWP.Sampling.mul_pred_pow_le_of_le_pow D k D hD hDpow
  have hsmall : M * (D - 1) ^ (D * k) ≤ D ^ (D * k) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hMD) hbase
  have hcross : M * (D - 1) ^ (D * k + 1) ≤ D ^ (D * k + 1) := by
    have hpred : M * ((D - 1) ^ (D * k) * (D - 1)) ≤
        M * ((D - 1) ^ (D * k) * D) :=
      Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ (Nat.sub_le D 1))
    calc
      M * (D - 1) ^ (D * k + 1) = M * ((D - 1) ^ (D * k) * (D - 1)) := by
        rw [Nat.pow_succ]
      _ ≤ M * ((D - 1) ^ (D * k) * D) := hpred
      _ = (M * (D - 1) ^ (D * k)) * D :=
        (Nat.mul_assoc M ((D - 1) ^ (D * k)) D).symm
      _ ≤ D ^ (D * k) * D := Nat.mul_le_mul_right D hsmall
      _ = D ^ (D * k + 1) := (Nat.pow_succ D (D * k)).symm
  rw [overflow_weight]
  unfold denom
  calc
    M * ((D - 1) ^ (D * k + 1) * K ^ (D * k)) =
        (M * (D - 1) ^ (D * k + 1)) * K ^ (D * k) :=
      (Nat.mul_assoc M ((D - 1) ^ (D * k + 1)) (K ^ (D * k))).symm
    _ ≤ D ^ (D * k + 1) * K ^ (D * k) := Nat.mul_le_mul_right _ hcross

/-- Every natural `D` is at most `2^D`. -/
private theorem le_two_pow_self : ∀ D : Nat, D ≤ 2 ^ D
  | 0 => Nat.zero_le _
  | d + 1 => by
      have hone : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      calc
        d + 1 ≤ 2 ^ d + 1 := Nat.add_le_add_right (le_two_pow_self d) 1
        _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add_left hone (2 ^ d)
        _ = 2 * 2 ^ d := (Nat.two_mul (2 ^ d)).symm
        _ = 2 ^ d * 2 := Nat.mul_comm _ _
        _ = 2 ^ (d + 1) := (Nat.pow_succ 2 d).symm

/-- The explicit polynomial-depth case `k=D`, hence horizon `D*D`.
No logarithm or rounding operation is needed. -/
theorem overflow_polynomial_horizon {N K : Nat}
    (step : Fin N → Fin K → Fin N) (D M : Nat)
    (hD : 2 ≤ D) (hMD : M ≤ D) (s : Fin N) :
    M * overflow D step (D * D) s ≤ denom D K (D * D) :=
  overflow_cross_mul step D D M hD hMD (le_two_pow_self D) s

end SWP.Probability
