import SWP.S07OrbitRouting.Routing.OrbitDestination
import SWP.S07OrbitRouting.Routing.OrbitCycles

set_option linter.unusedVariables false

/-! # Matching one destination (7.37, full finite-orbit form)

`orbit-tags.tex`, Corollary 7.37 (`cor:orbit-destination`): on an active
`S` orbit, each candidate whose point order is prime to `p` has a power
`K^(p*j)`, with `1 ≤ j ≤ |O|`, matching the destination of `K` at a given
point.

The global return `M` supplied by the point-order criterion is any positive
period of the whole permutation.  Least cycle length divides such a return.
Thus coprimality to `M` implies coprimality to the cycle length of the chosen
point.  We invoke `OrbitDestination.cycle_destination_power` to recover the
modular inverse and obtain the exact destination, then use
`cycleLen ≤ |O|` to replace the individual bound by the cardinality of the
orbit.

No `propext`, choice, quotient, function extensionality or `simp` is used.
-/

namespace SWP.OrbitDestinationFull

open SWP SWP.Abelian SWP.Periods SWP.OrbitDestination

variable {k : Nat}

/-- An iterate means the same thing as `SWP.walk`. -/
theorem iter_as_walk {f : Fin k → Fin k} (u : Fin k) (j : Nat) :
    iter f j u = walk f u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iter_succ, ih]
      rfl

/-- Coprimality passes to every divisor of the global return. -/
theorem coprime_of_dvd_right {p M l : Nat}
    (h : Coprime p M) (hd : l ∣ M) : Coprime p l := by
  intro d hdp hdl
  exact h d hdp
    (by
      obtain ⟨q, hq⟩ := hd
      obtain ⟨c, hc⟩ := hdl
      refine ⟨c * q, ?_⟩
      calc
        M = l * q := hq
        _ = (d * c) * q := congrArg (fun t : Nat => t * q) hc
        _ = d * (c * q) := Nat.mul_assoc d c q)

/-- Least return times divide every return of the same point. -/
theorem cycle_dvd_of_return {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) {u : Fin k} {M : Nat}
    (h : walk f u M = u) : cycleLen f u ∣ M := by
  obtain ⟨q, hq⟩ := SWP.OrbitCycles.cycleLen_dvd_walk hf h
  exact ⟨q, hq⟩

/-- All global returns are divisible by each individual least cycle length. -/
theorem global_return_dvd_of_coprime {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) {M p : Nat}
    (hM : ∀ u : Fin k, walk f u M = u)
    (hco : Coprime p M) (u : Fin k) :
    Coprime p (cycleLen f u) :=
  coprime_of_dvd_right hco (cycle_dvd_of_return hf (hM u))

/-- Corollary 7.37: at every point of a finite orbit, a `p`-power has
exactly the same destination as the original candidate. -/
theorem active_S_destination {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (u : Fin k)
    {M p : Nat} (hp : 0 < p) (hM : 0 < M)
    (hReturn : ∀ a : Fin k, walk f a M = a)
    (hco : Coprime p M) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ k ∧ walk f u (p * j) = f u := by
  let l := cycleLen f u
  have hl : 0 < l := cycleLen_pos hf u
  have hcycle : iter f l u = u := by
    rw [iter_as_walk]
    exact cycleLen_fix hf u
  obtain ⟨j, hj, hjl, hdest⟩ := cycle_destination_power f u l p hp hl
    (global_return_dvd_of_coprime hf hReturn hco u) hcycle
  exact ⟨j, hj, Nat.le_trans hjl (cycleLen_le hf u), by
    rw [← iter_as_walk]
    exact hdest⟩

/-- A version with a witness of the global point order and its coprimality
included, as is available on an active `S` orbit. -/
theorem orbit_destination {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (p : Nat)
    (hp : 0 < p)
    (hpoint : ∃ M : Nat, 0 < M ∧ Coprime p M ∧
      ∀ a : Fin k, walk f a M = a) :
    ∀ u : Fin k, ∃ j : Nat, 1 ≤ j ∧ j ≤ k ∧
      walk f u (p * j) = f u := by
  obtain ⟨M, hM, hco, hReturn⟩ := hpoint
  intro u
  exact active_S_destination hf u hp hM hReturn hco

end SWP.OrbitDestinationFull
