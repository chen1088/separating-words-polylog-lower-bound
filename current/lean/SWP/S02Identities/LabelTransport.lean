import SWP.S02Identities.StoppedPaths

/-!
# Finite label transport and the precise two-step back predicate
-/

namespace SWP.ConcreteSweep

open SWP.Width SWP.Sweep SWP.Probability

variable {Γ V : Type}

/-- The current-alphabet words represented by a finite list of labels. -/
def expandLabels {Γ K : Type} (lab : K → List Γ) : List K → List Γ
  | [] => []
  | a :: w => lab a ++ expandLabels lab w

private theorem stepWord_append {N K : Nat}
    (step : Fin N → Fin K → Fin N) :
    ∀ (u v : List (Fin K)) (x : Fin N),
      stepWord step x (u ++ v) = stepWord step (stepWord step x u) v
  | [], _v, _x => rfl
  | a :: u, v, x => stepWord_append step u v (step x a)

private theorem expand_eval {N K : Nat}
    (t : V → Γ → V) (lab : Fin K → List Γ)
    (label : V → Fin N) (step : Fin N → Fin K → Fin N)
    (hstep : ∀ x a, label (Act t x (lab a)) = step (label x) a) :
    ∀ (w : List (Fin K)) (x : V),
      label (Act t x (expandLabels lab w)) = stepWord step (label x) w
  | [], x => rfl
  | a :: w, x => by
      unfold expandLabels
      rw [Act_append]
      have ih := expand_eval t lab label step hstep w (Act t x (lab a))
      rw [ih, hstep]
      rfl

private theorem one_labelled {N K : Nat}
    (t : V → Γ → V) (st : Stage Γ) (lab : Fin K → List Γ)
    (label : V → Fin N) (step : Fin N → Fin K → Fin N)
    (hlab : ∀ w, w ∈ st.A → ∃ a, lab a = w)
    (hstep : ∀ x a, label (Act t x (lab a)) = step (label x) a) :
    ∀ x z, One (Edge t st.A) x z →
      ∃ w : List (Fin K), w.length ≤ 1 ∧ stepWord step (label x) w = label z ∧
        ∀ a, a ∈ w → lab a ∈ st.A := by
  intro x z h
  cases h with
  | inl he =>
      refine ⟨[], Nat.zero_le 1, ?_, ?_⟩
      · rw [he]
        rfl
      · intro a ha
        cases ha
  | inr he =>
      obtain ⟨w, hw, rfl⟩ := he
      obtain ⟨a, ha⟩ := hlab w hw
      refine ⟨[a], Nat.le_refl 1, ?_, ?_⟩
      · have hs := hstep x a
        rw [ha] at hs
        exact hs.symm
      · intro b hb
        cases hb with
        | head => rw [ha]; exact hw
        | tail _ h => cases h

private theorem two_labelled {N K : Nat}
    (t : V → Γ → V) (st : Stage Γ) (lab : Fin K → List Γ)
    (label : V → Fin N) (step : Fin N → Fin K → Fin N)
    (hlab : ∀ w, w ∈ st.A → ∃ a, lab a = w)
    (hstep : ∀ x a, label (Act t x (lab a)) = step (label x) a) :
    ∀ x z, Two (Edge t st.A) x z →
      ∃ w : List (Fin K), w.length ≤ 2 ∧ stepWord step (label x) w = label z ∧
        ∀ a, a ∈ w → lab a ∈ st.A := by
  intro x z h
  obtain ⟨y, hxy, hyz⟩ := h
  obtain ⟨u, hulen, hue, hua⟩ := one_labelled t st lab label step
    hlab hstep x y hxy
  obtain ⟨v, hvlen, hve, hva⟩ := one_labelled t st lab label step
    hlab hstep y z hyz
  refine ⟨u ++ v, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hulen hvlen
  · calc
      stepWord step (label x) (u ++ v) =
          stepWord step (stepWord step (label x) u) v :=
        stepWord_append step u v (label x)
      _ = stepWord step (label y) v := by rw [hue]
      _ = label z := hve
  · intro a ha
    cases mem_append_cases ha with
    | inl h => exact hua a h
    | inr h => exact hva a h

private theorem expandLabels_path {K : Nat}
    (t : V → Γ → V) (A : List (List Γ)) (lab : Fin K → List Γ) :
    ∀ (v : List (Fin K)) (x : V), (∀ a, a ∈ v → lab a ∈ A) →
      Path (Edge t A) x (Act t x (expandLabels lab v))
  | [], x, _ => by
      change Path (Edge t A) x x
      exact Path.here
  | a :: v, x, hmem => by
      have hfirst : Path (Edge t A) x (Act t x (lab a)) :=
        Path.step Path.here ⟨lab a, hmem a (List.Mem.head _), rfl⟩
      have hrest := expandLabels_path t A lab v (Act t x (lab a))
        (fun b hb => hmem b (List.Mem.tail _ hb))
      change Path (Edge t A) x (Act t x (lab a ++ expandLabels lab v))
      rw [Act_append]
      exact hfirst.trans hrest

/-- The precise current-stage `back` conclusion, obtained from the actual
finite-horizon heavy return condition and the two-step predicate.  Finite
labels cover every current stage word, and their evaluation agrees with `step`
letter by letter; no reachability probability is assumed. -/
theorem back_of_heavy {N K : Nat}
    (t : V → Γ → V) (st : Stage Γ) (lab : Fin K → List Γ)
    (label : V → Fin N) (step : Fin N → Fin K → Fin N)
    (hlab : ∀ w, w ∈ st.A → ∃ a, lab a = w)
    (hlabmem : ∀ a, lab a ∈ st.A)
    (hstep : ∀ x a, label (Act t x (lab a)) = step (label x) a)
    (faithful : ∀ x y, label x = label y → x = y)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h : Nat) (x z : V)
    (ht : denom (stopDenominator N K) K h ≤
      8 * (N * N) * G (stopDenominator N K) step h (label x) (label x))
    (hz : Two (Edge t st.A) x z) :
    Path (Edge t st.A) z x := by
  obtain ⟨w, hwlen, hwend, hwmem⟩ := two_labelled t st lab label step
    hlab hstep x z hz
  have hw3 : w.length ≤ 3 := Nat.le_trans hwlen (by decide : 2 ≤ 3)
  have hpositive : 0 < G (stopDenominator N K) step h (label z) (label x) := by
    have hp := return_pos_of_three_word step hN hK h (label x) w hw3 ht
    rw [hwend] at hp
    exact hp
  obtain ⟨v, hvlen, hvend⟩ := word_of_positive_G (D := stopDenominator N K)
    step h (label z) (label x) hpositive
  have hev : Act t z (expandLabels lab v) = x := by
    have he := expand_eval t lab label step hstep v z
    rw [hvend] at he
    exact faithful _ _ he
  have hp := expandLabels_path t st.A lab v z
    (fun a _ => hlabmem a)
  rw [hev] at hp
  exact hp

end SWP.ConcreteSweep
