import SWP.S02Identities.TableCounts
import SWP.S02Identities.LabelTransport

/-! # Pointwise table invariance -/

namespace SWP

open SWP.Sweep SWP.ConcreteSweep SWP.Width SWP.Sampling SWP.Probability

variable {Γ V : Type}

/-- Pointwise agreement of two tables transports arbitrary words. -/
theorem act_congr {t u : V → Γ → V} (h : ∀ x a, t x a = u x a) :
    ∀ (x : V) (w : List Γ), Act t x w = Act u x w
  | x, [] => rfl
  | x, a :: w => by
      change Act t (t x a) w = Act u (u x a) w
      rw [h x a]
      exact act_congr h (u x a) w

private theorem edge_congr {t u : V → Γ → V}
    (A : List (List Γ)) (h : ∀ x a, t x a = u x a) :
    ∀ x y, Edge t A x y → Edge u A x y := by
  intro x y he
  obtain ⟨w, hw, hact⟩ := he
  refine ⟨w, hw, ?_⟩
  rw [← act_congr h x w]
  exact hact

/-- One-step reachability, including the zero-length case, is invariant. -/
theorem one_congr {t u : V → Γ → V}
    (A : List (List Γ)) (h : ∀ x a, t x a = u x a) :
    ∀ x y, One (Edge t A) x y → One (Edge u A) x y := by
  intro x y ho
  cases ho with
  | inl he => exact Or.inl he
  | inr he => exact Or.inr (edge_congr A h x y he)

/-- Path transport for the current-stage edge relation. -/
theorem path_congr {t u : V → Γ → V}
    (A : List (List Γ)) (h : ∀ x a, t x a = u x a) :
    ∀ x y, Path (Edge t A) x y → Path (Edge u A) x y := by
  intro x y hp
  induction hp with
  | here => exact Path.here
  | @step a b p e ih => exact Path.step ih (edge_congr A h _ _ e)

/-- Two-point reachability is invariant pointwise, including degenerate cases. -/
theorem two_congr {t u : V → Γ → V}
    (A : List (List Γ)) (h : ∀ x a, t x a = u x a) :
    ∀ x z, Two (Edge t A) x z → Two (Edge u A) x z := by
  intro x z ht
  obtain ⟨y, h1, h2⟩ := ht
  exact ⟨y, one_congr A h x y h1, one_congr A h y z h2⟩

/-- Three-point reachability is invariant pointwise. -/
theorem three_congr {t u : V → Γ → V}
    (A : List (List Γ)) (h : ∀ x a, t x a = u x a) :
    ∀ x z, Three (Edge t A) x z → Three (Edge u A) x z := by
  intro x z ht
  obtain ⟨y, h1, h2⟩ := ht
  exact ⟨y, two_congr A h x y h1, one_congr A h y z h2⟩

/-- Transport a concrete cover while preserving its split and its H predicate
exactly.  No extensional equality of functions is asserted. -/
def tableCover_congr {V Γ : Type} [DecidableEq V]
    {t u : V → Γ → V} (h : ∀ x a, t x a = u x a)
    (st : Stage Γ) (sl : SweepList st) (N : Nat)
    (cov : TableCover u st sl N) :
    TableCover t st sl N where
  split := cov.split
  hsplit := cov.hsplit
  H := cov.H
  heavy := by
    intro s
    rw [act_congr h s (prefixOf sl.moves cov.split)]
    exact cov.heavy s
  cover := by
    intro s q z hs hq hzs hzq
    have hzu : Three (Edge u st.A) s z :=
      three_congr st.A h s z hzs
    have hzqu : Three (Edge u st.A) q z :=
      three_congr st.A h q z hzq
    obtain ⟨v, hv, hact⟩ := cov.cover s q z hs hq hzu hzqu
    refine ⟨v, hv, ?_⟩
    rw [act_congr h s v.flatten]
    exact hact

/-- The precise back property transports while keeping the same H predicate. -/
theorem back_congr {V Γ : Type} [DecidableEq V]
    {t u : V → Γ → V} (h : ∀ x a, t x a = u x a)
    (st : Stage Γ)
    (H : V → Prop)
    (back : ∀ x, H x → ∀ z, Two (Edge u st.A) x z →
      Path (Edge u st.A) z x) :
    ∀ x, H x → ∀ z, Two (Edge t st.A) x z →
      Path (Edge t st.A) z x := by
  intro x hx z hz
  apply path_congr st.A (fun x a => (h x a).symm)
  exact back x hx z (two_congr st.A h x z hz)

end SWP
