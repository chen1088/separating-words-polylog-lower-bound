import SWP.S08OrbitComparisons.Branches.TrialsGate

/-! # A common exponent for the trial and its expanded length -/

namespace SWP.Trials
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.WordMerge (copies)
variable {a b c d e f h l m n p q r s t v K H M N Q : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {A : Action G d} {i : Fin d} {W : Fin c → PositiveWord b} {P V J Z : PositiveWord b}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Identity)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}
open SWP.ControlGate (Board Values)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N}
open TwoEnds (Served)
variable {Δ : Board O Q M}

def repeats (s v : Nat) := s+powerCost s v+s+1

theorem count_bound (big : 2 ≤ K) (span : H ≤ K^s) (v) :
    1 ≤ count K s v H ∧ count K s v H ≤ K^(repeats s v) :=
  Prepare.pay big span (Nat.le_refl _)

def wordPower (s v e : Nat) :=
  let run := 10+e
  let half := s+(run+e+1)+run+1
  1+repeats s v+half

theorem length (big : 2 ≤ K) (power : l ≤ K^10) (period : p+1 ≤ K^s)
    (a : P.length ≤ K^e) (b : V.length ≤ K^e) (ct : t ≤ K^(repeats s v)) :
    (trial P V l p t).length ≤ K^(wordPower s v e) := by
  have two : Gate.Bound K 1 2 := Gate.Bound.num big (Nat.le_refl _)
  have copies : Gate.Bound K (repeats s v) t := ⟨ct⟩
  have base : Gate.Bound K 10 l := ⟨power⟩
  have start : Gate.Bound K e P.length := ⟨a⟩
  have stop : Gate.Bound K e V.length := ⟨b⟩
  have points : Gate.Bound K s p := ⟨Nat.le_trans (Nat.le_succ _) period⟩
  have run := base.prod start
  have block := (points.prod (run.plus stop big)).plus run big
  rw [size]
  exact ((two.prod copies).prod block).le

theorem period_fit (big : 2 ≤ K) (period : p ≤ K^2) : p+1 ≤ K^3 := by
  have a : Gate.Bound K 2 p := ⟨period⟩
  have one : Gate.Bound K 0 1 := Gate.Bound.num big (Nat.le_refl _)
  exact (a.plus one big).le

/-! ## Independent choices in a cycle trial (8.10) -/

def Choices (Γ : Board O q N) (Δ : Board O Q M) (S : Fin b → Fin n)
    (U : Dictionary 2 b) (W : Fin c → PositiveWord b) (P V : PositiveWord b)
    (l p K s t : Nat) :=
  ∀ f, Listed Γ S W P V l p K s f →
    Flexible Γ Δ S U P V l p t f ∧ ∀ i, Pair Γ Δ S U P V l p t f (Δ.req i)

/-- The first choice does not depend on the right probe. The last B of the
    final unit suffices for that probe, even if the trial has just two units. -/
theorem choices (big : 2 ≤ K) (width : ClassWidth v) (period : p+1 ≤ K^s)
    (pl : 0 < l) (span : Γ.span ≤ K^s) (identity : Identity Γ.Z Γ.A Γ.req)
    (left : Served S U Γ.Z Γ.A Γ.req P true)
    (right : Served S U Δ.Z Δ.A Δ.req P false) (V : PositiveWord b) :
    ∃ t, 1 ≤ t ∧ t ≤ K^(repeats s v) ∧
      (∀ e, l ≤ K^10 → P.length ≤ K^e → V.length ≤ K^e →
        (trial P V l p t).length ≤ K^(wordPower s v e)) ∧
      Choices Γ Δ S U W P V l p K s t := by
  obtain ⟨pos,le⟩ := count_bound big span v
  refine ⟨_,pos,le,fun _ h a b => length big h period a b le,?_⟩
  intro f menu
  have w := realize menu big width period pl left identity
  exact ⟨mixed w pl pos,fun i => combine w (right i) pl pos⟩

/-- Use the two prepared families of 8.8 on the same return reference,
    allowing unrelated key systems and request counts at the two ends. -/
theorem from_tour {q₀ q₁ : Nat} {Γ₀ : Board O q q₀} {Δ₀ : Board O Q q₁}
    {a₀ a₁ a₂ : Nat} {rightReq : Fin M → Values O}
    (paired : TwoEnds.Paired Γ₀ Δ₀ S U W K a₀ a₁ a₂ J)
    (left : ∀ i, TwoEnds.Menu Γ₀ S W true K a₀ a₁ a₂ (req i))
    (right : ∀ i, TwoEnds.Menu Δ₀ S W false K a₀ a₁ a₂ (rightReq i))
    (identity : Identity Γ₀.Z Γ₀.A req)
    (big : 2 ≤ K) (width : ClassWidth v) (period : p+1 ≤ K^s)
    (pl : 0 < l) (span : H ≤ K^s) (Z V : PositiveWord b) :
    let P := TwoEnds.around J Z J
    ∃ t, 1 ≤ t ∧ t ≤ K^(repeats s v) ∧
      (∀ e, l ≤ K^10 → P.length ≤ K^e → V.length ≤ K^e →
        (trial P V l p t).length ≤ K^(wordPower s v e)) ∧
      Choices (ControlGate.context S Γ₀.Z Γ₀.A req P H)
        (ControlGate.context S Δ₀.Z Δ₀.A rightReq P H) S U W P V l p K s t :=
  choices (Γ:=ControlGate.context S Γ₀.Z Γ₀.A req (TwoEnds.around J Z J) H)
    (Δ:=ControlGate.context S Δ₀.Z Δ₀.A rightReq (TwoEnds.around J Z J) H)
    big width period pl span identity (return_left paired left Z) (return_right paired right Z) V

end SWP.Trials
