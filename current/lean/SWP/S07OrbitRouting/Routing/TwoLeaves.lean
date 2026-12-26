import SWP.S07OrbitRouting.Routing.TwoLeavesBoth

/-! # Passing the two leaf multiples to the simultaneous inverses -/
namespace SWP.TwoLeaves
open SWP.PositiveWalk SWP.Counting
open SWP.Earlier (Orbit Prior)
open SWP.ExtraCalls (Keys Parent Weights)
open SWP.Periods (Tree PeriodTree)
open SWP.Schedule (Step)
variable {a b d e h i n q r s t u C K L N : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {F D E : Fin r → Nat} {Z : Keys O q}
  {x y : Fin r} {A A₀ A₁ A₂ : Fin q → Prop} {tr₀ tr₁ : Tree}

variable {R₁ R₂ : Nat} {P Q₀ : Fin N → Nat} {f₁ f₂ d₁ d₂ : Fin q → Nat}
  {xs : List (PositiveWord b)}
open Earlier (Family Setup Plan Slot)
open Successive (Row)
open DyadicCalendar (ceilLog)
open AltInvert (Dictionary)
variable {W : Dictionary b a} {ss : List Slot} {rs : Fin N → List (Row b)}
  {bs : Fin N → Dictionary b b}

theorem all_orbits (one : Weights Z (fun x => (O x).label L) D f₁ d₁)
    (two : Weights Z F E f₂ d₂) (run : Simultaneous d₁ d₂ A P Q₀) :
    ∃ i, ∀ u, A u → ∀ x, Parent Z u x → D x ∣ P i ∧ E x ∣ Q₀ i := by
  obtain ⟨i,p⟩ := run
  refine ⟨i,?_⟩
  intro u h x parent
  rw [← one.parent parent,← two.parent parent]
  exact p u h

theorem simultaneous (data : Data Z S (ceilLog K) R₁ R₂ xs D E F f₁ f₂ d₁ d₂)
    (runs : Runs R₁ R₂ P Q₀) (idx : Indexed Z A₀)
    (t₁ : PeriodTree R₁ steps.length tr₀) (t₂ : PeriodTree R₂ steps.length tr₁)
    (p : Visit Z d₁ tr₀ A₀ A₁ d) (r : Visit Z d₂ tr₁ A₁ A₂ e)
    (fam : Family K h C s t W ss P Q₀ rs bs xs) (sch : Projective.Schreier)
    (cat : Earlier.Catalogue O) (ready : ∀ x, Setup K (O x)) (plan : Plan (ceilLog K) W S O 0 ss) :
    ∃ i, ∀ u, A₂ u → ∀ y, Parent Z u y → D y ∣ P i ∧ E y ∣ Q₀ i ∧
      ∀ x, Prior O x y → (O x).good S (bs i) := by
  obtain ⟨i,ok⟩ := all_orbits data.first data.second (run data runs idx t₁ t₂ p r)
  refine ⟨i,?_⟩
  intro u hu y parent
  obtain ⟨a,b⟩ := ok u hu y parent
  exact ⟨a,b,fam.earlier sch cat ready plan data.tags i y a b⟩

end SWP.TwoLeaves
