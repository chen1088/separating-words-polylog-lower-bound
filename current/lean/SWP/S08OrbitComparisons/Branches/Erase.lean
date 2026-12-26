import SWP.S08OrbitComparisons.Branches.EraseSize

/-! # Erasing a left change at every selected orbit with fixed tail choices -/
namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Boundary (Stops)
open SWP.Transport (Universal)
variable {a b d e f h l m n q r t u K M N R : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {A : Action G d} {Θ : Type} {x : Fin d}
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Variant Balanced diff)
open SWP.LastTree (Top Response)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m}
open SWP.ControlGate (Board)
variable {Γ : Board O q N}
variable {B₀ : PositiveWord b}
variable {w₃ : PositiveWord 3}
variable {K₀ : PositiveWord b}
variable {fs : List (Component O Θ)}

/-- The common list of models and point probes is supplied before choosing
the length. Its layout is for all elements of the term, not just for Z. -/
theorem correct {a : Fin M → Dictionary b 3} {fs : List (Component O (Fin M))}
    (big : 2 ≤ K) (fit : w₃.length ≤ K^e) (univ : Universal K w₃) (st : Stops w₃)
    (span : Γ.span ≤ K^e) (len : K₀.length ≤ K^e)
    (short : ∀ θ, AltInvert.Small (a θ) (K^e))
    (balanced : ∀ θ, ExtraCalls.Balanced (a θ left) (a θ plain))
    (ends : Ends a B₀) (serve : TwoEnds.Served S U Γ.Z Γ.A Γ.req B₀ false)
    (inside : Inside Γ S a) (few : fs.length ≤ K^e)
    (listed : ∀ f ∈ fs, Piece Γ S a w₃ K₀ K e t f)
    (parts : ∀ θ x, Γ.top x → Partition O θ x fs (fun _ => true)) :
    ∃ R : Plan Γ S U (Fin M) w₃.length, ∃ u : Pattern w₃.length N,
      Situated R a st B₀ ∧ u.length = count K e t Γ.span ∧
      1 ≤ u.length ∧ u.length ≤ K^(pricePower e t) ∧
      ∀ θ,
        (segment (w₃:=w₃) R a K₀ u θ).length ≤ K^(wordPower e t) ∧
        ExtraCalls.Balanced (segment (w₃:=w₃) R a K₀ u θ)
          (reference (a θ) K₀ w₃ u.length) ∧
        (Variant U (a θ left) (a θ plain) →
          Variant U (segment (w₃:=w₃) R a K₀ u θ) (reference (a θ) K₀ w₃ u.length)) ∧
        Response Γ.Z Γ.A (Top Γ.Z Γ.A)
          (fun x => (O x).ψ (Z G S (a θ) K₀ w₃ u.length))
          (diff G S (R.fill θ u) (copies (expand (a θ) w₃) u.length)) ∧
        ∀ x, Γ.top x → (O x).ψ (evalPositive G S (segment (w₃:=w₃) R a K₀ u θ)) =
          (O x).ψ (evalPositive G S (reference (a θ) K₀ w₃ u.length)) := by
  obtain ⟨R,ok⟩ := make ends st serve
  have large : K^(e+totalPower e t)*Γ.span ≤ count K e t Γ.span :=
    Nat.le_add_left _ 1
  obtain ⟨u,l,valid⟩ := solve big fit univ ok inside few listed (cover parts) large
  obtain ⟨pos,le⟩ := count_bound big span t
  refine ⟨R,u,ok,l,by rw [l]; exact pos,by rw [l]; exact le,?_⟩
  intro θ
  refine ⟨size ok θ u (balanced θ) big fit (short θ) len span l,balance ok θ u (balanced θ) _,
    fun h => distinct ok θ u h _,?_⟩
  rw [l]
  exact (valid θ).2

end SWP.Erase
