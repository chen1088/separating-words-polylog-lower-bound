import SWP.S08OrbitComparisons.Branches.TailReadOrbit

/-! # One right request supplies every virtual boundary for every left choice -/

namespace SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Affine (gp)
open SWP.Boundary (Stops)
open SWP.Transport (Universal)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h l m n p q r s t u v C K M N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {Θ : Type} {i j : Int}
  {x y : Fin d} {P V Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m}
open SWP.ControlGate (Board Place)
variable {Γ : Board O q N}
variable {letters : Θ → Dictionary b c} {B₀ : PositiveWord b} {s₀ : Stops w}
variable {R₁ : Plan Γ S U Θ w.length} {place : Place O T}
variable {Ξ : Θ × Fin r → OrbitData c d T Y}

def Source (Γ : Board O q N) (S : Fin b → Fin n) (letters : Θ → Dictionary b c)
    (place : Place O T) (Ξ : Θ × Fin r → OrbitData c d T Y) :=
  ∀ (j : Fin d) (z : Fin a), ∃ f, ControlGate.Supplied Γ f ∧
    ∀ θ x, Γ.top x → Linked (Ξ (θ,x)) O S (letters θ) x place j z f

def Readings (w : PositiveWord c) (R : Plan Γ S U Θ w.length)
    (place : Place O T) (Ξ : Θ × Fin r → OrbitData c d T Y) :=
  ∀ i u, TwoEnds.Prefix u w → ∀ j z,
    ∃ v, R.Written 1 v ∧ ∀ θ, ControlGate.Confined Γ place (v θ)
      (fun x => (atFrame (Ξ (θ,x)) w i u).read T Y j z)

theorem readings (a : Situated R₁ letters s₀ B₀) (h : Source Γ S letters place Ξ)
    (ne : w ≠ []) : Readings w R₁ place Ξ := by
  intro i u pre j z
  obtain ⟨f,hf,e⟩ := h j z
  refine ⟨_,present a hf ne pre i,?_⟩
  intro θ x hx y
  exact (e θ x hx).read w i y

/-! ## Actual trial symbols with a common right half -/

def left : Fin 3 := ⟨0,by decide⟩
def plain : Fin 3 := ⟨1,by decide⟩
def jump : Fin 3 := ⟨2,by decide⟩

def alphabet (A : Θ → PositiveWord b) (B₀ V : PositiveWord b) (p : Nat) (θ : Θ)
    (i : Fin 3) : PositiveWord b :=
  (if i = left then A θ else if i = plain then B₀ else copies V p ++ B₀) ++ B₀

theorem common (A : Θ → PositiveWord b) (B₀ V : PositiveWord b) (p) :
    Ends (alphabet A B₀ V p) B₀ := fun _ _ => ⟨_,rfl⟩

theorem shift (A : Θ → PositiveWord b) (B₀ V : PositiveWord b) (p) (θ) :
    alphabet A B₀ V p θ jump = copies V p ++ alphabet A B₀ V p θ plain :=
  Transport.assoc _ _ _

theorem power_edge (A : Θ → PositiveWord b) (B₀ V : PositiveWord b) (p) (θ)
    (G : FinGroup n) (S : Fin b → Fin n) :
    evalPositive G S (alphabet A B₀ V p θ jump) =
      G.mul (gp G (evalPositive G S V) p)
        (evalPositive G S (alphabet A B₀ V p θ plain)) := by
  rw [shift,word_eval_append,Prepare.value]

theorem half (h : TwoEnds.Served S U Γ.Z Γ.A Γ.req P false)
    (pl : 0 < l) (pt : 0 < t) (V p) :
    TwoEnds.Served S U Γ.Z Γ.A Γ.req (copies (Trials.unit P V l p) t) false :=
  fun i => Trials.final (h i) pl pt V p

/-! ## Boundary readings in a correction tail, uniformly in the left choice -/

def height (s t K : Nat) := Boundary.levels s t * ceilLog K

theorem tour {letters : Fin M → Dictionary b c}
    {Ξ : Fin M × Fin r → OrbitData c d T Y}
    (big : 2 ≤ K) (pc : 0 < c) (alph : c ≤ K^s) (few : a ≤ K^t) (le : d ≤ K)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C)
    (ends : Ends letters B₀) (supply : TwoEnds.Served S U Γ.Z Γ.A Γ.req B₀ false)
    (linked : Source Γ S letters place Ξ) :
    ∃ w : PositiveWord c, ∃ st : Stops w, ∃ R : Plan Γ S U (Fin M) w.length,
      w.length ≤ Transport.budget c K ∧ Universal K w ∧ w ≠ [] ∧
      Situated R letters st B₀ ∧ Readings w R place Ξ ∧
      ∀ i, Edges (bits Ξ st) (height s t K) Ξ (fun x => (Ξ x).table i) ∧
        Edges (bits Ξ st) (height s t K) Ξ (fun x => (Ξ x).back i) := by
  have pk := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  obtain ⟨w,short,univ,⟨st⟩⟩ := Boundary.choose K c pk pc
  obtain ⟨R,ok⟩ := make ends st supply
  have ne := nonempty univ pk ⟨0,pc⟩
  refine ⟨w,st,R,short,univ,ne,ok,readings ok linked ne,?_⟩
  intro i
  obtain ⟨ds,as,ws⟩ := Boundary.fits big alph few le
  obtain ⟨f,g⟩ := tables Ξ st univ le ds as (Nat.le_trans short ws) simple data i
  have h := Boundary.logarithmic (s:=s) (t:=t) (h:=0) big
  rw [Nat.zero_add] at h
  exact ⟨f.mono h,g.mono h⟩

end SWP.TailRead
