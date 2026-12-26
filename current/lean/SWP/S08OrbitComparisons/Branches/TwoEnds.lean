import SWP.S08OrbitComparisons.Branches.TwoEndsSize

/-! # Independent readings at the two ends of the word (8.8) -/
namespace SWP.TwoEnds
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Transport (Universal)
variable {a b c d e f h l m n p q r s t u v K H L M N Q : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {A : Action G d} {g : Fin n} {i : Fin d} {x y : Fin a} {W : Fin c → PositiveWord b}
  {P V Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Identity copiesFor)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m} {J : PositiveWord b}
open SWP.ControlGate (Board)
open SimultaneousLinear (ClassWidth)
variable {Γ : Board O q N}
variable {o : Fin c}
variable {Δ : Board O Q M}

def Paired (Γ : Board O q N) (Δ : Board O Q M) (S : Fin b → Fin n)
    (U : Dictionary 2 b) (W : Fin c → PositiveWord b) (K e s u : Nat)
    (J : PositiveWord b) :=
  (∀ f, Menu Γ S W true K e s u f → Changed Γ S U true J f) ∧
  (∀ f, Menu Δ S W false K e s u f → Changed Δ S U false J f) ∧
  ∀ f g, Menu Γ S W true K e s u f → Menu Δ S W false K e s u g →
    Result Γ Δ S U J J f g

theorem assemble (big : 2 ≤ K) (alph : c ≤ K^s) (width : ClassWidth v)
    (empty : W o = []) (tour : Universal K w) (short : w.length ≤ Transport.budget c K)
    (l : Served S U Γ.Z Γ.A Γ.req P true) (r : Served S U Δ.Z Δ.A Δ.req V false)
    (a : Identity Γ.Z Γ.A Γ.req) (b : Identity Δ.Z Δ.A Δ.req)
    (lo : Γ.span ≤ H) (hi : Δ.span ≤ H) (e u : Nat) :
    Paired Γ Δ S U W K e s u
      (copies (block W (P++V) w) (copiesFor H (K^(u+limit e s v)))) := by
  have x (f) (h : Menu Γ S W true K e s u f) :=
    deliver (P:=P) (V:=V) h big alph width empty tour short l a lo
  have y (f) (h : Menu Δ S W false K e s u f) :=
    deliver (P:=P) (V:=V) h big alph width empty tour short r b hi
  exact ⟨x,y,fun _ _ p q => independent (x _ p) (y _ q)⟩

/-- The positive block and its two traversal orders are fixed before the
    repetition count. Each end may use its own record system and request list.
    The words implementing both changes are fixed before the middle is given. -/
theorem two_ends (big : 2 ≤ K) (alph : c ≤ K^s) (width : ClassWidth v)
    (empty : W o = []) (l : Served S U Γ.Z Γ.A Γ.req P true)
    (r : Served S U Δ.Z Δ.A Δ.req V false)
    (a : Identity Γ.Z Γ.A Γ.req) (b : Identity Δ.Z Δ.A Δ.req) :
    ∃ w : PositiveWord c, Universal K w ∧ symbols w ≤ K^(tourPower s) ∧
      (∀ L, (P++V).length ≤ L → (∀ i, (W i).length ≤ L) →
        (block W (P++V) w).length ≤ K^(tourPower s)*L) ∧
      ∀ e u t, Γ.span ≤ K^t → Δ.span ≤ K^t →
        ∃ m, 1 ≤ m ∧ m ≤ K^(u+limit e s v+t+1) ∧
          Paired Γ Δ S U W K e s u (copies (block W (P++V) w) m) := by
  have pc := Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt
  obtain ⟨w,len,tour⟩ := Transport.tour (Nat.le_trans (by decide : 0 < 2) big) pc
  have bound := tour_bound big alph len
  refine ⟨w,tour,bound,?_,?_⟩
  · intro L p q
    exact Nat.le_trans (length p q _) (Nat.mul_le_mul_right _ bound)
  intro e u t lo hi
  obtain ⟨pos,le⟩ := Prepare.pay big (Nat.le_refl (K^t)) (Nat.le_refl (K^(u+limit e s v)))
  exact ⟨_,pos,le,assemble big alph width empty tour len l r a b lo hi e u⟩

end SWP.TwoEnds
