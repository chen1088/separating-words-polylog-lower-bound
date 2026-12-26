import SWP.S07OrbitRouting.Routing.BooleanControlGate

/-! # Obtain the switched alphabet directly from the offered request addresses -/

namespace SWP.ControlGate
open SWP.PositiveWalk SWP.Counting
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (virtual)
open SWP.CosetReader (Wire)
variable {a b e f h k m n p q r u v w C K L M N : Nat} {G : FinGroup n} {T : FinGroup m}
  {steps : List Step} {O : Fin r → Orbit G steps} {x y : Fin r} {i j : Int}
  {req : Fin N → ∀ x, Fin (O x).m} {Y : Fin a → Fin m} {ι : Type}
variable {Γ : Board O q N} {f₀ : Values O} {P : Fin r → Prop} {I : Fin r → ι → Bool}
variable {p₀ : Place O T} {z₀ : Fin r → Fin m}

section
variable {D : Fin a → Fin m → Prop} {interval : Nat → Nat}

def Slot (Γ : Board O q N) (p : Place O T) (D : Fin m → Prop) (bit : Fin r → Bool) :=
  ∃ addr : Fin m → Fin N, ∀ x, Γ.top x → ∀ z, D z →
    Γ.req (addr z) x = copy O bit (p.constant z) x

theorem offered [dec : ∀ i, DecidablePred (D i)] {bit : Fin r → Bool}
    (data : ClassicalData.ProbeData T Y D w interval)
    (pos : 0 < K) (small : ∀ x, (O x).node.b ≤ K^2)
    (price : interval (K^2) ≤ Γ.span)
    (i : Fin a) (slot : Slot Γ p₀ (D i) bit) :
    Supplied Γ (copy O bit (p₀.constant (Y i))) := by
  obtain ⟨addr,a⟩ := slot
  refine ⟨addr (Y i),Prepare.available data i addr pos small price ?_,
    fun x h => a x h _ (data.offers.contains i)⟩
  intro x h
  by_cases b : bit x = true
  · have e (z) (p : D i z) : Γ.req (addr z) x = p₀.put x z := by
      rw [a x h z p,copy,ite_eq_left b]; rfl
    rcases p₀.point x with off | ⟨π,iso,u,live⟩
    · exact .inl (fun z p => (e z p).trans (off _ trivial))
    refine .inr ⟨π,iso,u,?_⟩
    intro z p
    have m := live z trivial
    rw [← e z p] at m
    exact m
  exact .inl (fun z p => (a x h z p).trans (ite_eq_right b))

theorem supply [dec : ∀ i, DecidablePred (D i)]
    (data : ClassicalData.ProbeData T Y D w interval)
    (pos : 0 < K) (small : ∀ x, (O x).node.b ≤ K^2)
    (price : interval (K^2) ≤ Γ.span)
    (full : ∀ i, Slot Γ p₀ (D i) (fun _ => true))
    (bits : ∀ j i, Slot Γ p₀ (D i) (fun x => I x j)) :
    Stock Γ p₀ Y I :=
  ⟨fun i => offered data pos small price _ (full i),
    fun j i => offered data pos small price _ (bits j i)⟩

end

/-! ## Transferred record bits drive a gated variable answer -/

/-- Project a transported conditional list using unconditional probes only
at the destination. In the off case the entire transported tuple is trivial. -/
theorem project_copy {bit : Fin r → Bool} (data : Mixed.Data T Y C)
    (dest : Constants Γ p₀ Y L) (p : Gated Γ M (fun x => bit x = true) f₀)
    (e : Confined Γ p₀ f₀ z₀) :
    Gated Γ (C*readCost L M) (fun x => bit x = true) (atPoint p₀ z₀) := by
  obtain ⟨u,w,h⟩ := p
  let z (x) := if bit x then z₀ x else T.one
  have b : Confined Γ p₀ u z := by
    intro x a y
    rcases h _ a with ⟨v,f⟩ | ⟨v,f⟩
    · rw [f,e x a y]
      unfold z
      rw [ite_eq_left v]
    unfold z
    rw [f,ite_eq_right v,conjugate_one,conjugate_one]
  have k := (confine data dest.on w b).always
  refine ⟨_,k,?_⟩
  intro x _
  by_cases v : bit x = true
  · exact .inl ⟨v,by unfold atPoint z; rw [ite_eq_left v]⟩
  exact .inr ⟨v,by unfold atPoint z; rw [ite_eq_right v,p₀.one]⟩

theorem transferred {src : Place O T} (data : Mixed.Data T Y C)
    (source : Stock Γ src Y I) (dest : Constants Γ p₀ Y 1)
    (time : Int) (order : Fin a → Fin a)
    (hit : ∀ i, Confined Γ p₀ (virtual O Γ.ref time (src.constant (Y (order i))))
      (fun _ => Y i)) :
    Signals Γ p₀ Y (C*readCost 1 1) I :=
  fun j i => project_copy (bit:=fun x => I x j) data dest
    (source.move j (order i) time) (hit i)

theorem from_transfers {src : Place O T} (data : Mixed.Data T Y C)
    (source : Stock Γ src Y I) (dest : Constants Γ p₀ Y 1)
    (time : Int) (order : Fin a → Fin a)
    (hit : ∀ i, Confined Γ p₀ (virtual O Γ.ref time (src.constant (Y (order i))))
      (fun _ => Y i))
    (test : Wire I h P) (word : Spell Γ M f₀) (loc : Confined Γ p₀ f₀ z₀) :
    Gated Γ (C*readCost (price (C*readCost 1 1) h) M) P (atPoint p₀ z₀) := by
  have bits := transferred data source dest time order hit
  have pos : 1 ≤ C*readCost 1 1 :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) data.big) (by decide)
  exact confine data (compile data (fun i => (dest i).mono pos) bits test) word loc

end SWP.ControlGate
