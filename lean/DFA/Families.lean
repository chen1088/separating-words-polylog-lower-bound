import DFA.Catalogue
import DFA.ExceptionalModels
import DFA.SuzukiModel

/-!
# What is used from the classification of finite simple groups

The family labels separate the order and outer order formulas from
the concrete models. See §§2, 6 and Appendix A of the group note.
One label per isomorphism type suffices and overlap is harmless.
-/

namespace DFA.Verification
noncomputable section
open Classical Reference Catalogue Models

/-- Labels for the rows outside the large alternating case. -/
inductive Family
  | finite
  | line (q f : ℕ)
  | linear (q f d : ℕ) (unitary : Bool)
  | symplectic (q f t : ℕ) (oddOrthogonal : Bool)
  | orthogonal (q f t : ℕ) (minus : Bool)
  | exceptionalType (q f : ℕ) (e : Exceptional)
  | smallRee (q f : ℕ)
  | suzuki (q f : ℕ)

/-- o is the order, b is the index of the inner automorphism group.
Central denominators are cleared in the natural numbers. -/
def Family.orders (o b : ℕ) : Family → Prop
  | .finite => (o,b) ∈ finiteCases
  | .line q f => primePower q f ∧ 8≤q ∧
      Nat.gcd 2 (q-1)*o=q*(q^2-1) ∧ b=Nat.gcd 2 (q-1)*f
  | .linear q f d tw => primePower q f ∧ 3≤d ∧ (d=3 → 3≤q) ∧
      linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d ∧
      b=2*linearCenter q tw d*f
  | .symplectic q f t odd => primePower q f ∧ 2≤t ∧ (odd=true → 3≤t) ∧
      Nat.gcd 2 (q-1)*o=q^(t^2)*evenPart q t ∧ b=sympOuter q f t
  | .orthogonal q f t minus => primePower q f ∧ 4≤t ∧
      orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)) ∧
      b=orthOuter q f t minus
  | .exceptionalType q f e => primePower q f ∧
      e.center q*o=q^e.characteristic*value q e.factors ∧ b=e.center q*e.multiplier q*f
  | .smallRee q f => primePower q f ∧ o=q^3*(q^3+1)*(q-1) ∧ b=f
  | .suzuki q f => primePower q f ∧ o=q^2*(q^2+1)*(q-1) ∧ b=f

def OverField (q : ℕ) (P : ∀ K : Type, [Field K] → Prop) : Prop :=
  ∃ K : Type, ∃ (_ : Field K) (_ : Fintype K), Fintype.card K=q ∧ P K

/-- Standard realizations. The finite list uses only the order pairs.
The source for each clause is recorded next to the cited axiom. -/
def Family.model (T : Type) [Group T] : Family → Prop
  | .finite => True
  | .line q _ => OverField q (fun K _ => Line T K)
  | .linear q _ d tw =>
      OverField q (fun K _ => if tw then Unitary T K q d else Linear T K d)
  | .symplectic q _ t odd =>
      OverField q (fun K _ => if odd then Omega T K (t-1) 1 else Symplectic T K t)
  | .orthogonal q _ t _ => OverField q (fun K _ => Omega T K (t-2) 2)
  | .exceptionalType q _ e => OverField q (fun K _ =>
      match e with
      | .largeRee => LargeRee T K
      | _ => Root T K q)
  | .smallRee q _ => OverField q (fun K _ => SmallRee T K)
  | .suzuki q _ => OverField q (fun K _ => Suzuki.Model T K)

/-- The external input to the separation proof. It involves no subgroup
indices in T, permutation action bounds, diameters or word estimates. -/
def Coverage : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∃ F : Family, F.orders (Fintype.card T) (inner T).index ∧ F.model T

theorem Family.entry {T : Type} [Group T] {o b : ℕ} (F : Family)
    (ord : F.orders o b) (rep : F.model T) : Entry T o b := by
  cases F with
  | finite => exact .finite ord
  | line q f =>
    obtain ⟨p,start,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    exact .line q f p start size out (Line.block h card)
  | linear q f d tw =>
    obtain ⟨p,rank,start,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    apply Entry.linear q f d tw p rank start size out
    cases tw
    · exact Linear.block h card
    · exact Unitary.block h card
  | symplectic q f t odd =>
    obtain ⟨p,rank,dim,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    apply Entry.symplectic q f t p rank size out
    cases odd
    · exact Symplectic.block h card
    have := dim rfl
    exact Omega.block (r:=1) h card (by omega)
  | orthogonal q f t minus =>
    obtain ⟨p,rank,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    exact .orthogonal q f t minus p rank size out (Omega.block h card (by omega))
  | exceptionalType q f e =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    apply Entry.exceptionalType q f e p size out
    cases e <;> first | exact Root.block h card | exact LargeRee.block h card
  | smallRee q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    exact .smallRee q f p size out (SmallRee.block h card)
  | suzuki q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    exact .suzuki q f p size out (Suzuki.Model.block h card)

/-- All the specific subgroups used in the orbit argument now follow. -/
theorem Coverage.standard (h : Coverage) : StandardData := by
  intro T _ _ _ ne
  rcases h T ne with alt|⟨F,ord,rep⟩
  · exact .inl alt
  exact .inr (F.entry ord rep)

end
end DFA.Verification
