import DFA.Catalogue
import DFA.ExceptionalModels
import DFA.MatrixEstimates
import DFA.MatrixOuter

/-!
# What is used from the classification of finite simple groups

The labels distinguish the data needed to count matrices from the
full order formulas in the independent numerical comparison. See §§2, 6 and Appendix A of the group note.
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

/-- The separation proof uses the outer orders and the indicated ranks.
It does not need the orders of the classical or Suzuki groups. -/
def Family.parameters (o b : ℕ) : Family → Prop
  | .line q f => primePower q f ∧ b=Nat.gcd 2 (q-1)*f
  | .linear q f d tw => primePower q f ∧ 3≤d ∧ b=2*linearCenter q tw d*f
  | .symplectic q f t odd => primePower q f ∧ 2≤t ∧ (odd=true → 3≤t) ∧ b=sympOuter q f t
  | .orthogonal q f t minus => primePower q f ∧ 4≤t ∧ b=orthOuter q f t minus
  | .suzuki q f => primePower q f ∧ b=f
  | F => F.orders o b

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
    ∃ F : Family, F.parameters (Fintype.card T) (inner T).index ∧ F.model T

/-- Build the subgroups for the orbit argument, bound the group size,
and compare it with the outer order. -/
theorem Family.estimates {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (ne : ∃ x y : T, x*y ≠ y*x) {b : ℕ} (F : Family)
    (ord : F.parameters (Fintype.card T) b) (rep : F.model T) :
    2^b < Fintype.card T ∧ GroupModel T (Fintype.card T) := by
  cases F with
  | finite =>
    obtain ⟨a,m⟩ := finite_bounds ord
    exact ⟨a.outer,.small m⟩
  | line q f =>
    obtain ⟨p,rfl⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    obtain ⟨lo,hi⟩ := Line.bounds h card
    have z : Nat.gcd 2 (q-1) ≤ 2 := Nat.gcd_le_left _ (by decide)
    have q2 := p.field.two
    exact ⟨outer_count p ne (Nat.mul_le_mul_right _ z) lo,
      .linearUnitary q 2 q2 le_rfl
        (hi.trans (Nat.pow_le_pow_right (by omega) (by decide))) (Line.block h card)⟩
  | linear q f d tw =>
    obtain ⟨p,rank,rfl⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have q2 := p.field.two
    have z := Nat.mul_le_mul_right f
      (Nat.mul_le_mul_left 2 (linear_center_bounds q2 tw rank).2.1)
    cases tw
    · obtain ⟨lo,hi⟩ := Linear.bounds h card rank
      exact ⟨outer_count p ne z lo, .linearUnitary q d q2 (by omega)
        (hi.trans (Nat.pow_le_pow_right (by omega) (by omega))) (Linear.block h card)⟩
    · obtain ⟨lo,hi⟩ := Unitary.bounds h card q2 rank
      exact ⟨outer_count p ne z lo, .linearUnitary q d q2 (by omega) hi (Unitary.block h card)⟩
  | symplectic q f t odd =>
    obtain ⟨p,rank,dim,rfl⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    cases odd
    · have sub := Symplectic.block h card
      exact ⟨symplectic_outer p ne rank sub, .symplectic q t p.field.two rank
        (Symplectic.upper h card rank) sub⟩
    · have := dim rfl
      have sub := Omega.block (r:=1) h card (by omega)
      exact ⟨symplectic_outer p ne rank sub, .symplectic q t p.field.two rank
        (Omega.upper (r:=1) h card rank (by omega)) sub⟩
  | orthogonal q f t minus =>
    obtain ⟨p,rank,rfl⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    exact ⟨orthogonal_outer p ne rank minus h card, .orthogonal q t p.field.two rank
      (Omega.upper (t:=t) h card (by omega) (by omega)) (Omega.block h card (by omega))⟩
  | exceptionalType q f e =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    obtain ⟨a,m⟩ := e.orders p size out
    refine ⟨a.outer,.exceptionalType q p.field.two m ?_⟩
    cases e <;> first | exact Root.block h card | exact LargeRee.block h card
  | smallRee q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    obtain ⟨a,m⟩ := rank_one_orders (by decide : 1≤3) p size out
    have hi := m.trans (Nat.pow_le_pow_right (show 0<q by have := p.field.two; omega)
      (by decide : 3+(3+1)≤249))
    exact ⟨a.outer,.exceptionalType q p.field.two hi (SmallRee.block h card)⟩
  | suzuki q f =>
    obtain ⟨p,rfl⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    obtain ⟨lo,hi⟩ := Suzuki_bounds h card
    exact ⟨outer_count p ne (n:=1) (by simp) (by simpa using lo),
      .suzuki q p.field.two hi (Suzuki.Model.block h card)⟩

/-- All the specific subgroups used in the orbit argument now follow. -/
theorem Coverage.standard (h : Coverage) : StandardData := by
  intro T _ _ _ ne
  rcases h T ne with alt|⟨F,ord,rep⟩
  · exact .inl alt
  exact .inr (F.estimates ne ord rep)

end
end DFA.Verification
