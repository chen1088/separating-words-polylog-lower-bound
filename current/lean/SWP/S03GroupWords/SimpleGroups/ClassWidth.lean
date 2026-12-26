import SWP.S03GroupWords.Schreier.Cosets
import SWP.S05SimpleGroups.SimpleQuotients
import SWP.S06FactorActions.Schedules.DyadicSchedule

/-!
# Width of a conjugacy class (3.4)

The manuscript proves `lem:class-width` by observing that a nonidentity
conjugacy class is a conjugacy-invariant subset of size at least two, then
applying the external normal-subset width theorem `ext:width`.

This file formalizes the internal reductions:

* conjugacy classes are invariant under conjugation (`ConjClass_normal`);
* every nonidentity conjugacy class in a finite nonabelian simple group has
  at least two elements (`ConjClass_two`);
* hence the class-width conclusion follows from the explicitly stated
  normal-subset width hypothesis (`class_width_from_normal_subset_width`).

The external theorem itself is not asserted as an axiom.  The hypothesis
`NormalSubsetWidth` is the integer, `ceilLog`-scaled form of `ext:width`.
-/

namespace SWP
open SWP.PositiveWalk SWP.SimpleQuotients SWP.DyadicCalendar

variable {n : Nat}

/-- The conjugacy class of `x`, using the project's conjugation convention
`Ad_g x = g x g⁻¹`. -/
def ConjClass (G : FinGroup n) (x : Fin n) : Fin n → Prop :=
  fun y => ∃ g : Fin n, conjugate G g x = y

instance conjClassDec (G : FinGroup n) (x : Fin n) :
    DecidablePred (ConjClass G x) :=
  fun y => CosetWords.anyFin (fun g => conjugate G g x = y)
    (fun _ => inferInstance)

/-- A subset is a normal subset if it is invariant under all conjugations. -/
def NormalSubset (G : FinGroup n) (S : Fin n → Prop) : Prop :=
  ∀ g x, S x → S (conjugate G g x)

/-- Ordered product of a list of group elements. -/
def listProd (G : FinGroup n) : List (Fin n) → Fin n
  | [] => G.one
  | x :: xs => G.mul x (listProd G xs)

/-- The `m`-fold ordered product of `S` covers every group element. -/
def PowerEquals (G : FinGroup n) (S : Fin n → Prop) (m : Nat) : Prop :=
  ∀ z : Fin n, ∃ xs : List (Fin n),
    xs.length = m ∧ (∀ x, x ∈ xs → S x) ∧ listProd G xs = z

/-- Integer form of the external normal-subset width theorem `ext:width`:
every conjugation-invariant subset with at least two elements has an
`m`-fold product equal to the whole group, with `m` bounded by
`C0 * ceilLog |G|`. -/
def NormalSubsetWidth (G : FinGroup n) (C0 : Nat) : Prop :=
  ∀ S : Fin n → Prop,
    NormalSubset G S →
    (∃ x y, S x ∧ S y ∧ x ≠ y) →
    ∃ m : Nat, 1 ≤ m ∧ m ≤ C0 * DyadicCalendar.ceilLog n ∧ PowerEquals G S m

/-- Conjugacy classes are invariant under conjugation. -/
theorem ConjClass_normal (G : FinGroup n) (x : Fin n) :
    NormalSubset G (ConjClass G x) := by
  intro g y hy
  obtain ⟨h, hh⟩ := hy
  refine ⟨G.mul g h, ?_⟩
  rw [conjugate_mul G g h x, hh]

/-- The centre predicate. -/
def Center (G : FinGroup n) : Fin n → Prop :=
  fun z => ∀ y : Fin n, G.mul z y = G.mul y z

theorem center_one (G : FinGroup n) : Center G G.one := by
  intro y
  rw [G.one_mul, G.mul_one]

theorem center_mul (G : FinGroup n) {x y : Fin n}
    (hx : Center G x) (hy : Center G y) : Center G (G.mul x y) := by
  intro z
  calc
    G.mul (G.mul x y) z = G.mul x (G.mul y z) := G.mul_assoc x y z
    _ = G.mul x (G.mul z y) := by rw [hy z]
    _ = G.mul (G.mul x z) y := (G.mul_assoc x z y).symm
    _ = G.mul (G.mul z x) y := by rw [hx z]
    _ = G.mul z (G.mul x y) := G.mul_assoc z x y

theorem center_inv (G : FinGroup n) {x : Fin n} (hx : Center G x) :
    Center G (G.inv x) := by
  intro y
  have h1 : G.mul (G.mul (G.inv x) y) x = y := by
    calc
      G.mul (G.mul (G.inv x) y) x =
          G.mul (G.inv x) (G.mul y x) := G.mul_assoc _ _ _
      _ = G.mul (G.inv x) (G.mul x y) := by rw [hx y]
      _ = G.mul (G.mul (G.inv x) x) y := (G.mul_assoc _ _ _).symm
      _ = G.mul G.one y := by rw [G.inv_mul x]
      _ = y := G.one_mul y
  calc
    G.mul (G.inv x) y =
        G.mul (G.mul (G.inv x) y) G.one := (G.mul_one _).symm
    _ = G.mul (G.mul (G.inv x) y) (G.mul x (G.inv x)) := by rw [G.mul_inv x]
    _ = G.mul (G.mul (G.mul (G.inv x) y) x) (G.inv x) :=
      (G.mul_assoc _ _ _).symm
    _ = G.mul y (G.inv x) := by rw [h1]

theorem center_conjugate_fix (G : FinGroup n) {z : Fin n} (hz : Center G z)
    (s : Fin n) : conjugate G s z = z := by
  unfold conjugate
  rw [← hz s, G.mul_assoc, G.mul_inv, G.mul_one]

theorem center_conjugate (G : FinGroup n) {z : Fin n} (hz : Center G z)
    (s : Fin n) : Center G (conjugate G s z) := by
  rw [center_conjugate_fix G hz s]
  exact hz

theorem center_coreNormal (G : FinGroup n) : CoreNormal G (Center G) := by
  intro g x
  constructor
  · intro h y
    have hxeq : conjugate G (G.inv g) (conjugate G g x) = x := by
      rw [← conjugate_mul G (G.inv g) g x, G.inv_mul, conjugate_one]
    have hc : Center G (conjugate G (G.inv g) (conjugate G g x)) :=
      center_conjugate G h (G.inv g)
    rw [hxeq] at hc
    exact hc y
  · intro h
    exact center_conjugate G h g

theorem center_finite (G : FinGroup n) : FiniteSubgroup G (Center G) := by
  refine ⟨center_one G, ?_, ?_⟩
  · intro x y hx hy
    exact center_mul G hx hy
  · intro x hx
    exact center_inv G hx

theorem center_normal (G : FinGroup n) : Normal G (Center G) :=
  normal_of_closed G (Center G) (center_finite G)
    (fun g x hx => (center_coreNormal G g x).mpr hx)

/-- A nonidentity element of a finite nonabelian simple group has a
conjugacy class with at least two elements. -/
theorem ConjClass_two {G : FinGroup n} (hG : NonabelianSimple G)
    {x : Fin n} (hx : x ≠ G.one) :
    ∃ y : Fin n, ConjClass G x y ∧ y ≠ x := by
  let _ : Decidable (∃ y : Fin n, ConjClass G x y ∧ y ≠ x) :=
    CosetWords.anyFin (fun y => ConjClass G x y ∧ y ≠ x)
      (fun _ => inferInstance)
  by_cases h : ∃ y : Fin n, ConjClass G x y ∧ y ≠ x
  · exact h
  · exfalso
    have hfix : ∀ g : Fin n, conjugate G g x = x := by
      intro g
      by_cases heq : conjugate G g x = x
      · exact heq
      · exact False.elim (h ⟨conjugate G g x, ⟨g, rfl⟩, heq⟩)
    have hcenterx : Center G x := by
      intro y
      have hc := hfix y
      unfold conjugate at hc
      calc
        G.mul x y = G.mul (G.mul (G.mul y x) (G.inv y)) y := by rw [hc]
        _ = G.mul (G.mul y x) (G.mul (G.inv y) y) :=
          G.mul_assoc (G.mul y x) (G.inv y) y
        _ = G.mul (G.mul y x) G.one := by rw [G.inv_mul y]
        _ = G.mul y x := G.mul_one _
    have hall : ∀ z : Fin n, Center G z :=
      hG.2 (Center G) (center_normal G) ⟨x, hcenterx, hx⟩
    obtain ⟨a, b, hab⟩ := hG.1
    exact hab (hall a b)

/-- The internal reduction of `lem:class-width` (3.4), conditional on the
external normal-subset width input. -/
theorem class_width_from_normal_subset_width {G : FinGroup n}
    (hG : NonabelianSimple G) {x : Fin n} (hx : x ≠ G.one)
    {C0 : Nat} (hW : NormalSubsetWidth G C0) :
    ∃ m : Nat,
      1 ≤ m ∧ m ≤ C0 * DyadicCalendar.ceilLog n ∧
      PowerEquals G (ConjClass G x) m := by
  obtain ⟨y, hy, hne⟩ := ConjClass_two hG hx
  exact hW (ConjClass G x) (ConjClass_normal G x)
    ⟨x, y, ⟨G.one, conjugate_one G x⟩, hy, fun h => hne h.symm⟩

end SWP
