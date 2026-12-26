import SWP.S08OrbitComparisons.Root.Inputs
import SWP.S08OrbitComparisons.Root.Spelling

/-! # One alphabet for all three searches

Use a sampling power covering both the alternating cycles and the
probes for every model in the roster. The alphabet exponent must also
cover the resulting dictionary size and both run parameters. The inner
program reads each dictionary entry as a single letter. Its binary spelling
is paid once, using `RootSpelling.outer_bound`. -/
namespace SWP.RootAlphabetBound

open SWP.PositiveWalk SWP.DyadicCalendar
open SWP.AltInvert (Dictionary Small val)
open SWP.Schedule (Step Model)
open SWP.OrbitBudget (Fee)
open SWP.RootLetters (enlarge)

variable {n r K N E D B e : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee}
  {Δ : Nat}

def embedded (r : Nat) : Dictionary (r + 1 + 1) r := fun i => [i.castSucc.castSucc]

theorem embedded_eval (W : Dictionary 2 r) (i : Fin r) :
    val G (val G gen (enlarge W)) (embedded r) i = val G gen W i := by
  change G.mul (val G gen (enlarge W) i.castSucc.castSucc) G.one = _
  rw [G.mul_one, RootLetters.old_value]

theorem raw {steps : List Step} {o : Earlier.Orbit G steps} {W : Dictionary 2 r}
    (joint : Reduce.Separating G gen K) (a : Successive.Raw W gen o.node o.degree) :
    Successive.Raw (embedded r) (val G gen (enlarge W)) o.node o.degree := by
  obtain ⟨large, _, l, A, Y, alt, listing, triples⟩ := a
  refine ⟨large, RootLetters.signed_generate joint W, l, A, Y, alt, listing, ?_⟩
  intro i j y
  obtain ⟨v, hv⟩ := triples i j y
  exact ⟨v, by rw [embedded_eval]; exact hv⟩

def count (N E D B e : Nat) := LocalActions.countPower (LocalActions.exponent e N D E B)

def spelling (N E D B e : Nat) :=
  6 * LocalActions.wordPower (LocalActions.exponent e N D E B) + 4

def power (N E D B e : Nat) := Bands.exponent (count N E D B e + 80) N E D B

theorem room : 80 ≤ power N E D B e := by
  unfold power Bands.exponent
  omega

theorem alphabet (big : 2 ≤ K) (size : r ≤ K^count N E D B e) :
    Successive.Alphabet K (power N E D B e) (embedded r) := by
  have pk : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have cost : count N E D B e + 2 ≤ power N E D B e := by
    unfold power Bands.exponent
    omega
  have more : r + 1 + 1 ≤ K^power N E D B e := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right pk cost)
    rw [Nat.pow_add]
    have pos : 0 < K^count N E D B e := Nat.pow_pos pk
    have four : 4 ≤ K^2 := Nat.pow_le_pow_left big 2
    exact Nat.le_trans (by omega : r + 1 + 1 ≤ K^count N E D B e * 4)
      (Nat.mul_le_mul_left _ four)
  exact ⟨big, more, Nat.le_trans (by omega : r ≤ r + 1 + 1) more, fun _ => Nat.le_refl 1⟩

/-- Retain the raw actions at every alternating level, including
degrees below the cutoff for an inverse update. -/
def RawAt {steps : List Step} {num b : Nat} (K : Nat)
    (S : Fin b → Fin n) (W : Dictionary b r) (O : Fin num → Earlier.Orbit G steps) :=
  ∀ x t, t < rounds K → (O x).level = 3*t+1 →
    Successive.Raw W S (O x).node (O x).degree

/-- All exponents are functions of the fixed classification constants.
The same binary dictionary occurs in the plan, the final update, the
generation witness and the spelling bound. -/
theorem schedule {F : Degree.Family} {Φ : Bands.Fields}
    {num : Nat} {O : Fin num → Earlier.Orbit G (ModelList.plan ys zs K)}
    {lab : Nat → Model → Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (orders : Degree.OrderInput F B)
    (linear : Bands.ClassicalModels F Φ) (ore : ModelProbes.SimpleInputs)
    (big : 2 ≤ K) (joint : Reduce.Separating G gen K)
    (cat : Catalogue.Ready lab O) (out : Split.OuterInput)
    (ls : ModelList.Lists G ys zs) (within : ModelList.Within ys Δ) (wide : 10 ≤ e) :
    ∃ r, ∃ W : Dictionary 2 r, ∃ Z : Fin zs.length → Fee,
      Small (enlarge W) (Reduce.bound (spelling N E D B e) (ceilLog K) Δ) ∧
      (∀ i, 0 < (enlarge W i).length) ∧
      EdgeRead.Generated G (val G gen (enlarge W)) ∧
      Successive.Alphabet K (power N E D B e) (embedded r) ∧
      FinalUpdate.Models Φ K (power N E D B e) (fun i => (Z i).model.group) ∧
      Earlier.Plan (ceilLog K) (embedded r) (val G gen (enlarge W)) O 0
        (Earlier.RootSlots.forget lab (RootSchedule.scheduledSlots ys zs K)) ∧
      RawAt K (val G gen (enlarge W)) (embedded r) O ∧
      RootUniform.AllRaw K e (val G gen (enlarge W)) O ∧
      ∀ x, LastTree.Available K (embedded r) (fun i => (Z i).model.group)
        (val G gen (enlarge W)) (O x) := by
  have fit : ∀ e, e ∈ ys ∨ e ∈ zs → e.degree ≤ K := fun _ => ls.fit joint
  obtain ⟨_, ZA, all, r, size, W, pos, small, works⟩ :=
    RootUniform.fullWorks classify degree orders big ls fit within e
  have coverA : ∀ f ∈ ys, ∃ i, ZA i = f := fun f mem => all f (.inl mem)
  have cap : K^10 ≤ K^e := Nat.pow_le_pow_right (by omega) wide
  obtain ⟨Z, _, cover, systems⟩ := RootUniform.secondModels
    (h := count N E D B e + 80) classify degree orders linear ore big ls fit
  refine ⟨r, W, Z, RootSpelling.outer_bound W within.1 small,
    RootLetters.positive W pos, RootLetters.signed_generate joint W,
    alphabet big size, systems, ?_, ?_, ?_, ?_⟩
  · apply RootSchedule.scheduled_plan cat
    exact fun x t lt level _ => raw joint
      (RootUniform.alternating_raw joint cat out ls coverA works cap x t lt level)
  · exact fun x t lt level => raw joint
      (RootUniform.alternating_raw joint cat out ls coverA works cap x t lt level)
  · exact RootUniform.allRaw joint cat out ls all works
      (fun i => ⟨i.castSucc.castSucc,RootLetters.old_value _ _⟩)
  intro x
  rcases RootUniform.available joint (cat.valid x) (out _) ls works cap
    coverA cover with alt | second
  · exact .inl (raw joint alt)
  exact .inr second

end SWP.RootAlphabetBound
