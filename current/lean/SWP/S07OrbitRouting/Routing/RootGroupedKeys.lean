import SWP.S07OrbitRouting.Routing.RootModelIndex

/-! # A polynomial set of keys for the two period searches

The catalogue can contain arbitrarily many copies of an orbit. Store the
model, parent and test levels, the type of test and the four integers read
by the two weight systems. Auxiliary tests retain their parent's two tags
but have both attributes equal to one. No inverse to the orbit-to-key map
is needed. -/
namespace SWP.RootCompact

open SWP.PositiveWalk SWP.DyadicCalendar
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Tags)
open SWP.ExtraCalls (Keys Parent Weights)

variable {n r b K C : Nat} {G : FinGroup n} {steps : List Step} {gen : Fin 2 → Fin n}
  {O : Fin r → Orbit G steps} {lab : Nat → Model → Nat}

/-- Bound for the actual attribute. At low degree the attribute is one,
even if the catalogue prime itself is large. -/
theorem attribute_bound {o : Orbit G steps} (big : 2 ≤ K)
    (j : Reduce.Separating G gen K) (valid : Catalogue.Valid lab o)
    (pl : FirstTag.PrimeLabels lab steps (ceilLog K) C) :
    o.label (ceilLog K) ≤ K^C := by
  unfold Orbit.label
  split
  · exact Nat.one_le_pow _ _ (by omega)
  next high =>
    have fit := OrbitPoint.degree j valid
    obtain ⟨_, D, _, eligible, _, _, tag, _, minimum, _⟩ := valid
    rw [tag]
    exact (pl.1 _ D o.degree eligible minimum (Nat.lt_of_not_ge high)).2.2.trans
      (Nat.pow_le_pow_left fit C)

def firstPower (C : Nat) := 10 * C + 1

/-- The exponent includes the final refinement by up to K^10 colours. -/
def keyPower (C : Nat) := 12 * C + 48

/-- Every occupied key uniquely specifies the model and original simple level,
including when the actual test at this key is auxiliary. -/
def Identified {q : Nat} (M : RootModels.Index K C O) (J : Keys O q) :=
  ∃ code : Fin q → Fin (steps.length + 1) × Fin (K^C),
    ∀ z x, Parent J z x → code z = (Catalogue.rank O x, M.number x)

/-- At a fixed model and level the three variable numbers, together
with the first attribute, determine the simple key. -/
def Depends {q : Nat} (M : RootModels.Index K C O) (J : Keys O q) (D E F : Fin r → Nat) :=
  ∀ x y, (O x).level = (O y).level → M.number x = M.number y →
    (O x).label (ceilLog K) = (O y).label (ceilLog K) →
    D x = D y → E x = E y → F x = F y → J.key x = J.key y

private abbrev Code (K C t : Nat) :=
  Bool × Fin (t + 1) × (Fin (t + 1) × Fin (K^C)) × Fin (K^C + 1) × Fin (K^firstPower C + 1) ×
    Fin (K^10 + 1) × Fin (K^10 + 1)

private theorem succ_power (big : 2 ≤ K) (a : Nat) : K^a + 1 ≤ K^(a+1) := by
  have pos : 0 < K^a := Nat.pow_pos (by omega)
  rw [Nat.pow_succ]
  exact (show K^a + 1 ≤ K^a * 2 by omega).trans (Nat.mul_le_mul_left _ big)

private theorem code_size {t : Nat} (big : 2 ≤ K) (steps_le : t ≤ 30 * ceilLog K) (C : Nat) :
    Fintype.card (Code K C t) * K^10 ≤ K^keyPower C := by
  have scale := ceilLog_le.mpr (SWP.Growth.le_two_pow K)
  have bound : t + 1 ≤ K^6 := by
    have h : 32 ≤ K^5 := Nat.pow_le_pow_left big 5
    rw [show (6 : Nat) = 5 + 1 from rfl, Nat.pow_succ]
    exact (show t + 1 ≤ 32 * K by omega).trans (Nat.mul_le_mul_right _ h)
  simp only [Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  refine Nat.le_trans (Nat.mul_le_mul_right (K^10)
    (Nat.mul_le_mul (show 2 ≤ K^1 by simpa using big)
      (Nat.mul_le_mul bound (Nat.mul_le_mul (Nat.mul_le_mul bound (Nat.le_refl (K^C)))
        (Nat.mul_le_mul (succ_power big C)
        (Nat.mul_le_mul (succ_power big (firstPower C))
          (Nat.mul_le_mul (succ_power big 10) (succ_power big 10)))))))) ?_
  simp only [← Nat.pow_add, firstPower, keyPower]
  exact le_of_eq (congrArg (K ^ ·) (by omega))

/-- Grouping preserves both sets of weights and the parent identifiers. In particular,
no equality of the orbits or of their actions is inferred from a key. -/
theorem group {S : Fin b → Fin n} {xs : List (PositiveWord b)} {D E F : Fin r → Nat}
    (big : 2 ≤ K) (steps_le : steps.length ≤ 30 * ceilLog K)
    (M : RootModels.Index K C O) (tags : Tags (ceilLog K) S O xs D E F)
    (labels : ∀ x, (O x).label (ceilLog K) ≤ K^C)
    (types : ∀ x, D x ≤ K^firstPower C)
    (orders : ∀ x, F x ≤ K^10 ∧ E x ≤ K^10) :
    ∃ q, ∃ J : Keys O q, q * K^10 ≤ K^keyPower C ∧ Identified M J ∧
      Depends M J D E F ∧ ∃ f₁ d₁ f₂ d₂, Weights J (fun x => (O x).label (ceilLog K)) D f₁ d₁ ∧
        Weights J F E f₂ d₂ := by
  let T := Code K C steps.length
  let e := Fintype.equivFin T
  let record (x : Fin r) (aux : Bool) (i : Fin (steps.length + 1)) : T :=
    (aux, i, (Catalogue.rank O x, M.number x), ⟨_, Nat.lt_succ_of_le (labels x)⟩, ⟨_, Nat.lt_succ_of_le (types x)⟩,
      ⟨_, Nat.lt_succ_of_le (orders x).1⟩, ⟨_, Nat.lt_succ_of_le (orders x).2⟩)
  let J : Keys O (Fintype.card T) := {
    key := fun x => e (record x false (Catalogue.rank O x))
    aux := fun x i => e (record x true (Catalogue.lower O x i))
    level := fun z => (e.symm z).2.1.val
    atKey := by intro x; rw [e.symm_apply_apply]; rfl
    atAux := by intro x i h; rw [e.symm_apply_apply]; exact Catalogue.lower_val h
    separate := by
      intro x y i _ heq
      exact (by decide : true ≠ false) (congrArg Prod.fst (e.injective heq)) }
  let f₁ := fun z => if (e.symm z).1 then 1 else (e.symm z).2.2.2.1.val
  let d₁ := fun z => (e.symm z).2.2.2.2.1.val
  let f₂ := fun z => if (e.symm z).1 then 1 else (e.symm z).2.2.2.2.2.1.val
  let d₂ := fun z => (e.symm z).2.2.2.2.2.2.val
  have ident : Identified M J := by
    refine ⟨fun z => (e.symm z).2.2.1, ?_⟩
    rintro z x (rfl | ⟨i, _, rfl⟩) <;> simp [J, record]
  have dep : Depends M J D E F := by
    intro x y lvl num attr d e' f
    apply congrArg (⇑e)
    have rank : Catalogue.rank O x = Catalogue.rank O y := Fin.ext lvl
    unfold record
    simp only [rank, num, attr, d, e', f]
  refine ⟨_, J, code_size big steps_le C, ident, dep, f₁, d₁, f₂, d₂,
    ⟨tags.first, ?_, ?_, ?_, ?_⟩, ⟨tags.second, ?_, ?_, ?_, ?_⟩⟩ <;>
    intros <;> simp [J, f₁, d₁, f₂, d₂, record]

/-- One set of keys for both searches, for the actual alphabet and sample
list. Only the bound on the schedule length depends on the chosen plan. -/
theorem grouped_tags (big : 2 ≤ K) (steps_le : steps.length ≤ 30 * ceilLog K)
    (joint : Reduce.Separating G gen K) (cat : Catalogue.Ready lab O)
    (pl : FirstTag.PrimeLabels lab steps (ceilLog K) C)
    (pos : ∀ i D, 0 < lab i D) (odd : ∀ i D, ¬2 ∣ lab i D)
    (input : Series.ProductInput) (sch : Projective.Schreier)
    (M : RootModels.Index K C O) (pt : ∀ x, RecordRead.Point (O x) K) (S : Fin b → Fin n)
    (xs : List (PositiveWord b)) :
    ∃ q, ∃ J : Keys O q, q * K^10 ≤ K^keyPower C ∧ Identified M J ∧
      ∃ D E F f₁ f₂ d₁ d₂, TwoLeaves.Data J S (ceilLog K) (K^firstPower C)
        (K^10) xs D E F f₁ f₂ d₁ d₂ ∧ Depends M J D E F ∧ ∀ x, F x ≤ K^10 := by
  obtain ⟨D, E, F, tags⟩ := Earlier.make_tags (ceilLog K) S O xs
    (cat.positive pos) (cat.cases sch) (fun _ => Catalogue.radical_cases _)
  have types (x) : D x ≤ K^firstPower C := by
    obtain ⟨_, _, tr, faith, positive, fit⟩ := RootInputs.point_actions joint cat.valid x
    have rounded := FirstTag.first_tag_bound sch cat tags pl input tr faith positive fit
    refine rounded.trans ((ceilLog_upper (Nat.pow_pos (by omega))).trans ?_)
    rw [firstPower, Nat.pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ big
  obtain ⟨q, J, fit, ident, dep, f₁, d₁, f₂, d₂, first, second⟩ :=
    group big steps_le M tags (fun x => attribute_bound big joint (cat.valid x) pl) types
      (fun x => ThirdBound.caps input sch tags (pt x))
  exact ⟨q, J, fit, ident, D, E, F, f₁, f₂, d₁, d₂,
    ThirdBound.data input sch tags pt first second (cat.odd odd) types,
    dep,fun x => (ThirdBound.caps input sch tags (pt x)).1⟩

end SWP.RootCompact
