import SWP.S06FactorActions.Models.ModelListExact
import SWP.Foundations.Mathlib.PrimeMatching

/-! # Distinct primes for the schedule (Lemma 7.1)

A central binomial coefficient supplies enough primes for each degree.
Hall's theorem assigns them simultaneously. For a set of entries it suffices
to count the choices at an entry of largest degree. -/
namespace SWP.TypePrimes
open SWP

/-- Primes dividing one central coefficient suffice. -/
private def pool (u : Nat) := (8*u^2).centralBinom.primeFactors

private theorem many (u : Nat) (hu : 2 ≤ u) : 2*u ≤ (pool u).card := by
  let n := 8*u^2
  have hn : 4 ≤ n := by unfold n; have := Nat.pow_le_pow_left hu 2; omega
  have lower : 2^n ≤ n.centralBinom := by
    by_contra! lt
    have h := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n))) lt.le
    rw [← Nat.mul_pow] at h
    exact (Nat.four_pow_lt_mul_centralBinom n hn).not_ge h
  have upper : n.centralBinom ≤ (2*n) ^ (pool u).card := by
    exact (Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero n)).le.trans
      (Finset.prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n))
  have cap : 2*n ≤ 2^(4*u) := by
    calc
      2*n = 2^4 * u^2 := by unfold n; ring
      _ ≤ 2^4 * (2^u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(4+u*2) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := lower.trans (upper.trans (Nat.pow_le_pow_left cap _))
  rw [← Nat.pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  have eq : n = 4*u*(2*u) := by unfold n; ring
  exact Nat.le_of_mul_le_mul_left (eq.ge.trans h) (by omega)

def primeExponent (A : Nat) := 2*A+4

private def window (A b : Nat) := pool (b^A) \ Finset.Icc 1 b

private theorem supply {A b : Nat} (hA : 1 ≤ A) (hb : 2 ≤ b) : b^A ≤ (window A b).card := by
  have le := Nat.le_self_pow (show A ≠ 0 by omega) b
  have count := many _ (hb.trans le)
  apply Nat.le_trans _ (Finset.le_card_sdiff _ _)
  rw [Nat.card_Icc]
  omega

private theorem eligible {A b p : Nat} (hb : 2 ≤ b) (h : p ∈ window A b) :
    Periods.Prime p ∧ p ≠ 2 ∧ b ≤ p ∧ p ≤ b ^ primeExponent A := by
  obtain ⟨mem,outside⟩ := Finset.mem_sdiff.mp h
  let n := 8*(b^A)^2
  obtain ⟨pr,dvd,pos⟩ := Nat.mem_primeFactors.mp mem
  have low : b < p := lt_of_not_ge fun e => outside (Finset.mem_Icc.mpr ⟨pr.pos,e⟩)
  have hi : p ≤ 2*n := by
    apply Nat.le_trans (Nat.le_self_pow (pr.factorization_pos_of_dvd pos dvd).ne' p)
    exact Nat.pow_factorization_choose_le (by positivity)
  refine ⟨Nat.prime_def.mp pr,by omega,low.le,hi.trans ?_⟩
  calc
    2*n = (b^A)^2 * 2^4 := by unfold n; ring
    _ ≤ (b^A)^2 * b^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = b ^ primeExponent A := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm A]; rfl

variable {N : Nat}

def entries (b : Nat) (fees : Fin N → OrbitBudget.Fee) :=
  Finset.univ.filter fun i => (fees i).degree ≤ b

def countLe (b : Nat) (fees : Fin N → OrbitBudget.Fee) := (entries b fees).card

def CountBound (A : Nat) (fees : Fin N → OrbitBudget.Fee) :=
  ∀ b, 2 ≤ b → countLe b fees ≤ b^A

theorem countLe_eq_zero_of_all_gt {fees : Fin N → OrbitBudget.Fee} {b : Nat}
    (high : ∀ i, b < (fees i).degree) : countLe b fees = 0 := by
  simp [countLe,entries,Finset.filter_eq_empty_iff,high]

/-- The degree bound on initial segments implies Hall's condition. -/
theorem type_primes_at (A : Nat) (hA : 1 ≤ A) {N : Nat}
    (fees : Fin N → OrbitBudget.Fee) (count : CountBound A fees) :
    ∃ prime : Fin N → Nat,
      (∀ i, Periods.Prime (prime i) ∧ prime i ≠ 2 ∧ (fees i).degree ≤ prime i ∧
        prime i ≤ (fees i).degree ^ primeExponent A) ∧
        ∀ i j, i ≠ j → prime i ≠ prime j := by
  let choices := fun i => window A (fees i).degree
  have hall (s : Finset (Fin N)) : s.card ≤ (s.biUnion choices).card := by
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact Nat.zero_le _
    obtain ⟨i,mem,maximal⟩ := s.exists_max_image (fun i => (fees i).degree) h
    have sub : s ⊆ entries (fees i).degree fees := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,maximal j hj⟩
    have big := (fees i).minimum.1.1
    exact (Finset.card_le_card sub).trans ((count _ big).trans ((supply hA big).trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem choices mem))))
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  exact ⟨f,fun i => eligible (fees i).minimum.1.1 (mem i),fun _ _ ne e => ne (inj e)⟩

/-- Bounded names for every entry. No distinctness is needed for this part
of Lemma 6.14. -/
theorem bounded_names {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N M K b : Nat} {P : Schedule.Model → ModelBounds.Name M → Prop}
    (total : ∀ T, ∃ z, P T z)
    (cases : ∀ T z, P T z →
      (z.2.1 = 0 ∧ z.2.2 = 0 ∧ T.size ≤ E) ∨
      (5 ≤ z.2.1 ∧ z.2.2 = 0 ∧ Alt T z.2.1 ∧ T.size = Label.order z.2.1) ∨
      (0 < z.2.1 ∧ 2 ≤ z.2.2 ∧ F T.group z.2.1 z.2.2))
    (degree : Degree.DegreeInput F K) (big : 2 ≤ b) (fees : Fin N → OrbitBudget.Fee)
    (eligible : Fin N → Prop)
    (le : ∀ i, eligible i → (fees i).degree ≤ b) :
    ∃ c : Fin N → ModelBounds.Name M,
      (∀ i, eligible i → (c i).2.1 ≤ b ^ K ∧ (c i).2.2 ≤ b ^ K) ∧
        ∀ i, P (fees i).model (c i) := by
  obtain ⟨c, h⟩ := CosetWords.finite_selection (fun i z => P (fees i).model z)
    (fun i => total _)
  refine ⟨c, ?_, h⟩
  intro i hi
  rcases cases _ _ (h i) with ⟨z, w, _⟩ | ⟨d, q, _, order⟩ | ⟨r, q, lie⟩
  · rw [z, w]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hp := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) degree.1
    rw [Nat.pow_one] at hp
    rw [q]
    exact ⟨Nat.le_trans (ModelBounds.alt_degree d order) (Nat.le_trans (le i hi) hp),
      Nat.zero_le _⟩
  exact ModelBounds.rank degree lie r q (le i hi)

/-- Encode each selected entry by both parameters, the row of the
classification list and its level. -/
theorem selected_jobs_count {N q M b K : Nat} {fees : Fin N → OrbitBudget.Fee}
    {level : Fin N → Fin q} {names : Fin N → ModelBounds.Name M}
    {P : Schedule.Model → ModelBounds.Name M → Prop}
    (same : ∀ T U z, P T z → P U z → ∃ f, SimpleQuotients.Epi T.group U.group f)
    (level_unique : ∀ i j, level i = level j →
      ModelList.Equivalent (fees i).model (fees j).model → i = j)
    (chosen : ∀ i, P (fees i).model (names i))
    (bounds : ∀ i, (fees i).degree ≤ b → (names i).2.1 ≤ b ^ K ∧ (names i).2.2 ≤ b ^ K) :
    countLe b fees ≤ (b ^ K + 1) * (b ^ K + 1) * M * q := by
  let I := entries b fees
  let B := Fin (b^K+1)
  have small (i : I) := bounds i (Finset.mem_filter.mp i.property).2
  let name : I → B × B × Fin M × Fin q := fun i =>
    (⟨(names i).2.1,Nat.lt_succ_of_le (small i).1⟩,
     ⟨(names i).2.2,Nat.lt_succ_of_le (small i).2⟩,(names i).1,level i)
  have inj : Function.Injective name := by
    intro i j h
    simp only [name,Prod.mk.injEq] at h
    have e : names i = names j := Prod.ext h.2.2.1 (Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2.1))
    exact Subtype.ext (level_unique _ _ h.2.2.2 (same _ _ _ (chosen i) (e.symm ▸ chosen j)))
  have le := Fintype.card_le_of_injective name inj
  simpa only [B,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,I,countLe,Nat.mul_assoc]
    using le

def modelDegreeExponent (K M : Nat) := (K + 1) + (K + 1) + M
def typeJobExponent (K M : Nat) := modelDegreeExponent K M + 1

theorem scheduled_count_bound {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N q threshold M E K : Nat}
    {P : Schedule.Model → ModelBounds.Name M → Prop}
    (total : ∀ T, ∃ z, P T z)
    (same : ∀ T U z, P T z → P U z → ∃ f, SimpleQuotients.Epi T.group U.group f)
    (cases : ∀ T z, P T z →
      (z.2.1 = 0 ∧ z.2.2 = 0 ∧ T.size ≤ E) ∨
      (5 ≤ z.2.1 ∧ z.2.2 = 0 ∧ Alt T z.2.1 ∧ T.size = Label.order z.2.1) ∨
      (0 < z.2.1 ∧ 2 ≤ z.2.2 ∧ F T.group z.2.1 z.2.2))
    (degree : Degree.DegreeInput F K)
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Fin q)
    (level_unique : ∀ i j, level i = level j →
      ModelList.Equivalent (fees i).model (fees j).model → i = j)
    (qle : q ≤ threshold) (high : ∀ i, threshold < (fees i).degree) :
    CountBound (typeJobExponent K M) fees := by
  intro b hb
  by_cases small : threshold < b
  · obtain ⟨names, bounds, chosen⟩ := bounded_names total cases degree hb fees
      (fun i => (fees i).degree ≤ b) (fun _ h => h)
    have qb : q ≤ b := Nat.le_trans qle (Nat.le_of_lt small)
    calc
      countLe b fees ≤ (b ^ K + 1) * (b ^ K + 1) * M * q :=
        selected_jobs_count same level_unique chosen bounds
      _ ≤ b ^ modelDegreeExponent K M * b := by
        apply Nat.mul_le_mul
        · exact ModelBounds.polynomial hb K M
        · exact qb
      _ = b ^ typeJobExponent K M := by
        unfold typeJobExponent modelDegreeExponent
        rw [Nat.pow_succ]
  · have ble : b ≤ threshold := Nat.le_of_not_gt small
    have zero : countLe b fees = 0 := by
      apply countLe_eq_zero_of_all_gt
      exact fun i => ble.trans_lt (high i)
    rw [zero]
    exact Nat.zero_le _

/-- Lemma 7.1. Distinct odd primes for all scheduled type pairs. The
threshold hypothesis says that every included degree is large enough to
dominate the schedule length. The argument constructs all primes from that bound. -/
theorem scheduled_type_primes {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {N q threshold M E K : Nat}
    (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K)
    (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Fin q)
    (level_unique : ∀ i j, level i = level j →
      ModelList.Equivalent (fees i).model (fees j).model → i = j)
    (qle : q ≤ threshold) (high : ∀ i, threshold < (fees i).degree) :
    ∃ prime : Fin N → Nat,
      (∀ i, Periods.Prime (prime i) ∧ prime i ≠ 2 ∧ (fees i).degree ≤ prime i ∧
        prime i ≤ (fees i).degree ^ primeExponent (typeJobExponent K M)) ∧
        ∀ i j, i ≠ j → prime i ≠ prime j := by
  obtain ⟨P, total, same, cases⟩ := classify
  have hA : 1 ≤ typeJobExponent K M := by
    unfold typeJobExponent
    exact Nat.le_add_left 1 _
  have count := scheduled_count_bound total same cases degree fees level
    level_unique qle high
  exact type_primes_at (typeJobExponent K M) hA fees count

/-- There is one absolute exponent for each supplied 6.14 model/degree
interface. -/
theorem type_primes_exist {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    {M E K : Nat} (classify : ModelBounds.ListInput F Alt M E)
    (degree : Degree.DegreeInput F K) :
    ∃ C : Nat, ∀ {N q threshold : Nat}
      (fees : Fin N → OrbitBudget.Fee) (level : Fin N → Fin q),
      (∀ i j, level i = level j →
        ModelList.Equivalent (fees i).model (fees j).model → i = j) →
      q ≤ threshold → (∀ i, threshold < (fees i).degree) →
      ∃ prime : Fin N → Nat,
        (∀ i, Periods.Prime (prime i) ∧ prime i ≠ 2 ∧ (fees i).degree ≤ prime i ∧
          prime i ≤ (fees i).degree ^ C) ∧
          ∀ i j, i ≠ j → prime i ≠ prime j := by
  refine ⟨primeExponent (typeJobExponent K M), ?_⟩
  intro N q threshold fees level unique qle high
  exact scheduled_type_primes classify degree fees level unique qle high

theorem expand_single_map {α β : Type} (f : α → β) :
    ∀ xs : List α, Catalog.expand xs (fun x => [f x]) = xs.map f
  | [] => rfl
  | x :: xs => by
      change f x :: Catalog.expand xs (fun x => [f x]) = f x :: xs.map f
      rw [expand_single_map f xs]

theorem catalog_up_inj {N : Nat} {i j : Fin N}
    (e : Catalog.up i = Catalog.up j) : i = j :=
  Fin.ext (congrArg (fun z : Fin (N + 1) => z.val) e)

theorem catalog_points_nodup : ∀ N : Nat, (Catalog.points N).Nodup
  | 0 => List.Pairwise.nil
  | N + 1 => by
      unfold Catalog.points
      refine List.Pairwise.cons ?_ ?_
      · intro z hz e
        rw [expand_single_map (Catalog.up (n := N))] at hz
        obtain ⟨i, hi, he⟩ := Sweep.mem_map_cases hz
        have hup : Catalog.up i = ⟨N, Nat.lt_succ_self N⟩ := he.symm.trans e.symm
        have hv : i.val = N := congrArg (fun z : Fin (N + 1) => z.val) hup
        have hlt := i.isLt
        rw [hv] at hlt
        exact (Nat.lt_irrefl N hlt).elim
      · rw [expand_single_map (Catalog.up (n := N))]
        exact (catalog_points_nodup N).map (fun _ _ h => catalog_up_inj h)

end SWP.TypePrimes
