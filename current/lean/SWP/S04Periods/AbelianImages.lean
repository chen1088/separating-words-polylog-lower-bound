import SWP.S04Periods.AbelianCoefficients
import SWP.Foundations.Mathlib.Algebra

/-! # Corollary 4.6. One collision for all abelian images

Two masks have the same cardinality and residues by the finite pigeonhole
principle. Removing their intersection gives disjoint records.
-/

namespace SWP.Abelian

open SWP.PositiveWalk

/-! ## The factorial scaling of abelian images -/

abbrev fact := Nat.factorial

theorem fact_pos (n : Nat) : 0 < fact n := Nat.factorial_pos n

theorem scale_fact_conjSeq {n k : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {A : Type} {H : AddGroup A} (actF : FiniteAction G k)
    (hK : SubgroupP G K) (φ : MapHom G K A H) (x : Fin n)
    (hxnorm : ∀ y, K y → K (conjBy G x y))
    {z : Fin n} (hz : K z) :
    ∀ t : Nat, H.scale (fact k) (conjSeq φ x z t) = H.zero := by
  intro t
  unfold conjSeq
  rw [fact, ← period_eq_factorial]
  exact map_period_zero actF hK φ (subgroup_conjPow_mem hxnorm hz t)

/-! ## Residues of the recurrence coefficients -/

noncomputable def residue (k j t : Nat) : Nat :=
  (coefficient k j t % (fact k : ℤ)).toNat

private theorem reduce_smul {A : Type} [AddCommGroup A] (k j t : Nat) (u : A)
    (kill : fact k • u = 0) : coefficient k j t • u = residue k j t • u := by
  let c := coefficient k j t
  let d : ℤ := fact k
  have pos : 0 < d := by have := fact_pos k; unfold d; omega
  have h : d • u = 0 := by simpa [d] using kill
  have eq := congrArg (fun a : ℤ => a • u) (Int.emod_add_mul_ediv c d)
  rw [add_smul, mul_comm, mul_smul, h, smul_zero, add_zero] at eq
  rw [← natCast_zsmul, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  exact eq.symm

def rem (m a : Nat) := a % m

theorem rem_spec (m a : Nat) (hm : 1 ≤ m) :
    rem m a < m ∧ ∃ q, a = rem m a + q * m :=
  ⟨Nat.mod_lt _ hm, a / m, by rw [Nat.mul_comm, rem, Nat.mod_add_div]⟩

/-! ## Finite sums over index lists -/

section SumList
variable {A : Type} (H : AddGroup A)

def sumList : List Nat → (Nat → A) → A
  | [], _ => H.zero
  | i :: t, u => H.add (u i) (sumList t u)

theorem sumList_nil (u : Nat → A) : sumList H [] u = H.zero := rfl

theorem sumList_cons (i : Nat) (t : List Nat) (u : Nat → A) :
    sumList H (i :: t) u = H.add (u i) (sumList H t u) := rfl

theorem sumList_congr (l : List Nat) {u v : Nat → A}
    (h : ∀ i : Nat, u i = v i) : sumList H l u = sumList H l v := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    show H.add (u i) (sumList H t u) = H.add (v i) (sumList H t v)
    rw [h i, ih]

def sumNatList (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: t => c i + sumNatList c t

theorem scale_rem_eq {m : Nat} (hm : 1 ≤ m) {a b : Nat}
    (h : rem m a = rem m b) {x : A} (hkill : H.scale m x = H.zero) :
    H.scale a x = H.scale b x := by
  obtain ⟨_, qa, hqa⟩ := rem_spec m a hm
  obtain ⟨_, qb, hqb⟩ := rem_spec m b hm
  rw [hqa, hqb, H.scale_add, H.scale_add, h, H.scale_mul, H.scale_mul,
    hkill, H.scale_zero, H.scale_zero]

end SumList

/-! ## Equal records imply equal sums -/

theorem equal_records_sums {n k : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {A : Type} {H : AddGroup A}
    (actF : FiniteAction G k) (hK : SubgroupP G K)
    (φ : MapHom G K A H) (x : Fin n)
    (hxnorm : ∀ y, K y → K (conjBy G x y))
    (z : Fin n) (hz : K z) (hk : 2 ≤ k)
    (I J : List Nat)
    (hcongr : ∀ j : Fin (polyRecOrder k),
      rem (fact k) (sumNatList
          (fun i => residue k j i) I) =
        rem (fact k) (sumNatList
          (fun i => residue k j i) J)) :
    sumList H I (conjSeq φ x z) = sumList H J (conjSeq φ x z) := by
  let _ := H
  have kill := scale_fact_conjSeq actF hK φ x hxnorm hz
  have repr (L : List Nat) : sumList H L (conjSeq φ x z) =
      ∑ j : Fin (polyRecOrder k), sumNatList (fun i => residue k j i) L • conjSeq φ x z j := by
    induction L with
    | nil => simp [sumList, sumNatList]; rfl
    | cons i l ih =>
      rw [sumList, ih, universal_coefficients actF hK φ x hxnorm z hz hk i]
      change (∑ j : Fin (polyRecOrder k), coefficient k j i • conjSeq φ x z j) + _ = _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [sumNatList, add_smul, reduce_smul k j i _ (kill j)]
  rw [repr I, repr J]
  exact Finset.sum_congr rfl fun j _ => scale_rem_eq H
    (Nat.succ_le_of_lt (fact_pos k)) (hcongr j) (kill j)

def ones : List Bool → Nat
  | [] => 0
  | true :: t => ones t + 1
  | false :: t => ones t

theorem ones_le_length (S : List Bool) : ones S ≤ S.length := by
  induction S with
  | nil => exact le_rfl
  | cons b S ih => cases b <;> simp [ones] <;> omega

def maskSumNat (c : Nat → Nat) (i : Nat) : List Bool → Nat
  | [] => 0
  | true :: t => c i + maskSumNat c (i + 1) t
  | false :: t => maskSumNat c (i + 1) t

def maskList (i : Nat) : List Bool → List Nat
  | [] => []
  | true :: t => i :: maskList (i + 1) t
  | false :: t => maskList (i + 1) t

theorem maskList_length (i : Nat) : ∀ S : List Bool,
    (maskList i S).length = ones S := by
  intro S
  induction S generalizing i with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      show (maskList (i + 1) t).length = ones t
      exact ih (i + 1)
    | true =>
      show (i :: maskList (i + 1) t).length = ones t + 1
      show (maskList (i + 1) t).length + 1 = ones t + 1
      rw [ih (i + 1)]

theorem maskList_bounds (S : List Bool) (i x : Nat) (hx : x ∈ maskList i S) :
    i ≤ x ∧ x < i + S.length := by
  induction S generalizing i with
  | nil => cases hx
  | cons b S ih =>
    have h : x = i ∨ x ∈ maskList (i + 1) S := by
      cases b
      · exact .inr hx
      · exact List.mem_cons.mp hx
    rw [List.length_cons]
    rcases h with rfl | h
    · omega
    · have := ih (i + 1) h
      omega

theorem maskList_ordered (S : List Bool) (i : Nat) :
    (maskList i S).Pairwise (· < ·) := by
  induction S generalizing i with
  | nil => exact .nil
  | cons b S ih =>
    cases b
    · exact ih (i + 1)
    · exact .cons (fun x hx => (maskList_bounds S (i + 1) x hx).1) (ih (i + 1))

theorem maskList_nodup (S : List Bool) : (maskList 0 S).Nodup :=
  (maskList_ordered S 0).imp Nat.ne_of_lt

theorem maskList_successor (R : List Bool) (j) :
    maskList (j+1) R = (maskList j R).map Nat.succ := by
  induction R generalizing j with
  | nil => rfl
  | cons b R ih =>
    cases b
    · exact ih (j+1)
    · exact congrArg (List.cons (j+1)) (ih (j+1))

theorem maskSumNat_maskList (c : Nat → Nat) (i : Nat) :
    ∀ S : List Bool, maskSumNat c i S = sumNatList c (maskList i S) := by
  intro S
  induction S generalizing i with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      show maskSumNat c (i + 1) t = sumNatList c (maskList (i + 1) t)
      exact ih (i + 1)
    | true =>
      show c i + maskSumNat c (i + 1) t =
        c i + sumNatList c (maskList (i + 1) t)
      rw [ih (i + 1)]

/-! ## Colliding masks

There are at most (recordLen k + 1) choices of weight and k! choices per
recurrence coefficient. A record is an element of this product of finite
types, so no positional encoding or enumeration of masks is necessary.
-/

def recordLen (k : Nat) : Nat := 4 * polyRecOrder k * k * k

theorem recordLen_eq (k : Nat) :
    recordLen k = 4 * (polyRecOrder k * k * k) := by
  simp only [recordLen, Nat.mul_assoc]

theorem pigeonhole_bound (k : Nat) (hk : 2 ≤ k) :
    (recordLen k + 1) * (fact k) ^ (polyRecOrder k) < 2 ^ recordLen k := by
  let x := polyRecOrder k * k * k
  have hx : 2 ≤ x := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (polyRecOrder_pos hk) hk) hk
    exact le_trans (by decide : 2 ≤ 1*2*2) h
  have digits : fact k ^ polyRecOrder k ≤ 2 ^ x := by
    have hf : fact k ≤ (2^k)^k :=
      (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
    have h := Nat.pow_le_pow_left hf (polyRecOrder k)
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc k k, Nat.mul_comm (k*k), ← Nat.mul_assoc] at h
    exact h
  have weights : 4*x + 1 < 2^(3*x) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show x+1+2 ≤ 3*x by omega))
    rw [Nat.pow_add _ (x+1)]
    have h := Nat.lt_two_pow_self (n:=x+1)
    omega
  rw [recordLen_eq]
  change (4*x+1) * _ < 2^(4*x)
  have h := (Nat.mul_lt_mul_of_pos_right weights (Nat.pow_pos (fact_pos k)
    (n:=polyRecOrder k))).trans_le (Nat.mul_le_mul_left _ digits)
  rw [← Nat.pow_add, show 3*x+x = 4*x by omega] at h
  exact h

theorem mask_collision (k : Nat) (hk : 2 ≤ k) :
    ∃ S T : List Bool, S.length = recordLen k ∧ T.length = recordLen k ∧
      S ≠ T ∧ ones S = ones T ∧
      ∀ j : Fin (polyRecOrder k),
        rem (fact k) (maskSumNat (fun i => residue k j i) 0 S) =
        rem (fact k) (maskSumNat (fun i => residue k j i) 0 T) := by
  let code (f : Fin (recordLen k) → Bool) :
      Fin (recordLen k + 1) × (Fin (polyRecOrder k) → Fin (fact k)) :=
    ⟨⟨ones (List.ofFn f), Nat.lt_succ_of_le (by simpa using ones_le_length (List.ofFn f))⟩,
      fun j => ⟨rem (fact k) (maskSumNat
        (fun i => residue k j i) 0 (List.ofFn f)),
        Nat.mod_lt _ (fact_pos k)⟩⟩
  obtain ⟨f,g,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    simpa [Fintype.card_fun] using pigeonhole_bound k hk)
  exact ⟨List.ofFn f,List.ofFn g,List.length_ofFn,List.length_ofFn,
    fun h => ne (List.ofFn_injective h), congrArg (fun t => t.1.val) e,
    fun j => congrArg (fun t => (t.2 j).val) e⟩

def maskAnd (S : List Bool) : List Bool → List Bool
  | [] => []
  | c :: t =>
      match S with
      | [] => []
      | true :: s => c :: maskAnd s t
      | false :: s => false :: maskAnd s t

def maskDiff (S : List Bool) : List Bool → List Bool
  | [] => S
  | c :: t =>
      match S with
      | [] => []
      | true :: s => (!c) :: maskDiff s t
      | false :: s => false :: maskDiff s t

theorem ones_maskAnd_maskDiff (S T : List Bool) :
    ones S = ones (maskAnd S T) + ones (maskDiff S T) := by
  induction S generalizing T with
  | nil => cases T <;> rfl
  | cons b S ih =>
    cases T with
    | nil => simp [maskAnd, maskDiff, ones]
    | cons c T =>
      specialize ih T
      cases b <;> cases c <;> simp [maskAnd,maskDiff,ones] <;> omega

theorem maskSumNat_split (c : Nat → Nat) (i : Nat) (S T : List Bool) :
    maskSumNat c i S =
      maskSumNat c i (maskAnd S T) + maskSumNat c i (maskDiff S T) := by
  induction S generalizing i T with
  | nil => cases T <;> rfl
  | cons b S ih =>
    cases T with
    | nil => simp [maskAnd,maskDiff,maskSumNat]
    | cons d T =>
      specialize ih (i+1) T
      cases b <;> cases d <;> simp [maskAnd,maskDiff,maskSumNat] <;> omega

theorem maskAnd_comm (S T : List Bool) : maskAnd S T = maskAnd T S := by
  induction S generalizing T with
  | nil => cases T <;> rfl
  | cons b S ih =>
    cases T with
    | nil => rfl
    | cons c T => cases b <;> cases c <;> simp [maskAnd,ih T]

theorem eq_of_maskDiff_zero (S T : List Bool) (len : S.length = T.length)
    (h : ones (maskDiff S T) = 0) (h' : ones (maskDiff T S) = 0) : S = T := by
  induction S generalizing T with
  | nil => simpa using len.symm
  | cons b S ih =>
    cases T with
    | nil => simp at len
    | cons c T =>
      specialize ih (T:=T) (Nat.succ.inj len)
      cases b <;> cases c <;> simp [maskDiff,ones] at h h' ⊢ <;> exact ih h h'

theorem maskAnd_maskDiff_disjoint (S T : List Bool) :
    ones (maskAnd (maskDiff S T) (maskDiff T S)) = 0 := by
  induction S generalizing T with
  | nil => cases T <;> rfl
  | cons b S ih =>
    cases T with
    | nil => rfl
    | cons c T => cases b <;> cases c <;> simp [maskDiff,maskAnd,ones,ih T]

theorem maskDiff_length (S T : List Bool) : (maskDiff S T).length = S.length := by
  induction S generalizing T with
  | nil => cases T <;> rfl
  | cons b S ih =>
    cases T with
    | nil => rfl
    | cons c T => cases b <;> simp [maskDiff,ih T]

/-! ## Period shifts of abelian sequences -/

theorem disjoint_record_split (k : Nat) (hk : 2 ≤ k) :
    ∃ A B : List Bool, A.length = recordLen k ∧ B.length = recordLen k ∧
      1 ≤ ones A ∧ ones A = ones B ∧
      ones (maskAnd A B) = 0 ∧
      ∀ j : Fin (polyRecOrder k),
        rem (fact k) (maskSumNat
            (fun i => residue k j i) 0 A) =
          rem (fact k) (maskSumNat
            (fun i => residue k j i) 0 B) := by
  obtain ⟨S, T, hS, hT, hne, hones, hdigits⟩ := mask_collision k hk
  have len := hS.trans hT.symm
  have eq : ones (maskDiff S T) = ones (maskDiff T S) := by
    rw [ones_maskAnd_maskDiff S T, ones_maskAnd_maskDiff T S, maskAnd_comm T S] at hones
    exact Nat.add_left_cancel hones
  have pos : 1 ≤ ones (maskDiff S T) := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hne (eq_of_maskDiff_zero S T len h (eq.symm.trans h))
  refine ⟨maskDiff S T, maskDiff T S, (maskDiff_length _ _).trans hS,
    (maskDiff_length _ _).trans hT, pos, eq, maskAnd_maskDiff_disjoint _ _, ?_⟩
  intro j
  have h := hdigits j
  rw [maskSumNat_split _ _ S T, maskSumNat_split _ _ T S, maskAnd_comm T S] at h
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h

theorem maskList_disjoint {S T : List Bool} (h : ones (maskAnd S T) = 0)
    (i : Nat) : List.Disjoint (maskList i S) (maskList i T) := by
  induction S generalizing T i with
  | nil => exact List.disjoint_nil_left _
  | cons b S ih =>
    cases T with
    | nil => exact List.disjoint_nil_right _
    | cons c T =>
      have fresh (U) : i ∉ maskList (i + 1) U :=
        fun e => (Nat.lt_irrefl i) (maskList_bounds U (i+1) i e).1
      cases b <;> cases c
      · exact ih h (i+1)
      · exact List.disjoint_cons_right.mpr ⟨fresh S, ih h (i+1)⟩
      · exact List.disjoint_cons_left.mpr ⟨fresh T, ih h (i+1)⟩
      · simp [ones, maskAnd] at h

theorem sumList_map {A : Type} {H : AddGroup A} (g : Nat → Nat)
    (L : List Nat) (u : Nat → A) :
    sumList H (L.map g) u = sumList H L (fun i => u (g i)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih]

/-- One pair of index sets works simultaneously for all abelian images. -/
def AllEqual (k : Nat) (I J : List Nat) :=
  ∀ {n} {G : FinGroup n} {K : Fin n → Prop} {A : Type} {H : AddGroup A},
    FiniteAction G k → SubgroupP G K → ∀ (φ : MapHom G K A H) (x : Fin n),
    (∀ y, K y → K (conjBy G x y)) → ∀ z, K z →
      sumList H I (conjSeq φ x z) = sumList H J (conjSeq φ x z)

variable {k : Nat} {R T : List Bool}

/-- Remove an unused initial index by moving the argument back one step.
The period lets us do this with a nonnegative power in the normalizer. -/
theorem AllEqual.skip
    (w : AllEqual k (maskList 0 (false::R)) (maskList 0 (false::T))) :
    AllEqual k (maskList 0 R) (maskList 0 T) := by
  intro n G K A H F hK φ x norm z hz
  have hz' := subgroup_conjPow_mem norm hz (period k - 1)
  have eq := w F hK φ x norm _ hz'
  rw [maskList, maskList, maskList_successor, maskList_successor,
    sumList_map, sumList_map] at eq
  have shift (j : Nat) : conjSeq φ x (conjPow G x (period k - 1) z) (j+1) =
      conjSeq φ x z j := by
    unfold conjSeq
    rw [← conjPow_add, Nat.add_assoc, Nat.add_sub_of_le (period_pos k), conjPow_add]
    simp only [conjPow, powG_period F, conjBy_one]
  simpa only [shift] using eq

/-- Boolean supports preserve distinctness, order and a common index bound. -/
structure Normalized (k : Nat) (R T : List Bool) : Prop where
  first : ∃ R' T', R = true::R' ∧ T = false::T'
  length : R.length = T.length
  bound : R.length ≤ recordLen k
  same : ones R = ones T
  apart : ones (maskAnd R T) = 0
  sums : AllEqual k (maskList 0 R) (maskList 0 T)

private theorem trim (len : R.length = T.length) (fit : R.length ≤ recordLen k)
    (live : 1 ≤ ones R) (same : ones R = ones T) (apart : ones (maskAnd R T) = 0)
    (sums : AllEqual k (maskList 0 R) (maskList 0 T)) : ∃ U V, Normalized k U V := by
  induction R generalizing T with
  | nil => cases live
  | cons a R ih =>
    cases T with
    | nil => simp at len
    | cons b T =>
      cases a <;> cases b
      · exact ih (Nat.succ.inj len) ((Nat.le_succ _).trans fit) live same apart sums.skip
      · refine ⟨_, _, ⟨_, _, rfl, rfl⟩, len.symm, len ▸ fit, same.symm, ?_, ?_⟩
        · rwa [maskAnd_comm]
        · intro n G K A H F hK φ x norm z hz
          exact (sums F hK φ x norm z hz).symm
      · exact ⟨_, _, ⟨_, _, rfl, rfl⟩, len, fit, same, apart, sums⟩
      · simp [maskAnd, ones] at apart

theorem equal_masks (hk : 2 ≤ k) :
    ∃ R T : List Bool, R.length = recordLen k ∧ T.length = recordLen k ∧
      1 ≤ ones R ∧ ones R = ones T ∧ ones (maskAnd R T) = 0 ∧
      AllEqual k (maskList 0 R) (maskList 0 T) := by
  obtain ⟨R, T, r, t, live, same, apart, records⟩ := disjoint_record_split k hk
  refine ⟨R, T, r, t, live, same, apart, ?_⟩
  intro n G K A H F hK φ x norm z hz
  apply equal_records_sums F hK φ x norm z hz hk
  intro j
  simpa only [maskSumNat_maskList] using records j

theorem normalized_masks (hk : 2 ≤ k) : ∃ R T, Normalized k R T := by
  obtain ⟨R, T, r, t, live, same, apart, h⟩ := equal_masks hk
  exact trim (r.trans t.symm) r.le live same apart h

/-- Corollary 4.6. Both lists represent sets and have the same cardinality. -/
theorem all_abelian_uniform (k : Nat) (hk : 2 ≤ k) :
    ∃ I J : List Nat, I.Nodup ∧ J.Nodup ∧ I.length = J.length ∧
      (∀ i ∈ I, i < recordLen k) ∧ (∀ i ∈ J, i < recordLen k) ∧
      I.Disjoint J ∧ 0 ∈ I ∧ AllEqual k I J := by
  obtain ⟨R,T,w⟩ := normalized_masks hk
  refine ⟨maskList 0 R, maskList 0 T, maskList_nodup R, maskList_nodup T, ?_, ?_, ?_,
    maskList_disjoint w.apart 0, ?_, w.sums⟩
  · rw [maskList_length, maskList_length, w.same]
  · intro i hi
    exact (maskList_bounds R 0 i hi).2.trans_le (by simpa using w.bound)
  · intro i hi
    exact (maskList_bounds T 0 i hi).2.trans_le (by simpa [← w.length] using w.bound)
  · obtain ⟨_, _, rfl, _⟩ := w.first
    exact List.Mem.head _

theorem powG_powG {n : Nat} {G : FinGroup n} (x : Fin n) :
    ∀ (t i : Nat), powG G (powG G x t) i = powG G x (t * i) := by
  intro t i
  induction i with
  | zero =>
    rw [powG_zero, Nat.mul_zero]
    exact (powG_zero G x).symm
  | succ i ih =>
    rw [powG_succ, ih, ← powG_add, Nat.mul_succ]

theorem conjBy_powG_mem {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {x : Fin n} (hxnorm : ∀ y, K y → K (conjBy G x y)) :
    ∀ (t : Nat) (y : Fin n), K y → K (conjBy G (powG G x t) y) := by
  intro t
  induction t with
  | zero =>
    intro y hy
    rw [powG_zero, conjBy_one]
    exact hy
  | succ t ih =>
    intro y hy
    rw [powG_succ, conjBy_comp]
    exact ih (conjBy G x y) (hxnorm y hy)

end SWP.Abelian

/-! # Size of the common collision records -/

namespace SWP.OrbitCollision

open SWP.Abelian

theorem sumI_le_square (m : Nat) : sumI m ≤ m * m := by
  calc
    sumI m ≤ ∑ _ ∈ Finset.range m, m :=
      Finset.sum_le_sum fun _ hi => Finset.mem_range.mp hi
    _ = _ := by simp

theorem polyRecOrder_le_five (k : Nat) : polyRecOrder k ≤ k ^ 5 := by
  unfold polyRecOrder
  exact (Nat.mul_le_mul_left k (sumI_le_square (k * k))).trans (le_of_eq (by ring))

theorem recordLen_le_four_pow_seven (k : Nat) : recordLen k ≤ 4 * k ^ 7 := by
  calc
    recordLen k ≤ 4 * k^5 * k * k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polyRecOrder_le_five k)))
    _ = _ := by ring

end SWP.OrbitCollision
