import SWP.S03GroupWords.Schreier.Cosets
import SWP.S03GroupWords.Walk.NormalCore

/-! # Quotient diameters and lifting through an exact sequence -/

namespace SWP.CosetWords

section

open SWP.PositiveWalk SWP SWP.Probability
variable {n a : Nat} (G : FinGroup n)

abbrev diam := diameter G Whole (UnitSub G) (unit_subgroup G)

abbrev subDiam (N : Fin n → Prop) [DecidablePred N] :=
  diameter G N (UnitSub G) (unit_subgroup G)

abbrev quotientDiam (N : Fin n → Prop) [DecidablePred N] (hN : FiniteSubgroup G N) :=
  diameter G Whole N hN

theorem generates_whole (S : Fin a → Fin n) :
    GeneratesSection G Whole (UnitSub G) S ↔ SignedGenerates G S := by
  constructor
  · intro hg g
    obtain ⟨w,h⟩ := hg.2 g trivial
    exact ⟨w,((same_unit G _ _).mp h).symm⟩
  · intro hg
    refine ⟨fun _ => trivial,?_⟩
    intro g _
    obtain ⟨w,h⟩ := hg g
    exact ⟨w,(same_unit G _ _).mpr h.symm⟩

theorem diam_spec (d : Nat) : diam G ≤ d ↔
    ∀ {k : Nat} (S : Fin k → Fin n), SignedGenerates G S → SignedDiameterLe G S d := by
  constructor
  · intro h k S hg
    apply (covers_whole G S d).mp
    exact covers_mono (diameter_covers G Whole (UnitSub G) (unit_subgroup G)
      (whole_subgroup G) S ((generates_whole G S).mpr hg)) h
  · intro h
    apply diameter_le G Whole (UnitSub G) (unit_subgroup G) (whole_subgroup G)
    intro k S hg
    exact (covers_whole G S d).mpr (h S ((generates_whole G S).mp hg))

variable {N : Fin n → Prop} [DecidablePred N] (hN : FiniteSubgroup G N)

theorem quotient_transversal (S : Fin a → Fin n) (hg : SignedGenerates G S) :
    ∃ T : Fin n → SignedWord a, Transversal G S (label G N) T ∧
      ∀ j, (T j).length ≤ quotientDiam G N hN := by
  have hgen : GeneratesSection G Whole N S := by
    refine ⟨fun _ => trivial,?_⟩
    intro x _
    obtain ⟨w,hw⟩ := hg x
    exact ⟨w,by rw [hw]; exact same_refl G hN x⟩
  have hq := diameter_covers G Whole N hN (whole_subgroup G) S hgen
  obtain ⟨U,hu⟩ := finite_selection (fun x w => List.length w ≤ quotientDiam G N hN ∧
    Same G N x (evalWord G S w)) (fun x => hq x trivial)
  let c := label G N
  have hc := label_cosets G hN
  let T := fun j => if j = c G.one then [] else U j
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · change evalWord G S (if c G.one = c G.one then [] else U (c G.one)) = G.one
    rw [ite_eq_left rfl]; rfl
  · intro x
    change c (evalWord G S (if c x = c G.one then [] else U (c x))) = c x
    by_cases hx : c x = c G.one
    · rw [ite_eq_left hx]; exact hx.symm
    · rw [ite_eq_right hx]
      exact ((hc _ _).mpr (hu (c x)).2).symm.trans ((hc _ _).mpr (label_same G hN x)).symm
  · intro j
    unfold T
    by_cases hj : j = c G.one
    · rw [ite_eq_left hj]; exact Nat.zero_le _
    · rw [ite_eq_right hj]; exact (hu j).1

include hN in
/-- A bounded kernel generating list allows a signed word of length k in
the kernel to be lifted at cost at most kb. -/
theorem kernel_lift (S : Fin a → Fin n) {b : Nat}
    (h : GeneratorsAtCost G S N (fun _ => 1) b) :
    ∀ g, N g → ∃ w : SignedWord a, w.length ≤ subDiam G N * b ∧ evalWord G S w = g := by
  obtain ⟨m,D,hd,gen⟩ := h
  let F := fun i => evalWord G S (D i)
  have hf : GeneratesSection G N (UnitSub G) F := by
    refine ⟨fun i => (hd i).1,?_⟩
    intro x hx
    obtain ⟨w,h⟩ := gen x hx
    exact ⟨positiveToSigned w,(same_unit G _ _).mpr ((evalPositive_asSigned G F w).trans h).symm⟩
  have hlen : ∀ i, (D i).length ≤ b := by
    intro i
    rw [← cost_unit]
    exact (hd i).2
  intro g hx
  obtain ⟨w,hw,e⟩ := diameter_covers G N (UnitSub G) (unit_subgroup G) hN F hf g hx
  exact ⟨lift D w, Nat.le_trans (lift_length D hlen w) (Nat.mul_le_mul_right b hw),
    (lift_eval G S D w).trans ((same_unit G _ _).mp e).symm⟩

/-- Normality puts the correction on the right, so the representative
is read before the kernel word. -/
theorem quotient_word (hn : CoreNormal G N) (S : Fin a → Fin n) (hg : SignedGenerates G S) :
    SignedDiameterLe G S (quotientDiam G N hN + (2 * quotientDiam G N hN + 1) * subDiam G N) := by
  obtain ⟨T,ht,hw⟩ := quotient_transversal G hN S hg
  have hc := label_cosets G hN
  have hs := schreier_at_cost G S hg hc ht (fun _ => 1) (b := 1)
    (fun _ => Nat.le_refl _) (w := quotientDiam G N hN) (fun i => by rw [cost_unit]; exact hw i)
  intro g
  let u := T (label G N g)
  let x := evalWord G S u
  have hm : N (G.mul (G.inv x) g) := by
    apply (hn x _).mp
    unfold conjugate
    rw [← G.mul_assoc x, G.mul_inv,G.one_mul]
    exact (hc _ _).mp (ht.2 g).symm
  obtain ⟨v,hv,ev⟩ := kernel_lift G hN S hs _ hm
  refine ⟨u ++ v,?_,?_⟩
  · rw [List.length_append,Nat.mul_comm _ (subDiam G N)]
    exact Nat.add_le_add (hw _) hv
  · rw [eval_append,ev]
    change G.mul x (G.mul (G.inv x) g) = g
    rw [← G.mul_assoc,G.mul_inv,G.one_mul]

theorem diam_quotient_add (hn : CoreNormal G N) :
    diam G ≤ quotientDiam G N hN + (2 * quotientDiam G N hN + 1) * subDiam G N :=
  (diam_spec G _).mpr (fun S hg => quotient_word G hN hn S hg)

theorem two_factors (d q k : Nat) (h : d ≤ q + (2*q+1)*k) :
    1 + 2*d ≤ (1 + 2*q) * (1 + 2*k) := by
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1)
  apply Nat.le_of_eq
  rw [Nat.mul_add 2 q, ← Nat.add_assoc, Nat.add_comm (2*q) 1,
    Nat.mul_left_comm 2 (1+2*q), Nat.mul_add (1+2*q) 1, Nat.mul_one]

theorem diam_quotient (hn : CoreNormal G N) :
    1 + 2 * diam G ≤ (1 + 2 * quotientDiam G N hN) * (1 + 2 * subDiam G N) :=
  two_factors _ _ _ (diam_quotient_add G hN hn)

end

section

open SWP.PositiveWalk SWP
variable {n m a k : Nat} (G : FinGroup n) (Q : FinGroup m)
variable (π : Fin n → Fin m) (mul : ∀ x y, π (G.mul x y) = Q.mul (π x) (π y))
include mul

theorem map_one : π G.one = Q.one := by
  have h := mul G.one G.one
  rw [G.one_mul] at h
  have e := congrArg (Q.mul (Q.inv (π G.one))) h
  rw [← Q.mul_assoc, Q.inv_mul, Q.one_mul] at e
  exact e.symm

theorem map_inv (x : Fin n) : π (G.inv x) = Q.inv (π x) := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [← mul, G.mul_inv, map_one G Q π mul]

theorem map_eval (S : Fin a → Fin n) (T : Fin a → Fin m)
    (he : ∀ i, π (S i) = T i) (u : SignedWord a) :
    π (evalWord G S u) = evalWord Q T u := by
  induction u with
  | nil => exact map_one G Q π mul
  | cons l u ih =>
    obtain ⟨i,s⟩ := l
    have hl : π (evalLetter G S (i,s)) = evalLetter Q T (i,s) := by
      cases s with
      | true => exact he i
      | false => exact (map_inv G Q π mul _).trans (congrArg Q.inv (he i))
    rw [evalWord_cons,evalWord_cons,mul,hl,ih]

theorem map_same {N : Fin n → Prop} (ker : ∀ x, N x ↔ π x = Q.one) (x y : Fin n) :
    Same G N x y ↔ π x = π y := by
  unfold Same
  refine (ker _).trans ?_
  rw [mul,map_inv G Q π mul]
  exact same_unit Q (π x) (π y)

/-- The coset metric agrees with the metric on the image group. -/
theorem image_diam {N : Fin n → Prop} {U : Fin m → Prop}
    [DecidablePred N] [DecidablePred U]
    (hN : FiniteSubgroup G N) (hU : FiniteSubgroup Q U)
    (ker : ∀ x, N x ↔ π x = Q.one) (ran : ∀ y, U y ↔ ∃ x, π x = y) :
    quotientDiam G N hN = subDiam Q U := by
  have key : ∀ {b : Nat} (S : Fin b → Fin n) (T : Fin b → Fin m),
      (∀ i, π (S i) = T i) → ∀ x w,
      Same G N x (evalWord G S w) ↔ Same Q (UnitSub Q) (π x) (evalWord Q T w) := by
    intro b S T he x w
    refine (map_same G Q π mul ker _ _).trans (Iff.trans ?_ (same_unit Q _ _).symm)
    rw [map_eval G Q π mul S T he]
  apply Nat.le_antisymm
  · apply diameter_le G Whole N hN (whole_subgroup G)
    intro b S hg
    let T := fun i => π (S i)
    have h := key S T (fun _ => rfl)
    have ht : GeneratesSection Q U (UnitSub Q) T := by
      refine ⟨fun i => (ran _).mpr ⟨S i,rfl⟩,?_⟩
      intro y hy
      obtain ⟨x,rfl⟩ := (ran _).mp hy
      obtain ⟨u,hu⟩ := hg.2 x trivial
      exact ⟨u,(h x u).mp hu⟩
    intro x _
    obtain ⟨u,hu,e⟩ := diameter_covers Q U (UnitSub Q) (unit_subgroup Q) hU T ht
      (π x) ((ran _).mpr ⟨x,rfl⟩)
    exact ⟨u,hu,(h x u).mpr e⟩
  · apply diameter_le Q U (UnitSub Q) (unit_subgroup Q) hU
    intro b T ht
    obtain ⟨S,he⟩ := finite_selection (fun i x => π x = T i) (fun i => (ran _).mp (ht.1 i))
    have h := key S T he
    have hg : GeneratesSection G Whole N S := by
      refine ⟨fun _ => trivial,?_⟩
      intro x _
      obtain ⟨u,hu⟩ := ht.2 (π x) ((ran _).mpr ⟨x,rfl⟩)
      exact ⟨u,(h x u).mpr hu⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (ran _).mp hy
    obtain ⟨u,hu,e⟩ := diameter_covers G Whole N hN (whole_subgroup G) S hg x trivial
    exact ⟨u,hu,(h x u).mp e⟩

theorem kernel_normal :
    FiniteSubgroup G (fun x => π x = Q.one) ∧ CoreNormal G (fun x => π x = Q.one) := by
  refine ⟨⟨map_one G Q π mul,?_,?_⟩,?_⟩
  · intro x y hx hy
    rw [mul,hx,hy,Q.one_mul]
  · intro x hx
    rw [map_inv G Q π mul,hx,inv_one]
  · intro g x
    change π (G.mul (G.mul g x) (G.inv g)) = Q.one ↔ π x = Q.one
    rw [mul,mul,map_inv G Q π mul]
    constructor
    · intro h
      have e := congrArg (fun z => Q.mul (Q.inv (π g)) (Q.mul z (π g))) h
      change Q.mul (Q.inv (π g)) (Q.mul (Q.mul (Q.mul (π g) (π x)) (Q.inv (π g))) (π g)) =
        Q.mul (Q.inv (π g)) (Q.mul Q.one (π g)) at e
      rwa [Q.mul_assoc _ (Q.inv (π g)), Q.inv_mul, Q.mul_one, ← Q.mul_assoc, Q.inv_mul,
        Q.one_mul, Q.one_mul, Q.inv_mul] at e
    · intro h
      rw [h,Q.mul_one,Q.mul_inv]

/-- The same inequality on any three group tables in a short exact sequence.
Neither normality nor decidability of membership is an additional input. -/
theorem diam_exact_sequence (onto : ∀ y, ∃ x, π x = y)
    (K : FinGroup k) (ι : Fin k → Fin n)
    (inc : ∀ x y, ι (K.mul x y) = G.mul (ι x) (ι y))
    (inj : ∀ x y, ι x = ι y → x = y)
    (exactness : ∀ x, π x = Q.one ↔ ∃ y, ι y = x) :
    1 + 2 * diam G ≤ (1 + 2 * diam Q) * (1 + 2 * diam K) := by
  obtain ⟨hN,hn⟩ := kernel_normal G Q π mul
  have quot := image_diam G Q π mul hN (whole_subgroup Q) (fun _ => Iff.rfl)
    (fun y => ⟨fun _ => onto y,fun _ => trivial⟩)
  have sub := image_diam K G ι inc (unit_subgroup K) hN (by
    intro x
    change x = K.one ↔ ι x = G.one
    rw [← map_one K G ι inc]
    exact ⟨congrArg ι,inj x K.one⟩) exactness
  have h := diam_quotient G hN hn
  rw [quot,← sub] at h
  exact h

end

end SWP.CosetWords
