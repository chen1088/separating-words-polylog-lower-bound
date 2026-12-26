import SWP.S02Identities.FullGrowth
import SWP.S03GroupWords.Walk.EscapeMass

/-!
# Finite data for normal-core descent
-/

namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- A predicate carrying the group operations needed for an intersection of
finite conjugated subgroups. -/
def FiniteSubgroup (G : FinGroup n) (U : Fin n → Prop) : Prop :=
  U G.one ∧ (∀ x y, U x → U y → U (G.mul x y)) ∧
    (∀ x, U x → U (G.inv x))

theorem conjugate_identity (G : FinGroup n) (u : Fin n) :
    conjugate G u G.one = G.one := by
  unfold conjugate
  rw [G.mul_one, G.mul_inv]

theorem conjugate_product (G : FinGroup n) (s x y : Fin n) :
    conjugate G s (G.mul x y) = G.mul (conjugate G s x) (conjugate G s y) := by
  simp only [conjugate, G.mul_assoc]
  rw [← G.mul_assoc (G.inv s) s (G.mul y (G.inv s)), G.inv_mul, G.one_mul]

theorem conjugate_inverse (G : FinGroup n) (s x : Fin n) :
    conjugate G s (G.inv x) = G.inv (conjugate G s x) := by
  symm
  apply inv_eq_of_mul_eq_one G
  rw [← conjugate_product, G.mul_inv, conjugate_identity]

theorem core_subgroup (G : FinGroup n) (U I : Fin n → Prop)
    (hU : FiniteSubgroup G U) (bs : List (Fin n))
    (hc : IntersectionCore G U I bs) : FiniteSubgroup G I := by
  refine ⟨?_, ?_, ?_⟩
  · apply (hc G.one).mpr
    intro b hb
    rw [conjugate_identity]
    exact hU.1
  · intro x y hx hy
    apply (hc (G.mul x y)).mpr
    intro b hb
    rw [conjugate_product]
    exact hU.2.1 _ _ ((hc x).mp hx b hb) ((hc y).mp hy b hb)
  · intro x hx
    apply (hc (G.inv x)).mpr
    intro b hb
    rw [conjugate_inverse]
    exact hU.2.2 _ ((hc x).mp hx b hb)

theorem conjugate_one (G : FinGroup n) (x : Fin n) :
    conjugate G G.one x = x := by
  unfold conjugate
  rw [G.one_mul, inv_one, G.mul_one]

theorem core_sub_of_one (G : FinGroup n) (U I : Fin n → Prop)
    (bs : List (Fin n)) (hb : G.one ∈ bs)
    (hc : IntersectionCore G U I bs) : ∀ x, I x → U x := by
  intro x hx
  have h := (hc x).mp hx G.one hb
  change U (G.mul (G.mul G.one x) (G.inv G.one)) at h
  rw [G.one_mul, inv_one, G.mul_one] at h
  exact h

theorem initial_core (G : FinGroup n) (U : Fin n → Prop) :
    IntersectionCore G U U [G.one] := by
  intro x
  constructor
  · intro hx b hb
    cases hb with
    | head =>
      rw [conjugate_one]
      exact hx
    | tail _ hb => cases hb
  · intro hall
    have h := hall G.one (List.Mem.head _)
    change U (conjugate G G.one x) at h
    rwa [conjugate_one] at h

theorem word_eval_append (G : FinGroup n) (S : Fin a → Fin n)
    (u v : PositiveWord a) :
    evalPositive G S (u ++ v) = G.mul (evalPositive G S u) (evalPositive G S v) := by
  induction u with
  | nil =>
      change evalPositive G S v = G.mul G.one (evalPositive G S v)
      rw [G.one_mul]
  | cons i u ih =>
      change G.mul (S i) (evalPositive G S (u ++ v)) =
        G.mul (G.mul (S i) (evalPositive G S u)) (evalPositive G S v)
      rw [ih, G.mul_assoc]

/-!
## One strict prefix intersection cut
-/

theorem mem_map_intro {A B : Type} {x : A} {xs : List A}
    (h : x ∈ xs) (f : A → B) : f x ∈ xs.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail _ ih

theorem mem_append_left {A : Type} {x : A} {xs ys : List A}
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact List.Mem.head _
  | tail b _ ih => exact List.Mem.tail b ih

theorem mem_append_right {A : Type} (xs : List A)
    {ys : List A} {x : A} (h : x ∈ ys) : x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons a tail ih => exact List.Mem.tail a ih

/-- Every new prefix has the expected group value. -/
theorem nextWord_value (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (u : PositiveWord a) :
    evalPositive G S (u ++ [i]) = G.mul (evalPositive G S u) (S i) := by
  calc
    evalPositive G S (u ++ [i]) =
        G.mul (evalPositive G S u) (evalPositive G S [i]) := word_eval_append G S u [i]
    _ = G.mul (evalPositive G S u) (S i) := by
      change G.mul (evalPositive G S u) (G.mul (S i) G.one) = _
      rw [G.mul_one]

/-!
## Cardinality of a strict core cut

A proper subgroup has at most half the elements of the ambient group.
Translate a coset to compare its size with that of the subgroup.
-/

/-- Finite cardinality of a decidable predicate, in the same natural-weight
convention already used for the probability layer. -/
def coreCard {n : Nat} (I : Fin n → Prop) [DecidablePred I] : Nat :=
  sumFin n (fun x => if I x then 1 else 0)

/-- Left translation preserves the number of specified members. -/
theorem coreCard_translate (G : FinGroup n) (I : Fin n → Prop)
    [DecidablePred I] (g : Fin n) :
    sumFin n (fun h => if I (G.mul g h) then 1 else 0) = coreCard I := by
  unfold coreCard
  exact sumFin_bijection (mulLeftBij G g)
    (fun x => if I x then 1 else 0)

section
variable {n : Nat}

def coreOutside (I J : Fin n → Prop) [DecidablePred I] [DecidablePred J]
    (x : Fin n) : Nat := (if I x then 1 else 0) - (if J x then 1 else 0)

private theorem part_sum (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hsub : ∀ x, J x → I x) (x : Fin n) :
    (if J x then 1 else 0) + coreOutside I J x = if I x then 1 else 0 := by
  unfold coreOutside
  by_cases hj : J x
  · have hi := hsub x hj
    rw [ite_eq_left hj, ite_eq_left hi, Nat.sub_self, Nat.add_zero]
  · rw [ite_eq_right hj, Nat.sub_zero, Nat.zero_add]

theorem coreCard_partition (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hsub : ∀ x, J x → I x) :
    coreCard J + sumFin n (coreOutside I J) = coreCard I := by
  unfold coreCard
  rw [← sumFin_add]
  exact sumFin_congr (part_sum I J hsub)

/-- This counts one translated copy of the entire parent complement. -/
def translatedOutside (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J] (x : Fin n) : Nat :=
  sumFin n (fun h => if I (G.mul x h) ∧ ¬ J (G.mul x h) then 1 else 0)

/-- Strictness makes a left translate miss its child. -/
theorem translate_child_disjoint (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hI : FiniteSubgroup G I) (hJ : FiniteSubgroup G J)
    (hsub : ∀ h, J h → I h) (x : Fin n) (hx : I x) (hxnot : ¬ J x) :
    ∀ h, J h → I (G.mul x h) ∧ ¬ J (G.mul x h) := by
  intro h hh
  constructor
  · exact hI.2.1 x h hx (hsub h hh)
  · intro hy
    apply hxnot
    have hm := hJ.2.1 (G.mul x h) (G.inv h) hy (hJ.2.2 h hh)
    have he : G.mul (G.mul x h) (G.inv h) = x := by
      rw [G.mul_assoc, G.mul_inv, G.mul_one]
    rw [he] at hm
    exact hm

/-- A filtered translate points only outside the child inside its parent. -/
theorem cardJ_le_translatedOutside (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hI : FiniteSubgroup G I) (hJ : FiniteSubgroup G J)
    (hsub : ∀ h, J h → I h) (x : Fin n) (hx : I x) (hxnot : ¬ J x) :
    coreCard J ≤ translatedOutside G I J x := by
  unfold coreCard translatedOutside
  apply sumFin_mono
  intro h
  by_cases hj : J h
  · have hc := translate_child_disjoint G I J hI hJ hsub x hx hxnot h hj
    rw [ite_eq_left hj, ite_eq_left hc]
  · rw [ite_eq_right hj]
    exact Nat.zero_le _

private theorem outside_choose (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J] (x h : Fin n) :
    (if I (G.mul x h) ∧ ¬ J (G.mul x h) then 1 else 0) = coreOutside I J (G.mul x h) := by
  unfold coreOutside
  by_cases hp : I (G.mul x h) ∧ ¬ J (G.mul x h)
  · have hi := hp.1
    have hj := hp.2
    rw [ite_eq_left hp, ite_eq_left hi, ite_eq_right hj, Nat.sub_zero]
  · rw [ite_eq_right hp]
    by_cases hi : I (G.mul x h)
    · rw [ite_eq_left hi]
      by_cases hj : J (G.mul x h)
      · rw [ite_eq_left hj, Nat.sub_self]
      · exact False.elim (hp ⟨hi, hj⟩)
    · rw [ite_eq_right hi, Nat.zero_sub]

theorem translatedOutside_reindex (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J] (x : Fin n) :
    translatedOutside G I J x = sumFin n (coreOutside I J) := by
  calc
    translatedOutside G I J x = sumFin n (fun h => coreOutside I J (G.mul x h)) :=
      sumFin_congr (fun h => outside_choose G I J x h)
    _ = sumFin n (coreOutside I J) :=
      sumFin_bijection (mulLeftBij G x) (coreOutside I J)

/-- Strict subgroup inclusion has index at least two. -/
theorem strictSubgroup_half_card (G : FinGroup n) (I J : Fin n → Prop)
    [DecidablePred I] [DecidablePred J]
    (hI : FiniteSubgroup G I) (hJ : FiniteSubgroup G J)
    (hsub : ∀ h, J h → I h) (x : Fin n) (hx : I x) (hxnot : ¬ J x) :
    2 * coreCard J ≤ coreCard I := by
  have htrans := cardJ_le_translatedOutside G I J hI hJ hsub x hx hxnot
  calc
    2 * coreCard J = coreCard J + coreCard J := Nat.two_mul _
    _ ≤ coreCard J + translatedOutside G I J x :=
      Nat.add_le_add_left htrans _
    _ = coreCard J + sumFin n (coreOutside I J) := by
      rw [translatedOutside_reindex]
    _ = coreCard I := coreCard_partition I J hsub

end

end SWP
