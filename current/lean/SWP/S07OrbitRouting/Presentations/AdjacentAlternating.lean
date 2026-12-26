import SWP.S07OrbitRouting.Presentations.AdjacentSorting

/-! # The comparison homomorphism to the alternating action

The alternating model is constructed by the existing finite enumeration, not
axiomatized.  This module derives its concrete adjacent generators and proves
that every element and every even permutation has an explicit signed word.
-/

namespace SWP.AdjacentAlternating

open SWP.PositiveWalk SWP.AdjacentRelations SWP.AdjacentSorting SWP.ThreeCycleWidth
open SWP SWP.Support
open SWP.AdjacentOpposite SWP.AdjacentSemidirect SWP.AdjacentPairRules
open SWP.Pure

/-- The two flips used to prove `gen d i` even. -/
def firstFlip (d : Nat) (i : Fin (d+1)) : Flip (d+2) :=
  ⟨finPos d i, finNext d i, fin_ne_of_val_lt (Nat.lt_succ_self i.val)⟩

def secondFlip (d : Nat) : Flip (d+2) :=
  ⟨finP0 d, finP1 d, fin_ne_of_val_lt (by decide : 0 < 1)⟩

theorem gen_even (d : Nat) (i : Fin (d+1)) : Support.Even (gen d i) :=
  ⟨[firstFlip d i, secondFlip d], 1, rfl, fun _ => rfl⟩

theorem gen_injective (d : Nat) (i : Fin (d+1)) {x y : Fin (d+2)}
    (h : gen d i x = gen d i y) : x = y := by
  calc
    x = genInv d i (gen d i x) := (gen_inv_left d i x).symm
    _ = genInv d i (gen d i y) := congrArg (genInv d i) h
    _ = y := gen_inv_left d i y

set_option genInjectivity false in
structure Model (d : Nat) where
  size : Nat
  size_order : size = Label.order (d+2)
  group : FinGroup size
  action : SWP.Support.Action group (d+2)
  alternating : Pure.Alternating action
  generators : Fin (d+1) → Fin size
  images : ∀ i x, action.act (generators i) x = gen d i x

/-- The existing finite enumeration supplies the needed model, with its
actual order `order (d+2)` rather than a guess about the preceding degree. -/
theorem canonical (d : Nat) : Nonempty (Model d) := by
  obtain ⟨T,A,alt⟩ := SWP.Gain.alternating (d := d+2)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d)))
  obtain ⟨f,hf⟩ := CosetWords.finite_selection
    (fun i (x : Fin (Label.order (d+2))) => ∀ y, A.act x y = gen d i y)
    (fun i => alt.full _ (gen_even d i))
  exact ⟨⟨Label.order (d+2), rfl, T, A, alt, f, hf⟩⟩

namespace Model
variable {d : Nat} (M : Model d)

theorem inverse_image (i : Fin (d+1)) (x : Fin (d+2)) :
    M.action.act (M.group.inv (M.generators i)) x = genInv d i x := by
  apply gen_injective d i
  calc
    gen d i (M.action.act (M.group.inv (M.generators i)) x) =
        M.action.act (M.generators i)
          (M.action.act (M.group.inv (M.generators i)) x) := (M.images i _).symm
    _ = x := M.action.redo _ _
    _ = gen d i (genInv d i x) := (gen_inv_right d i x).symm

end Model

/-- The original presentation is naturally indexed, so unused out-of-range
indices are assigned the identity rather than cast with classical choice. -/
def natGenerator {d : Nat} (M : Model d) (i : Nat) : Fin M.size :=
  if hi : i < d+1 then M.generators ⟨i,hi⟩ else M.group.one

theorem natGenerator_image {d : Nat} (M : Model d) {i : Nat} (hi : i < d+1)
    (x : Fin (d+2)) :
    M.action.act (natGenerator M i) x = gen d ⟨i,hi⟩ x := by
  unfold natGenerator
  rw [dite_eq_left hi]
  exact M.images ⟨i,hi⟩ x

theorem natGenerator_inverse {d : Nat} (M : Model d) {i : Nat} (hi : i < d+1)
    (x : Fin (d+2)) :
    M.action.act (M.group.inv (natGenerator M i)) x = genInv d ⟨i,hi⟩ x := by
  unfold natGenerator
  rw [dite_eq_left hi]
  exact M.inverse_image ⟨i,hi⟩ x

theorem eval_nat_pow {d : Nat} (M : Model d) {i j : Nat}
    (hi : i < d+1) (hj : j < d+1) (m : Nat) (x : Fin (d+2)) :
    M.action.act (mulPow M.group
      (M.group.mul (natGenerator M i) (M.group.inv (natGenerator M j))) m) x =
        powF (compF (gen d ⟨i,hi⟩) (genInv d ⟨j,hj⟩)) m x := by
  induction m with
  | zero => exact M.action.one x
  | succ m ih =>
      change M.action.act (M.group.mul
        (M.group.mul (natGenerator M i) (M.group.inv (natGenerator M j))) _) x = _
      rw [M.action.mul, ih, M.action.mul, natGenerator_inverse,
        natGenerator_image]
      rfl

/-- The supplied generators satisfy exactly the original relations. -/
theorem model_relators {d : Nat} (M : Model d) :
    Relators M.group (natGenerator M) (d+1) where
  first := by
    apply M.alternating.faithful
    intro x
    have hz := natGenerator_image M (Nat.zero_lt_succ d) x
    rw [show (⟨0,Nat.zero_lt_succ d⟩ : Fin (d+1)) = finZero d from Fin.ext rfl,
      gen_zero] at hz
    exact hz.trans (M.action.one x).symm
  products i j hi hj hne := by
    apply M.alternating.faithful
    intro x
    rw [M.action.one, eval_nat_pow M hi hj (exponent i j)]
    have hn : (⟨i,hi⟩ : Fin (d+1)) ≠ ⟨j,hj⟩ := fun e => hne (congrArg Fin.val e)
    exact adjacent_relations d ⟨i,hi⟩ ⟨j,hj⟩ hn x

/-- Flip pairs, retaining properness, pairing and pointwise application. -/
def flipPairs {d : Nat} : List (Flip d) → List (Fin d × Fin d)
  | [] => []
  | s :: ss => (s.a,s.b) :: flipPairs ss

theorem flipPairs_paired {d : Nat} {ss : List (Flip d)} (hp : Paired ss) :
    Paired (flipPairs ss) := by
  induction hp with
  | nil => exact Paired.nil
  | cons a b ss hp ih => exact Paired.cons (a.a,a.b) (b.a,b.b) _ ih

theorem flipPairs_proper {d : Nat} {ss : List (Flip d)} :
    ∀ q ∈ flipPairs ss, q.1 ≠ q.2 := by
  induction ss with
  | nil => intro q h; nomatch h
  | cons s ss ih =>
      intro q hq
      cases hq with
      | head => exact s.ne
      | tail _ ht => exact ih q ht

theorem flipPairs_apply {d : Nat} (ss : List (Flip d)) (x : Fin d) :
    pairApply (flipPairs ss) x = Support.run ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
      change swap s.a s.b (pairApply (flipPairs ss) x) = s.act (Support.run ss x)
      rw [ih]
      cases s with | mk a b hab => rfl

/-- Every even permutation has an explicit, locally adjacent bubble word. -/
theorem even_has_adjacent_word {d : Nat} {f : Fin d → Fin d} (hf : Support.Even f) :
    ∃ q : List (Fin d × Fin d), Paired q ∧
      (∀ r ∈ q, r.1.val+1 = r.2.val) ∧ ∀ x, pairApply q x = f x := by
  obtain ⟨ss,j,hlen,hrun⟩ := hf
  let qs := flipPairs ss
  have hp : Paired qs := flipPairs_paired (paired_of_even ss j (by rw [Nat.two_mul]; exact hlen))
  let bubbles := bubbleAll qs
  refine ⟨bubbles, bubbleAll_paired (flipPairs_proper) hp,
    bubbleAll_local (flipPairs_proper),?_⟩
  intro x
  rw [bubbleAll_apply (flipPairs_proper), flipPairs_apply]
  exact hrun x

/-- Total indexing is harmless outside the correct adjacent cases. -/
def rawIndex {d : Nat} (q : Fin (d+2) × Fin (d+2)) : Fin (d+1) :=
  if h : q.1.val+1 = q.2.val then adjacentIndices h else ⟨0,Nat.zero_lt_succ d⟩

theorem rawIndex_of_adjacent {d : Nat} {q : Fin (d+2) × Fin (d+2)}
    (h : q.1.val+1 = q.2.val) : rawIndex q = adjacentIndices h := by
  unfold rawIndex
  exact dite_eq_left h

theorem raw_pos {d : Nat} {q : Fin (d+2) × Fin (d+2)}
    (h : q.1.val+1 = q.2.val) : finPos d (rawIndex q) = q.1 := by
  rw [rawIndex_of_adjacent h]
  exact Fin.ext rfl

theorem raw_next {d : Nat} {q : Fin (d+2) × Fin (d+2)}
    (h : q.1.val+1 = q.2.val) : finNext d (rawIndex q) = q.2 := by
  rw [rawIndex_of_adjacent h]
  exact Fin.ext h

def generatorWords {d : Nat} : List (Fin (d+2) × Fin (d+2)) → SignedWord (d+1)
  | [] => []
  | [_] => []
  | q :: r :: qs => [(rawIndex q,true),(rawIndex r,false)] ++ generatorWords qs

theorem generatorWords_apply {d : Nat} (M : Model d) :
    ∀ (qs : List (Fin (d+2) × Fin (d+2))) (_hp : Paired qs),
      (∀ q ∈ qs, q.1.val+1 = q.2.val) → ∀ x : Fin (d+2),
        M.action.act (evalWord M.group M.generators (generatorWords qs)) x =
          pairApply qs x := by
  intro qs hp
  induction hp with
  | nil => intro _ x; exact M.action.one x
  | cons q r qs hp ih =>
      intro hlocal x
      have hq : q.1.val+1 = q.2.val := hlocal q (List.Mem.head _)
      have hr : r.1.val+1 = r.2.val := hlocal r (List.Mem.tail q (List.Mem.head _))
      change M.action.act (M.group.mul (M.generators (rawIndex q))
        (M.group.mul (M.group.inv (M.generators (rawIndex r)))
          (evalWord M.group M.generators (generatorWords qs)))) x = _
      rw [M.action.mul, M.action.mul, M.images, M.inverse_image,
        ih (fun z hz => hlocal z (List.Mem.tail q (List.Mem.tail r hz)))]
      change powF (compF (gen d (rawIndex q)) (genInv d (rawIndex r))) 1
        (pairApply qs x) = _
      rw [adjacent_product, raw_pos hq, raw_next hq, raw_pos hr, raw_next hr]
      rfl

/-- A canonical model has explicit signed spellings of every element. -/
theorem model_generate {d : Nat} (M : Model d) (g : Fin M.size) :
    ∃ w : SignedWord (d+1), evalWord M.group M.generators w = g := by
  obtain ⟨qs,hp,ha,eq⟩ := even_has_adjacent_word (M.alternating.even g)
  refine ⟨generatorWords qs,M.alternating.faithful _ _ (fun x => ?_)⟩
  rw [generatorWords_apply M qs hp ha, eq]

end SWP.AdjacentAlternating
