import SWP.S07OrbitRouting.Relations.CellProof
import SWP.S07OrbitRouting.Tags.OrderAttrOdd

/-! # Simultaneous compression with the original alphabet

The generators and relators may have different costs. In particular a
relator may contain a conjugation by a letter outside the current level.
Only its value must belong to the next subgroup. The resulting word is
in that subgroup before projection to any joint image. -/

namespace SWP.RootCompression
open SWP.PositiveWalk

section
open SWP.Section (Hom NormalIn)
open SWP.LevelNames (Inside Short reading)
open SWP.Compression (Trial Evaluation subproduct selected Closure)
open SWP.Probability (sumFin)
open SWP.CosetWords (SignedGenerates lift inverse eval_append eval_inverse)
open SWP.Signature (Vec)
variable {n m a b f N K h L : Nat} {G : FinGroup n} {T : FinGroup m} {S : Fin b → Fin n}
  {H J : Fin n → Prop} {π : Fin n → Fin m} {Y : Fin a → SignedWord b} {W : Fin f → SignedWord b}

theorem project_selected (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Inside G S H (W i)) (v : Vec f) :
    Inside G S H (selected f W v) ∧
      π (evalWord G S (selected f W v)) = subproduct T f (reading G S π W) v := by
  induction f with
  | zero => exact ⟨sub.1, hom.one sub⟩
  | succ f ih =>
    obtain ⟨mem, eq⟩ := ih (W := fun i => W i.castSucc) (fun i => ok i.castSucc)
      (fun i => v i.castSucc)
    unfold Inside at mem ⊢
    rw [selected, subproduct]
    dsimp only
    by_cases bit : v (Fin.last f) = true
    · rw [ite_eq_left bit, ite_eq_left bit, eval_append, hom _ _ mem (ok _), eq]
      exact ⟨sub.2.1 _ _ mem (ok _), rfl⟩
    rw [ite_eq_right bit, ite_eq_right bit]
    exact ⟨mem, eq⟩

def spell (Y : Fin a → SignedWord b) (W : Fin f → SignedWord b) (x : Trial a f) :=
  let P := lift Y (positiveToSigned x.1.1)
  P ++ selected f W x.2 ++ inverse P

theorem spell_mem (sub : FiniteSubgroup G H) (norm : NormalIn G H J)
    (ys : ∀ i, Inside G S H (Y i)) (ws : ∀ i, Inside G S J (W i)) (x : Trial a f) :
    Inside G S J (spell Y W x) := by
  unfold Inside spell
  dsimp only
  rw [eval_append, eval_append, eval_inverse, CosetWords.lift_eval, Compression.selected_value]
  exact norm.stable _ (Powers.word_in sub ys _) _
    (Compression.subproduct_in norm.group ws _)

theorem spell_eval (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ys : ∀ i, Inside G S H (Y i)) (ws : ∀ i, Inside G S H (W i)) (x : Trial a f) :
    π (evalWord G S (spell Y W x)) =
      Compression.value T (reading G S π Y) (reading G S π W) x := by
  obtain ⟨mem, e⟩ := LevelNames.project sub hom ys (positiveToSigned x.1.1)
  obtain ⟨live, v⟩ := project_selected sub hom ws x.2
  unfold spell
  dsimp only
  rw [eval_append, eval_append, eval_inverse]
  exact (hom.conj sub mem live).trans (by rw [e, v, evalPositive_asSigned]; rfl)

theorem spell_length (len : ∀ i, (Y i).length ≤ L) (W : Fin f → SignedWord b)
    (x : Trial a f) :
    (spell Y W x).length ≤ 2 * (x.1.1.length * L) + sumFin f (fun i => (W i).length) := by
  have p := CosetWords.lift_length Y len (positiveToSigned x.1.1)
  rw [positiveToSigned_length] at p
  unfold spell
  dsimp only
  rw [List.length_append, List.length_append, CosetWords.inverse_length, Nat.add_right_comm,
    ← Nat.two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ p) (Compression.selected_bound _ _)

/-- One output list works in all the given joint images. Its length
does not involve the number of relators, and the bound for one entry
charges the sum of the original relator lengths just once. -/
theorem compress (big : 2 ≤ K) (alphabet : a ≤ K^h) (pairs : N ≤ 2^(4*K^2))
    (sub : FiniteSubgroup G H) (norm : NormalIn G H J)
    (ys : ∀ i, Short G S H L (Y i)) (ws : ∀ i, Inside G S J (W i))
    {ord : Fin N → Nat} (groups : ∀ i, FinGroup (ord i)) (maps : ∀ i, Fin n → Fin (ord i))
    (small : ∀ i, ord i ≤ 2^(2*K^2)) (hom : ∀ i, Hom G H (groups i) (maps i))
    (gen : ∀ i, SignedGenerates (groups i) (reading G S (maps i) Y)) :
    ∃ l, l ≤ CellProof.trials K ∧ ∃ Z : Fin l → SignedWord b,
      (∀ j, Short G S J (2 * (K^(h+26) * L) + sumFin f (fun i => (W i).length)) (Z j)) ∧
      ∀ i x, Powers.Span (groups i) (reading G S (maps i) Z) x ↔
        Closure (groups i) (reading G S (maps i) W) x := by
  let E (i) : Evaluation a f (2*K^2) :=
    ⟨ord i, groups i, reading G S (maps i) Y, reading G S (maps i) W, gen i, small i⟩
  obtain ⟨xs, count, price, all⟩ := CellProof.compress big alphabet pairs E
  let Z (j : Fin xs.length) := spell Y W (xs.get j)
  refine ⟨xs.length, count, Z, ?_, ?_⟩
  · intro j
    exact ⟨spell_mem sub norm (fun i => (ys i).1) ws (xs.get j),
      Nat.le_trans (spell_length (fun i => (ys i).2) W (xs.get j))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_right _ (Nat.le_of_lt (price _ (List.get_mem _ j)).2))) _)⟩
  intro i x
  have agree : reading G S (maps i) Z = (E i).letters xs :=
    funext (fun j => spell_eval sub (hom i) (fun k => (ys k).1)
      (fun k => norm.sub _ (ws k)) (xs.get j))
  rw [agree]
  exact all i x

end

section
open SWP.Section (Hom)
open SWP.Schedule (Derived)
open SWP.LevelNames (Inside Short reading)
open SWP.OrderAttr (brackets comms)
open SWP.CosetWords (Whole whole_subgroup SignedGenerates)
variable {n a b N K h L : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {Y : Fin a → SignedWord b}

/-! ## A single generator list for the derived step of all joint images -/

/-- Pairwise commutators cost at most four current words each. The
conjugations needed for normal generation are charged separately. -/
theorem derived [DecidablePred H] (big : 2 ≤ K) (alphabet : a ≤ K^h)
    (pairs : N ≤ 2^(4*K^2)) (sub : FiniteSubgroup G H) (ys : ∀ i, Short G S H L (Y i))
    {ord : Fin N → Nat} (groups : ∀ i, FinGroup (ord i)) (maps : ∀ i, Fin n → Fin (ord i))
    (small : ∀ i, ord i ≤ 2^(2*K^2)) (hom : ∀ i, Hom G H (groups i) (maps i))
    (gen : ∀ i, SignedGenerates (groups i) (reading G S (maps i) Y)) :
    ∃ l, l ≤ CellProof.trials K ∧ ∃ Z : Fin l → SignedWord b,
      (∀ j, Short G S (Derived G H) (2 * (K^(h+26) * L) + a*a*(4*L)) (Z j)) ∧
      ∀ i x, Powers.Span (groups i) (reading G S (maps i) Z) x ↔
        Derived (groups i) Whole x := by
  obtain ⟨I⟩ := MatrixReader.numbered a
  have ws (j) : Inside G S (Derived G H) (brackets Y I j) := by
    unfold Inside brackets
    rw [LevelNames.bracket_eval]
    exact Schedule.derived_mem (ys _).1 (ys _).1
  obtain ⟨l, count, Z, cost, all⟩ := compress big alphabet pairs sub
    (Schedule.derived_normal sub) ys ws groups maps small hom gen
  refine ⟨l, count, Z, fun j => ⟨(cost j).1, Nat.le_trans (cost j).2
    (Nat.add_le_add_left (Probability.sumFin_const_le
      (OrderAttr.bracket_cost I (fun i => (ys i).2))) _)⟩, ?_⟩
  intro i x
  have agree : reading G S (maps i) (brackets Y I) =
      comms (groups i) (reading G S (maps i) Y) I :=
    funext (fun _ => LevelNames.comm_map sub (hom i) (ys _).1 (ys _).1)
  rw [all, agree]
  exact OrderAttr.comms_full I (Section.normal_self (whole_subgroup _))
    (fun z => ⟨fun _ => trivial, fun _ => gen i z⟩) x

end

end SWP.RootCompression
