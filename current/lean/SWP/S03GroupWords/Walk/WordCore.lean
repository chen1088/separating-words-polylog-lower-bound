import SWP.S03GroupWords.Walk.CoreCut

/-!
# Unexpanded words through the bounded normal-core descent
-/
namespace SWP
open SWP.Probability SWP.PositiveWalk

variable {n a : Nat}

/-- Membership in every listed conjugated subgroup. -/
def selectedCore (G : FinGroup n) (U : Fin n → Prop)
    (bs : List (Fin n)) (x : Fin n) : Prop :=
  ∀ b, b ∈ bs → U (conjugate G b x)

private def list_forall_dec {α : Type} {P : α → Prop}
    [∀ x, Decidable (P x)] : ∀ xs : List α, Decidable (∀ x, x ∈ xs → P x)
  | [] => isTrue (fun x h => False.elim (by cases h))
  | b :: bs => by
      by_cases hb : P b
      · cases list_forall_dec (P := P) bs with
        | isTrue ht =>
            apply isTrue
            intro x hx
            cases hx with
            | head => exact hb
            | tail _ hm => exact ht x hm
        | isFalse hn =>
            apply isFalse
            intro hall
            exact hn (fun x hx => hall x (List.Mem.tail b hx))
      · apply isFalse
        intro hall
        exact hb (hall b (List.Mem.head _))

/-- The actual finite-list decision procedure used by a core. -/
abbrev selectedCore_dec (G : FinGroup n) (U : Fin n → Prop) [DecidablePred U]
    (bs : List (Fin n)) : DecidablePred (selectedCore G U bs) :=
  fun x => list_forall_dec (P := fun b => U (conjugate G b x)) bs

set_option genInjectivity false in
structure WordCore (G : FinGroup n) (S : Fin a → Fin n) (U : Fin n → Prop)
    (depth : Nat) [DecidablePred U] where
  words : List (PositiveWord a)
  I : Fin n → Prop
  decI : DecidablePred I
  ambient : FiniteSubgroup G U
  ops : FiniteSubgroup G I
  root : ([] : PositiveWord a) ∈ words
  count : words.length = depth + 1
  short : ∀ w, w ∈ words → w.length ≤ depth
  core : IntersectionCore G U I (words.map (evalPositive G S))

theorem selected_core_eq (G : FinGroup n) (U : Fin n → Prop)
    (bs : List (Fin n)) : IntersectionCore G U (selectedCore G U bs) bs :=
  fun _ => Iff.rfl

@[inline] def WordCore.card (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U] {depth : Nat}
    (st : WordCore G S U depth) : Nat :=
  @coreCard _ st.I st.decI

def initialWordCore (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U]
    (hU : FiniteSubgroup G U) : WordCore G S U 0 where
  words := [[]]
  I := U
  decI := inferInstance
  ambient := hU
  ops := hU
  root := List.Mem.head _
  count := rfl
  short := by
    intro w hw
    cases hw with
    | head => exact Nat.zero_le 0
    | tail _ hm => cases hm
  core := initial_core G U

def nextWordOne {a : Nat} (ws : List (PositiveWord a)) (w : PositiveWord a)
    (i : Fin a) : List (PositiveWord a) := ws ++ [w ++ [i]]

theorem nextWordOne_length {a : Nat} (ws : List (PositiveWord a))
    (w : PositiveWord a) (i : Fin a) :
    (nextWordOne ws w i).length = ws.length + 1 := by
  unfold nextWordOne
  rw [List.length_append]
  rfl

theorem nextWordOne_eval (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (w : PositiveWord a) : ∀ ws : List (PositiveWord a),
      (nextWordOne ws w i).map (evalPositive G S) =
        ws.map (evalPositive G S) ++ [G.mul (evalPositive G S w) (S i)]
  | [] => by
      change [evalPositive G S (w ++ [i])] = [G.mul (evalPositive G S w) (S i)]
      rw [nextWord_value]
  | u :: us => by
      change evalPositive G S u ::
        (nextWordOne us w i).map (evalPositive G S) =
          evalPositive G S u :: (us.map (evalPositive G S) ++ _)
      exact congrArg (fun zs => evalPositive G S u :: zs)
        (nextWordOne_eval G S i w us)

variable (G : FinGroup n) (S : Fin a → Fin n) (U : Fin n → Prop) [DecidablePred U] {depth : Nat}

/-- Adjoin the product of one old prefix and one generator. -/
def WordCore.extend (st : WordCore G S U depth)
    (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a) :
    WordCore G S U (depth + 1) := by
  let Q := (st.words.map (evalPositive G S) ++
    [G.mul (evalPositive G S w) (S i)])
  refine
    { words := nextWordOne st.words w i
      I := selectedCore G U Q
      decI := selectedCore_dec G U Q
      ambient := st.ambient
      ops := core_subgroup G U (selectedCore G U Q) st.ambient Q (selected_core_eq G U Q)
      root := mem_append_left st.root
      count := by rw [nextWordOne_length, st.count]
      short := by
        intro v hv
        rcases SWP.Sweep.mem_append_cases hv with hold | hfresh
        · exact Nat.le_trans (st.short v hold) (Nat.le_add_right depth 1)
        · cases hfresh with
          | head =>
              rw [List.length_append]
              change w.length + 1 ≤ depth + 1
              exact Nat.succ_le_succ (st.short w hw)
          | tail _ hm => cases hm
      core := ?_ }
  rw [nextWordOne_eval]
  exact selected_core_eq G U Q

/-- The extended prefix family is contained in its old core. -/
theorem extend_subset (st : WordCore G S U depth)
    (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a)
    (x : Fin n) (hx : (st.extend (G := G) (S := S) (U := U) w hw i).I x) :
    st.I x := by
  apply (st.core x).mpr
  intro b hb
  exact hx b (mem_append_left hb)

/-- A strict one-prefix extension has index at least two in the old core. -/
theorem extend_double_card (st : WordCore G S U depth)
    (w : PositiveWord a) (hw : w ∈ st.words) (i : Fin a)
    (x : Fin n) (hx : st.I x)
    (hout : ¬ (st.extend (G := G) (S := S) (U := U) w hw i).I x) :
    2 * @coreCard _ (st.extend (G := G) (S := S) (U := U) w hw i).I
      (st.extend (G := G) (S := S) (U := U) w hw i).decI ≤
        @coreCard _ st.I st.decI := by
  let _ : DecidablePred st.I := st.decI
  let _ := (st.extend (G := G) (S := S) (U := U) w hw i).decI
  exact strictSubgroup_half_card G st.I
    (st.extend (G := G) (S := S) (U := U) w hw i).I
    st.ops (st.extend (G := G) (S := S) (U := U) w hw i).ops
    (fun y hy => extend_subset (G := G) (S := S) (U := U) st w hw i y hy) x hx hout

/-- Externally, normal core is presented by both invariance implications under
each listed generator (no assumption about its subgroup normalizer). -/
def GeneratorNormal (G : FinGroup n) (S : Fin a → Fin n)
    (I : Fin n → Prop) : Prop :=
  ∀ i x, I (conjugate G (S i) x) ↔ I x

end SWP
