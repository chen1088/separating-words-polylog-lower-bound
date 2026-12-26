import SWP.S03GroupWords.Schreier.Generators

/-! # Boolean circuits over priced word generators

Lemma 3.8 (`lem:bits`) of the manuscript, formalized at the level of a fixed
finite group and an abstract family of allowed generator assignments.

The external Ore theorem enters only through `CommutatorProperty`: every target
element is a commutator.  The induction below proves the internal word-cost
bound `4^depth * u`, with constants and input bits priced uniformly.
-/
namespace SWP.BooleanWord
open SWP.PositiveWalk SWP.CosetWords SWP.Probability

variable {n a : Nat}

abbrev Assignment (n a : Nat) := Fin a → Fin n

set_option genInjectivity false in
inductive Circuit (n a : Nat) where
  | input (B : Assignment n a → Bool)
  | not (c : Circuit n a)
  | and (c d : Circuit n a)

def Circuit.depth {n a : Nat} : Circuit n a → Nat
  | .input _ => 0
  | .not c => c.depth + 1
  | .and c d => max c.depth d.depth + 1

def Circuit.eval {n a : Nat} : Circuit n a → Assignment n a → Bool
  | .input B, S => B S
  | .not c, S => !(c.eval S)
  | .and c d, S => c.eval S && d.eval S

/-- Every target is a commutator `x*y*x⁻¹*y⁻¹`.  For products of nonabelian
finite simple groups this is supplied by the external Ore theorem. -/
def CommutatorProperty (G : FinGroup n) : Prop :=
  ∀ z : Fin n, ∃ x y : Fin n,
    z = G.mul (G.mul x y) (G.mul (G.inv x) (G.inv y))

def commElem (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.mul x y) (G.mul (G.inv x) (G.inv y))

theorem commElem_one_left (G : FinGroup n) (y : Fin n) :
    commElem G G.one y = G.one := by
  unfold commElem
  rw [G.one_mul, inv_one, G.one_mul]
  exact G.mul_inv y

theorem commElem_one_right (G : FinGroup n) (x : Fin n) :
    commElem G x G.one = G.one := by
  unfold commElem
  rw [G.mul_one, inv_one, G.mul_one]
  exact G.mul_inv x

/-- A bit `B` is realizable at cost `u` if every target `z` has a fixed
signed word of length at most `u` evaluating to `z` when `B` is true and to
the identity when `B` is false, on every allowed assignment. -/
def RealizableBit (G : FinGroup n) (Allowed : Assignment n a → Prop)
    (B : Assignment n a → Bool) (u : Nat) : Prop :=
  ∀ z : Fin n, ∃ w : SignedWord a,
    w.length ≤ u ∧
      ∀ S : Assignment n a, Allowed S →
        evalWord G S w = if B S = true then z else G.one

/-- Every constant in the target group has a fixed spelling of length at most
`u` valid on every allowed assignment. -/
def RealizableConstants (G : FinGroup n) (Allowed : Assignment n a → Prop)
    (u : Nat) : Prop :=
  ∀ z : Fin n, ∃ w : SignedWord a,
    w.length ≤ u ∧
      ∀ S : Assignment n a, Allowed S → evalWord G S w = z

def Circuit.InputCost (G : FinGroup n) (Allowed : Assignment n a → Prop) :
    Circuit n a → Nat → Prop
  | .input B, u => RealizableBit G Allowed B u
  | .not c, u => c.InputCost G Allowed u
  | .and c d, u => c.InputCost G Allowed u ∧ d.InputCost G Allowed u

theorem circuit_realizable (G : FinGroup n) (Allowed : Assignment n a → Prop)
    (C : Circuit n a) (u : Nat)
    (hOre : CommutatorProperty G)
    (hConst : RealizableConstants G Allowed u) :
    C.InputCost G Allowed u →
      RealizableBit G Allowed (C.eval) ((4 ^ C.depth) * u) := by
  induction C with
  | input B => simp [Circuit.depth, Circuit.eval, Circuit.InputCost]
  | not c ih =>
    intro hc z
    obtain ⟨w,hw,ew⟩ := ih hc z
    obtain ⟨v,hv,ev⟩ := hConst z
    refine ⟨v ++ inverse w, ?_, ?_⟩
    · have hu : u ≤ 4^c.depth * u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      rw [List.length_append, inverse_length, Circuit.depth, Nat.pow_succ,
        Nat.mul_comm _ 4, Nat.mul_assoc]
      omega
    · intro S hS
      rw [eval_append, eval_inverse, ev S hS, ew S hS, Circuit.eval]
      cases c.eval S <;> simp [inv_one, G.mul_one, G.mul_inv]
  | and c d ihc ihd =>
    intro h z
    obtain ⟨x,y,hxy⟩ := hOre z
    obtain ⟨v,hv,ev⟩ := ihc h.1 x
    obtain ⟨w,hw,ew⟩ := ihd h.2 y
    refine ⟨(v ++ w) ++ (inverse v ++ inverse w), ?_, ?_⟩
    · have hc := hv.trans (Nat.mul_le_mul_right u
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_max_left c.depth d.depth)))
      have hd := hw.trans (Nat.mul_le_mul_right u
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_max_right c.depth d.depth)))
      simp only [List.length_append, inverse_length, Circuit.depth]
      rw [Nat.pow_succ, Nat.mul_comm _ 4, Nat.mul_assoc]
      omega
    · intro S hS
      rw [eval_append, eval_append, eval_append, eval_inverse, eval_inverse, ev S hS, ew S hS,
        Circuit.eval]
      change commElem G _ _ = _
      have e : commElem G x y = z := hxy.symm
      cases c.eval S <;> cases d.eval S <;> simp [commElem_one_left, commElem_one_right, e]

end SWP.BooleanWord
