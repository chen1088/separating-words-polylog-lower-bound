import DFA.ComparisonList

/-!
# Reading form values and reflections

The first argument is expanded in the fixed basis. The second
argument enters through a list of constant linear functionals.
Both summations are balanced.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix Circuit
variable {F I Y : Type} [Field F] [Fintype I] [DecidableEq I] (H : Geometry I F)
    {A : Input Y} {d : ℕ} {v w : Y → V I F}

lemma expand_left (x y : V I F) :
    H.B x y=∑ j, H.σ (x j)*H.B (axis F j) y := by
  conv_lhs => rw [← coordinates_sum x]
  rw [H.sum_left]
  simp only [H.scale_left]

variable [Fintype F]

lemma pair_cost (pos : 1≤d) (a : Circuit.Vector A d v) (b : Circuit.Vector A d w) :
    Seen A (d+3*pace I F) (fun t => H.B (v t) (w t)) := by
  have term (j : I) :=
    (((a j).map H.σ).more (Nat.le_add_right _ (pace I F))).binary I
      (forms_visible (H.B (axis F j)) pos b) (·*·)
  have depth : bits I*(bits F+3) ≤ pace I F := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ((Seen.sum (by omega) term).more (by omega)).transport (fun _ => H.expand_left _ _)

lemma reflect_cost (pos : 1≤d) (a : Circuit.Vector A d v) (z : V I F) :
    Entries A (d+7*pace I F) (fun t => mat (H.reflect (v t) z)) := by
  have x := (Circuit.Vector.const z pos).sub a
  have l := Nat.le_add_right d (pace I F)
  have den := H.pair_cost (by omega) x (a.more l)
  have entry (j : I) := H.pair_cost (by omega) x (Circuit.Vector.const (axis F j) (by omega))
  have q := slide_cost (B:=fun t => H.B (z-v t)) (a.more
    (show d≤d+pace I F+3*pace I F by omega)) (by omega) den entry z
  exact q.more (by omega)

end
end DFA.Revision.MatrixGroup.Geometry
