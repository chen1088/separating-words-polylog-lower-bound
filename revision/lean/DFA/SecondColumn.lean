import DFA.FormShear
import DFA.FirstColumn

/-!
# The second vector of a hyperbolic pair

There is just one formula for the second correction. Its two
directions are the first vector and the difference between the
desired second vector and its current image.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix Circuit Selector
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Group G]
    {H : Geometry I F} {τ : G →* Square I F} {S : Set I} {i j : I}

lemma shear_rank (H : Geometry I F) (e x y : V I F) :
    Update (Fin 2) (mat (H.shear e x y)) := by
  apply two_directions _ (y-x) e
  intro k
  rw [mat_apply,H.shear_apply]
  exact ⟨_,_,rfl⟩

lemma Partners.shear_works (P : H.Partners S i j) (full : H.Full τ)
    (g : G) (fixed : Fixed (τ g) (insert i S)) :
    Correct τ (insert i S) j (run τ g (axis F j))
      (mat (H.shear (axis F i) (run τ g (axis F j)) (axis F j))) := by
  let x := run τ g (axis F j)
  have hx : H.B (axis F i) x=1 :=
    (H.fixed_pairing full fixed (Set.mem_insert _ _) _).trans P.pair.dual
  have iso := H.shear_iso P.pair.first (H.preserves full g _ P.pair.second)
    P.pair.second hx P.pair.dual
  refine ⟨correct τ _ (H.shear_rank _ _ _) (full.2 _ iso),
    (mat_apply _ _).trans (H.shear_move hx),?_⟩
  intro k hk
  have old : H.B (axis F i) (axis F k)=0 := by
    rcases hk with rfl|h
    · exact P.pair.first.1
    exact orth (P.left k h)
  have agree := H.fixed_pairing full fixed hk (axis F j)
  rw [mat_apply]
  apply H.shear_fix old
  rw [H.swap (axis F j),H.swap (run τ g (axis F j)),agree]

variable [Fintype F]

lemma shear_cost (H : Geometry I F) {Y : Type} {A : Input Y} {d : ℕ} {x : Y → V I F}
    (pos : 1≤d) (seen : Circuit.Vector A d x) (e y : V I F) :
    Entries A (d+allowance I F) (fun t => mat (H.shear e (x t) y)) := by
  apply read_mat
  intro k
  let w := axis F k
  have diff := (Circuit.Vector.const y pos).sub seen
  have var := seen.more (Nat.le_add_right d (pace I F))
  have a := H.pair_cost (by omega) diff var
  have b := H.pair_cost (by omega) diff (Circuit.Vector.const w (by omega))
  have c := H.pair_cost (by omega) var (Circuit.Vector.const e (by omega))
  have top := (a.map (· * H.B e w)).binary I b (·-·)
  have coeff := top.binary I (c.more (Nat.le_add_right _ (pace I F))) (·/·)
  have old := Circuit.Vector.smul (Seen.const (H.B e w) (by omega)) diff
  have base := (Circuit.Vector.const w (show 1≤d+pace I F+pace I F by omega)).add old
  have add := Circuit.Vector.smul coeff (Circuit.Vector.const e (by omega))
  have result := (base.more
    (show _≤d+pace I F+3*pace I F+pace I F+pace I F+pace I F by omega)).add add
  exact (result.more (by unfold allowance; omega)).transport (fun _ => H.shear_apply _ _ _ _)

theorem Partners.second_trials (P : H.Partners S i j) (full : H.Full τ) :
    Nonempty (Trials τ (insert i S) j) := by
  refine ⟨fun _ _ => True,fun _ x => mat (H.shear (axis F i) x (axis F j)),
    fun _ _ => ⟨i,trivial⟩,fun g fixed _ _ => P.shear_works full g fixed,?_⟩
  intro Y A d v pos seen _
  exact ⟨Depth.truth.weaken (Nat.zero_le _),H.shear_cost pos seen _ _⟩

end
end DFA.Revision.MatrixGroup.Geometry
